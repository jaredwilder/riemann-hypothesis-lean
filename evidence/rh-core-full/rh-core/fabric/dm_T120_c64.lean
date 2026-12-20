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

namespace RB_T120_c64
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

theorem pt0 : ((352601843/500000000) ≤ Real.cos (807/1024) ∧ Real.cos (807/1024) ≤ (7052036861/10000000000)) ∧ ((22156399/31250000) ≤ Real.sin (807/1024) ∧ Real.sin (807/1024) ≤ (7090047681/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (11703757/16777216) ≤ (((2:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (133/256) 133 256 (11703757/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (11735495/16777216) :=
  rpow_hi 2 (by norm_num) (33/64) 132 256 (11735495/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((1581244773/5000000000) ≤ Real.cos (1279/1024) ∧ Real.cos (1279/1024) ≤ (3162489547/10000000000)) ∧ ((2371690587/2500000000) ≤ Real.sin (1279/1024) ∧ Real.sin (1279/1024) ≤ (9486762349/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (9480699/16777216) ≤ (((3:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (133/256) 133 256 (9480699/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4760739/8388608) :=
  rpow_hi 3 (by norm_num) (33/64) 132 256 (4760739/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((-1954899/400000000) ≤ Real.cos (3227/2048) ∧ Real.cos (3227/2048) ≤ (-24436237/5000000000)) ∧ ((9999880573/10000000000) ≤ Real.sin (3227/2048) ∧ Real.sin (3227/2048) ≤ (4999940287/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (4082261/8388608) ≤ (((4:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (133/256) 133 256 (4082261/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2052215/4194304) :=
  rpow_hi 4 (by norm_num) (33/64) 132 256 (2052215/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-3998663/15625000) ≤ Real.cos (3747/2048) ∧ Real.cos (3747/2048) ≤ (-2559144319/10000000000)) ∧ ((483349719/500000000) ≤ Real.sin (3747/2048) ∧ Real.sin (3747/2048) ≤ (9666994381/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (7270813/16777216) ≤ (((5:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (133/256) 133 256 (7270813/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (7316673/16777216) :=
  rpow_hi 5 (by norm_num) (33/64) 132 256 (7316673/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((-2245799217/5000000000) ≤ Real.cos (4171/2048) ∧ Real.cos (4171/2048) ≤ (-4491598433/10000000000)) ∧ ((8934514173/10000000000) ≤ Real.sin (4171/2048) ∧ Real.sin (4171/2048) ≤ (4467257087/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (6613721/16777216) ≤ (((6:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (133/256) 133 256 (6613721/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3330089/8388608) :=
  rpow_hi 6 (by norm_num) (33/64) 132 256 (3330089/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-747614499/1250000000) ≤ Real.cos (2265/1024) ∧ Real.cos (2265/1024) ≤ (-5980915991/10000000000)) ∧ ((8014277503/10000000000) ≤ Real.sin (2265/1024) ∧ Real.sin (2265/1024) ≤ (62611543/78125000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (1526177/4194304) ≤ (((7:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (133/256) 133 256 (1526177/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (6151293/16777216) :=
  rpow_hi 7 (by norm_num) (33/64) 132 256 (6151293/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-7124428057/10000000000) ≤ Real.cos (4841/2048) ∧ Real.cos (4841/2048) ≤ (-890553507/1250000000)) ∧ ((3508650911/5000000000) ≤ Real.sin (4841/2048) ∧ Real.sin (4841/2048) ≤ (7017301823/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (5695557/16777216) ≤ (((8:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (133/256) 133 256 (5695557/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (5742015/16777216) :=
  rpow_hi 8 (by norm_num) (33/64) 132 256 (5742015/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((-3998400579/5000000000) ≤ Real.cos (5115/2048) ∧ Real.cos (5115/2048) ≤ (-7996801157/10000000000)) ∧ ((1501065689/2500000000) ≤ Real.sin (5115/2048) ∧ Real.sin (5115/2048) ≤ (6004262757/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (1339371/4194304) ≤ (((9:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (133/256) 133 256 (1339371/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2701835/8388608) :=
  rpow_hi 9 (by norm_num) (33/64) 132 256 (2701835/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((-8656219333/10000000000) ≤ Real.cos (335/128) ∧ Real.cos (335/128) ≤ (-2164054833/2500000000)) ∧ ((5006981811/10000000000) ≤ Real.sin (335/128) ∧ Real.sin (335/128) ≤ (1251745453/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (5072107/16777216) ≤ (((10:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (133/256) 133 256 (5072107/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (5117939/16777216) :=
  rpow_hi 10 (by norm_num) (33/64) 132 256 (5117939/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-9147099591/10000000000) ≤ Real.cos (2791/1024) ∧ Real.cos (2791/1024) ≤ (-914709959/1000000000)) ∧ ((2020554941/5000000000) ≤ Real.sin (2791/1024) ∧ Real.sin (2791/1024) ≤ (4041109883/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (2413535/8388608) ≤ (((11:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (133/256) 133 256 (2413535/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2436251/8388608) :=
  rpow_hi 11 (by norm_num) (33/64) 132 256 (2436251/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-9502104921/10000000000) ≤ Real.cos (5785/2048) ∧ Real.cos (5785/2048) ≤ (-237552623/250000000)) ∧ ((1558043811/5000000000) ≤ Real.sin (5785/2048) ∧ Real.sin (5785/2048) ≤ (3116087623/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (576715/2097152) ≤ (((12:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (133/256) 133 256 (576715/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4658727/16777216) :=
  rpow_hi 12 (by norm_num) (33/64) 132 256 (4658727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-4872779383/5000000000) ≤ Real.cos (5971/2048) ∧ Real.cos (5971/2048) ≤ (-1949111753/2000000000)) ∧ ((224144693/1000000000) ≤ Real.sin (5971/2048) ∧ Real.sin (5971/2048) ≤ (2241446931/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (4425795/16777216) ≤ (((13:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (133/256) 133 256 (4425795/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2235183/8388608) :=
  rpow_hi 13 (by norm_num) (33/64) 132 256 (2235183/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((-9899924967/10000000000) ≤ Real.cos (3) ∧ Real.cos (3) ≤ (-4949962483/5000000000)) ∧ ((17640001/125000000) ≤ Real.sin (3) ∧ Real.sin (3) ≤ (1411200081/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (2129317/8388608) ≤ (((14:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 14 (by norm_num) (133/256) 133 256 (2129317/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (268923/1048576) :=
  rpow_hi 14 (by norm_num) (33/64) 132 256 (268923/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((-1995973209/2000000000) ≤ Real.cos (197/64) ∧ Real.cos (197/64) ≤ (-2494966511/2500000000)) ∧ ((634250527/10000000000) ≤ Real.sin (197/64) ∧ Real.sin (197/64) ≤ (19820329/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (4108691/16777216) ≤ (((15:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 15 (by norm_num) (133/256) 133 256 (4108691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2076195/8388608) :=
  rpow_hi 15 (by norm_num) (33/64) 132 256 (2076195/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((-4999736689/5000000000) ≤ Real.cos (6455/2048) ∧ Real.cos (6455/2048) ≤ (-9999473377/10000000000)) ∧ ((-102626351/10000000000) ≤ Real.sin (6455/2048) ∧ Real.sin (6455/2048) ≤ (-2052527/200000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (3973211/16777216) ≤ (((16:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 16 (by norm_num) (133/256) 133 256 (3973211/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((16:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2008241/8388608) :=
  rpow_hi 16 (by norm_num) (33/64) 132 256 (2008241/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((-623045249/625000000) ≤ Real.cos (1649/512) ∧ Real.cos (1649/512) ≤ (-9968723983/10000000000)) ∧ ((-790279789/10000000000) ≤ Real.sin (1649/512) ∧ Real.sin (1649/512) ≤ (-197569947/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (962505/4194304) ≤ (((17:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 17 (by norm_num) (133/256) 133 256 (962505/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((17:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (1946435/8388608) :=
  rpow_hi 17 (by norm_num) (33/64) 132 256 (1946435/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((-9896424577/10000000000) ≤ Real.cos (6729/2048) ∧ Real.cos (6729/2048) ≤ (-77315817/78125000)) ∧ ((-1435541923/10000000000) ≤ Real.sin (6729/2048) ∧ Real.sin (6729/2048) ≤ (-717770961/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (934343/4194304) ≤ (((18:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 18 (by norm_num) (133/256) 133 256 (934343/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((18:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3779813/16777216) :=
  rpow_hi 18 (by norm_num) (33/64) 132 256 (3779813/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp51 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (67/128) 134 256 (11672111/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp52 : (((2:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (5851881/8388608) :=
  rpow_hi 2 (by norm_num) (133/256) 133 256 (5851881/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (67/128) 134 256 (9440101/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp54 : (((3:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (18517/32768) :=
  rpow_hi 3 (by norm_num) (133/256) 133 256 (18517/32768) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp55 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (67/128) 134 256 (8120429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((4:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (8164527/16777216) :=
  rpow_hi 4 (by norm_num) (133/256) 133 256 (8164527/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp57 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (67/128) 134 256 (3612623/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp58 : (((5:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (3635409/8388608) :=
  rpow_hi 5 (by norm_num) (133/256) 133 256 (3635409/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (67/128) 134 256 (820949/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp60 : (((6:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (3306863/8388608) :=
  rpow_hi 6 (by norm_num) (133/256) 133 256 (3306863/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp61 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (67/128) 134 256 (378655/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((7:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (6104713/16777216) :=
  rpow_hi 7 (by norm_num) (133/256) 133 256 (6104713/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp63 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (67/128) 134 256 (5649481/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp64 : (((8:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (2847781/8388608) :=
  rpow_hi 8 (by norm_num) (133/256) 133 256 (2847781/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (67/128) 134 256 (2655849/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp66 : (((9:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (5357489/16777216) :=
  rpow_hi 9 (by norm_num) (133/256) 133 256 (5357489/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp67 : (5026691/16777216) ≤ (((10:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (67/128) 134 256 (5026691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((10:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (317007/1048576) :=
  rpow_hi 10 (by norm_num) (133/256) 133 256 (317007/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp69 : (4782067/16777216) ≤ (((11:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (67/128) 134 256 (4782067/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp70 : (((11:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (4827075/16777216) :=
  rpow_hi 11 (by norm_num) (133/256) 133 256 (4827075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (4569153/16777216) ≤ (((12:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (67/128) 134 256 (4569153/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp72 : (((12:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (4613725/16777216) :=
  rpow_hi 12 (by norm_num) (133/256) 133 256 (4613725/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp73 : (4381673/16777216) ≤ (((13:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (67/128) 134 256 (4381673/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((13:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (553225/2097152) :=
  rpow_hi 13 (by norm_num) (133/256) 133 256 (553225/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp75 : (2107479/8388608) ≤ (((14:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (67/128) 134 256 (2107479/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp76 : (((14:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (4258639/16777216) :=
  rpow_hi 14 (by norm_num) (133/256) 133 256 (4258639/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (4065457/16777216) ≤ (((15:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (67/128) 134 256 (4065457/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp78 : (((15:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (513587/2097152) :=
  rpow_hi 15 (by norm_num) (133/256) 133 256 (513587/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp79 : (982603/4194304) ≤ (((16:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (67/128) 134 256 (982603/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (((16:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (124163/524288) :=
  rpow_hi 16 (by norm_num) (133/256) 133 256 (124163/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt81 : ((3515617501/5000000000) ≤ Real.cos (405/512) ∧ Real.cos (405/512) ≤ (7031235003/10000000000)) ∧ ((444417343/625000000) ≤ Real.sin (405/512) ∧ Real.sin (405/512) ≤ (7110677489/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt82 : ((3116129949/10000000000) ≤ Real.cos (321/256) ∧ Real.cos (321/256) ≤ (62322599/200000000)) ∧ ((59388069/62500000) ≤ Real.sin (321/256) ∧ Real.sin (321/256) ≤ (9502091041/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt83 : ((-1465367/125000000) ≤ Real.cos (3241/2048) ∧ Real.cos (3241/2048) ≤ (-117229359/10000000000)) ∧ ((249982821/250000000) ≤ Real.sin (3241/2048) ∧ Real.sin (3241/2048) ≤ (9999312841/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt84 : ((-2629878227/10000000000) ≤ Real.cos (1881/1024) ∧ Real.cos (1881/1024) ≤ (-1314939113/5000000000)) ∧ ((9647991527/10000000000) ≤ Real.sin (1881/1024) ∧ Real.sin (1881/1024) ≤ (1205998941/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt85 : ((-4565606289/10000000000) ≤ Real.cos (1047/512) ∧ Real.cos (1047/512) ≤ (-285350393/625000000)) ∧ ((8896923019/10000000000) ≤ Real.sin (1047/512) ∧ Real.sin (1047/512) ≤ (444846151/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt86 : ((-6055008749/10000000000) ≤ Real.cos (4549/2048) ∧ Real.cos (4549/2048) ≤ (-1513752187/2500000000)) ∧ ((7958446397/10000000000) ≤ Real.sin (4549/2048) ∧ Real.sin (4549/2048) ≤ (3979223199/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt87 : ((-7192615589/10000000000) ≤ Real.cos (4861/2048) ∧ Real.cos (4861/2048) ≤ (-1798153897/2500000000)) ∧ ((6947393827/10000000000) ≤ Real.sin (4861/2048) ∧ Real.sin (4861/2048) ≤ (1736848457/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt88 : ((-2014486707/2500000000) ≤ Real.cos (321/128) ∧ Real.cos (321/128) ≤ (-8057946827/10000000000)) ∧ ((2960975047/5000000000) ≤ Real.sin (321/128) ∧ Real.sin (321/128) ≤ (1184390019/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt89 : ((-4355951517/5000000000) ≤ Real.cos (5383/2048) ∧ Real.cos (5383/2048) ≤ (-8711903033/10000000000)) ∧ ((4909454709/10000000000) ≤ Real.sin (5383/2048) ∧ Real.sin (5383/2048) ≤ (490945471/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt90 : ((-919190537/1000000000) ≤ Real.cos (5605/2048) ∧ Real.cos (5605/2048) ≤ (-9191905369/10000000000)) ∧ ((3938130989/10000000000) ≤ Real.sin (5605/2048) ∧ Real.sin (5605/2048) ≤ (393813099/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt91 : ((-9537968287/10000000000) ≤ Real.cos (5809/2048) ∧ Real.cos (5809/2048) ≤ (-4768984143/5000000000)) ∧ ((3004523417/10000000000) ≤ Real.sin (5809/2048) ∧ Real.sin (5809/2048) ≤ (1502261709/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt92 : ((-76345261/78125000) ≤ Real.cos (1499/512) ∧ Real.cos (1499/512) ≤ (-9772193407/10000000000)) ∧ ((1061159273/5000000000) ≤ Real.sin (1499/512) ∧ Real.sin (1499/512) ≤ (2122318547/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt93 : ((-9916413509/10000000000) ≤ Real.cos (6169/2048) ∧ Real.cos (6169/2048) ≤ (-2479103377/2500000000)) ∧ ((1290249247/10000000000) ≤ Real.sin (6169/2048) ∧ Real.sin (6169/2048) ≤ (40320289/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt94 : ((-624194601/625000000) ≤ Real.cos (3165/1024) ∧ Real.cos (3165/1024) ≤ (-1997422723/2000000000)) ∧ ((507505301/10000000000) ≤ Real.sin (3165/1024) ∧ Real.sin (3165/1024) ≤ (253752651/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt95 : ((-4998682369/5000000000) ≤ Real.cos (6481/2048) ∧ Real.cos (6481/2048) ≤ (-9997364737/10000000000)) ∧ ((-22956111/1000000000) ≤ Real.sin (6481/2048) ∧ Real.sin (6481/2048) ≤ (-229561109/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt96 : ((-9957439253/10000000000) ≤ Real.cos (6623/2048) ∧ Real.cos (6623/2048) ≤ (-2489359813/2500000000)) ∧ ((-14400483/156250000) ≤ Real.sin (6623/2048) ∧ Real.sin (6623/2048) ≤ (-921630911/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt97 : ((-2468968433/2500000000) ≤ Real.cos (6757/2048) ∧ Real.cos (6757/2048) ≤ (-9875873731/10000000000)) ∧ ((-98169139/625000000) ≤ Real.sin (6757/2048) ∧ Real.sin (6757/2048) ≤ (-1570706223/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt98 : ((-4880307291/5000000000) ≤ Real.cos (6883/2048) ∧ Real.cos (6883/2048) ≤ (-9760614581/10000000000)) ∧ ((-1087474481/5000000000) ≤ Real.sin (6883/2048) ∧ Real.sin (6883/2048) ≤ (-2174948961/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp99 : (3633851/16777216) ≤ (((19:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 19 (by norm_num) (133/256) 133 256 (3633851/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp100 : (((19:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3675893/16777216) :=
  rpow_hi 19 (by norm_num) (33/64) 132 256 (3675893/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (5820275/8388608) ≤ (((2:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (135/256) 135 256 (5820275/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp102 : (((2:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2918029/4194304) :=
  rpow_hi 2 (by norm_num) (67/128) 134 256 (2918029/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp103 : (2349919/4194304) ≤ (((3:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (135/256) 135 256 (2349919/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (((3:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (4720053/8388608) :=
  rpow_hi 3 (by norm_num) (67/128) 134 256 (4720053/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp105 : (4038287/8388608) ≤ (((4:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (135/256) 135 256 (4038287/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp106 : (((4:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (4060217/8388608) :=
  rpow_hi 4 (by norm_num) (67/128) 134 256 (4060217/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp107 : (1794991/4194304) ≤ (((5:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (135/256) 135 256 (1794991/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp108 : (((5:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (7225251/16777216) :=
  rpow_hi 5 (by norm_num) (67/128) 134 256 (7225251/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp109 : (3260893/8388608) ≤ (((6:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (135/256) 135 256 (3260893/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (((6:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (6567597/16777216) :=
  rpow_hi 6 (by norm_num) (67/128) 134 256 (6567597/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp111 : (6012603/16777216) ≤ (((7:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (135/256) 135 256 (6012603/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp112 : (((7:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (6058485/16777216) :=
  rpow_hi 7 (by norm_num) (67/128) 134 256 (6058485/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (5603777/16777216) ≤ (((8:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (135/256) 135 256 (5603777/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp114 : (((8:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2824743/8388608) :=
  rpow_hi 8 (by norm_num) (67/128) 134 256 (2824743/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp115 : (5266303/16777216) ≤ (((9:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (135/256) 135 256 (5266303/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp116 : (((9:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (5311703/16777216) :=
  rpow_hi 9 (by norm_num) (67/128) 134 256 (5311703/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp117 : (4981681/16777216) ≤ (((10:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (135/256) 135 256 (4981681/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp118 : (((10:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (628337/2097152) :=
  rpow_hi 10 (by norm_num) (67/128) 134 256 (628337/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp119 : (1184371/4194304) ≤ (((11:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (135/256) 135 256 (1184371/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp120 : (((11:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (597759/2097152) :=
  rpow_hi 11 (by norm_num) (67/128) 134 256 (597759/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp121 : (4525017/16777216) ≤ (((12:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (135/256) 135 256 (4525017/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp122 : (((12:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2284579/8388608) :=
  rpow_hi 12 (by norm_num) (67/128) 134 256 (2284579/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp123 : (2168995/8388608) ≤ (((13:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (135/256) 135 256 (2168995/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp124 : (((13:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2190839/8388608) :=
  rpow_hi 13 (by norm_num) (67/128) 134 256 (2190839/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp125 : (2085865/8388608) ≤ (((14:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 14 (by norm_num) (135/256) 135 256 (2085865/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp126 : (((14:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (4214963/16777216) :=
  rpow_hi 14 (by norm_num) (67/128) 134 256 (4214963/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp127 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (17/32) 136 256 (11609075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp128 : (((2:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (11640555/16777216) :=
  rpow_hi 2 (by norm_num) (135/256) 135 256 (11640555/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp129 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (17/32) 136 256 (146241/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp130 : (((3:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (9399681/16777216) :=
  rpow_hi 3 (by norm_num) (135/256) 135 256 (9399681/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp131 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (17/32) 136 256 (2008239/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp132 : (((4:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (8076579/16777216) :=
  rpow_hi 4 (by norm_num) (135/256) 135 256 (8076579/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp133 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (17/32) 136 256 (3567483/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp134 : (((5:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (7179969/16777216) :=
  rpow_hi 5 (by norm_num) (135/256) 135 256 (7179969/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp135 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (17/32) 136 256 (6476299/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp136 : (((6:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (6521791/16777216) :=
  rpow_hi 6 (by norm_num) (135/256) 135 256 (6521791/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp137 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (17/32) 136 256 (5967073/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp138 : (((7:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (93947/262144) :=
  rpow_hi 7 (by norm_num) (135/256) 135 256 (93947/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp139 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (17/32) 136 256 (5558443/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp140 : (((8:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (2801891/8388608) :=
  rpow_hi 8 (by norm_num) (135/256) 135 256 (2801891/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp141 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (17/32) 136 256 (326331/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp142 : (((9:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (1316577/4194304) :=
  rpow_hi 9 (by norm_num) (135/256) 135 256 (1316577/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp143 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (17/32) 136 256 (2468537/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp144 : (((10:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (2490843/8388608) :=
  rpow_hi 10 (by norm_num) (135/256) 135 256 (2490843/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp145 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (17/32) 136 256 (1173329/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp146 : (((11:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (4737489/16777216) :=
  rpow_hi 11 (by norm_num) (135/256) 135 256 (4737489/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp147 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 12 (by norm_num) (17/32) 136 256 (2240653/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp148 : (((12:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (2262511/8388608) :=
  rpow_hi 12 (by norm_num) (135/256) 135 256 (2262511/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp149 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 13 (by norm_num) (17/32) 136 256 (536843/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp150 : (((13:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (4337995/16777216) :=
  rpow_hi 13 (by norm_num) (135/256) 135 256 (4337995/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp151 : (2011339/8388608) ≤ (((15:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 15 (by norm_num) (135/256) 135 256 (2011339/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp152 : (((15:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2032731/8388608) :=
  rpow_hi 15 (by norm_num) (67/128) 134 256 (2032731/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (133/256)) (h3 : (363/320) ≤ t) (h4 : t ≤ (729/640)) : ZC σ t := by
  refine ⟨18, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (363/320) ≤ t ∧ t ≤ (729/640) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-123/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11703757/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (824483/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (828253/1048576) := imul_nn (824483/1048576) (828253/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (807/1024) (1885/1048576) (by norm_num) hx2
  have hc2 : (1407855971/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7064782471/10000000000) := cos_encl2 _ (807/1024) (isub (1407855971/2000000000) (7064782471/10000000000) (imul_nn (1410405093/2000000000) (7052036861/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-1274561/1000000000) (1274561/1000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (221167467/312500000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (44392031/62500000) := sin_encl2 _ (807/1024) (iadd (221167467/312500000) (44392031/62500000) (imul_nn (7090036223/10000000000) (7090047681/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-12677279/10000000000) (12677279/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1227647377/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4941744767/10000000000) := imul_nn (1227647377/2500000000) (4941744767/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (987430683/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4968285159/10000000000) := imul_nn (987430683/2000000000) (4968285159/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3727647377/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14941744767/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (987430683/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4968285159/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9480699/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1306775/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1312617/1048576) := imul_nn (1306775/1048576) (1312617/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1279/1024) (2921/1048576) (by norm_num) hx3
  have hc3 : (627210033/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3188916657/10000000000) := cos_encl2 _ (1279/1024) (isub (627210033/2000000000) (3188916657/10000000000) (imul_nn (126499091/400000000) (3162489547/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-2642711/1000000000) (2642711/1000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4738957923/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4747786021/5000000000) := sin_encl2 _ (1279/1024) (iadd (4738957923/5000000000) (4747786021/5000000000) (imul_nn (9486725539/10000000000) (9486762349/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-8809693/10000000000) (8809693/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (886081089/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (904893869/5000000000) := imul_nn (886081089/5000000000) (904893869/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (167372203/312500000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5388968009/10000000000) := imul_nn (167372203/312500000) (5388968009/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (8341375843/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (3350306501/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (10293063911/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (647328323/625000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (4082261/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (824333/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (827891/524288) := imul_nn (824333/524288) (827891/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3227/2048) (1779/524288) (by norm_num) hx4
  have hc4 : (-41401901/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-2988173/2000000000) := cos_encl2 _ (3227/2048) (isub (-41401901/5000000000) (-2988173/2000000000) (imul_py (-1954899/400000000) (-190907/39062500) pt6.1 hd4.1 (by norm_num)) (imul_px (-33931327/10000000000) (33931327/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (2499914293/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (10000046407/10000000000) := sin_encl2 _ (3227/2048) (iadd (2499914293/2500000000) (10000046407/10000000000) (imul_nn (1999964601/2000000000) (4999940287/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_nx (-165833/10000000000) (165833/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-40514757/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-7270873/10000000000) := imul_px (-40514757/10000000000) (-7270873/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1946507/4000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (97857691/200000000) := imul_nn (1946507/4000000) (97857691/200000000) hp4 hs4 (by norm_num)
  have hS4 : (16642236929/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (16351818/9765625) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (15159331411/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7625068859/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7270813/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1914391/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1922537/1048576) := imul_nn (1914391/1048576) (1922537/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3747/2048) (4073/1048576) (by norm_num) hx5
  have hc5 : (-2596693977/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-504315071/2000000000) := cos_encl2 _ (3747/2048) (isub (-2596693977/10000000000) (-504315071/2000000000) (imul_py (-3998663/15625000) (-639781253/2500000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-37549657/10000000000) (37549657/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (150890327/156250000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1935386981/2000000000) := sin_encl2 _ (3747/2048) (iadd (150890327/156250000) (1935386981/2000000000) (imul_nn (2416730363/2500000000) (9666994381/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-2485131/2500000000) (2485131/2500000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-566219113/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-136598221/1250000000) := imul_px (-566219113/5000000000) (-136598221/1250000000) hp5 hc5 (by norm_num)
  have hi5 : (1046271659/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2110092889/5000000000) := imul_nn (1046271659/2500000000) (2110092889/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (15509798703/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1956434483/1250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (19344418047/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2433790437/1250000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6613721/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (2131037/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2140067/1048576) := imul_nn (2131037/1048576) (2140067/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4171/2048) (4515/1048576) (by norm_num) hx6
  have hc6 : (-4530069019/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-445308621/1000000000) := cos_encl2 _ (4171/2048) (isub (-4530069019/10000000000) (-445308621/1000000000) (imul_py (-2245799217/5000000000) (-898311359/2000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-7694117/2000000000) (7694117/2000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (1783018249/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (8953854277/10000000000) := sin_encl2 _ (4171/2048) (iadd (1783018249/2000000000) (8953854277/10000000000) (imul_nn (2233607837/2500000000) (4467257087/5000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-19340103/10000000000) (19340103/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1798335673/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-877722197/5000000000) := imul_px (-1798335673/10000000000) (-877722197/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (702880933/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3554479079/10000000000) := imul_nn (702880933/2000000000) (3554479079/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1371146303/1000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1389603147/1000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (2857352839/1250000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (920992103/400000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1526177/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (2314537/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2324183/1048576) := imul_nn (2314537/1048576) (2324183/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2265/1024) (4823/1048576) (by norm_num) hx7
  have hc7 : (-6017778233/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-5943990483/10000000000) := cos_encl2 _ (2265/1024) (isub (-6017778233/10000000000) (-5943990483/10000000000) (imul_py (-747614499/1250000000) (-1495213181/2500000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-36862241/10000000000) (36862241/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (7986683077/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4020893577/5000000000) := sin_encl2 _ (2265/1024) (iadd (7986683077/10000000000) (4020893577/5000000000) (imul_nn (8014192727/10000000000) (62611543/78125000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-550193/200000000) (550193/200000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-2206392117/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1081416793/5000000000) := imul_px (-2206392117/10000000000) (-1081416793/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (2906105999/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2948486151/10000000000) := imul_nn (2906105999/10000000000) (2948486151/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (11505070913/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2933299471/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (25764928711/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (12986644363/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5695557/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5742015/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (1236725/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1241867/524288) := imul_nn (1236725/524288) (1241867/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4841/2048) (2571/524288) (by norm_num) hx8
  have hc8 : (-1431767891/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1772482749/2500000000) := cos_encl2 _ (4841/2048) (isub (-1431767891/2000000000) (-1772482749/2500000000) (imul_py (-7124428057/10000000000) (-3562171197/5000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-17205699/5000000000) (17205699/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (279291229/400000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (3526119273/5000000000) := sin_encl2 _ (4841/2048) (iadd (279291229/400000000) (3526119273/5000000000) (imul_nn (877152181/1250000000) (7017301823/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-34936723/10000000000) (34936723/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-612529569/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-481380297/2000000000) := imul_px (-612529569/2500000000) (-481380297/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (2370356193/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2413634033/10000000000) := imul_nn (2370356193/10000000000) (2413634033/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (9054952637/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (9326296399/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (3516910613/1250000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (28386922759/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1339371/4194304) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2701835/8388608) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (2613409/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2624351/1048576) := imul_nn (2613409/1048576) (2624351/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5115/2048) (5471/1048576) (by norm_num) hx9
  have hc9 : (-8028128713/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3982682377/5000000000) := cos_encl2 _ (5115/2048) (isub (-8028128713/10000000000) (-3982682377/5000000000) (imul_py (-3998400579/5000000000) (-7996692309/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-6265511/2000000000) (6265511/2000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (5962457301/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (1209197297/2000000000) := sin_encl2 _ (5115/2048) (iadd (5962457301/10000000000) (1209197297/2000000000) (imul_nn (6004181029/10000000000) (6004262757/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-2607733/625000000) (2607733/625000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2585730451/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-127179367/500000000) := imul_px (-2585730451/10000000000) (-127179367/500000000) hp9 hc9 (by norm_num)
  have hi9 : (1903997039/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1947314489/10000000000) := imul_nn (1903997039/10000000000) (1947314489/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (3234611093/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (6782709059/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (30039281943/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (473972457/156250000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5072107/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5117939/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (2738447/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2750193/1048576) := imul_nn (2738447/1048576) (2750193/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (335/128) (5873/1048576) (by norm_num) hx10
  have hc10 : (-2171065771/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-4314019903/5000000000) := cos_encl2 _ (335/128) (isub (-2171065771/2500000000) (-4314019903/5000000000) (imul_py (-8656219333/10000000000) (-8656083557/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-28043751/10000000000) (28043751/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (2479210201/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1011092937/2000000000) := sin_encl2 _ (335/128) (iadd (2479210201/5000000000) (1011092937/2000000000) (imul_nn (200276131/400000000) (1251745453/2500000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-48482873/10000000000) (48482873/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-165572497/625000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-521687759/2000000000) := imul_px (-165572497/625000000) (-521687759/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (187379411/1250000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (771092173/5000000000) := imul_nn (187379411/1250000000) (771092173/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (1910031117/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (521783783/1250000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (31538317231/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (15938210797/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2413535/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2436251/8388608) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (2851937/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2864031/1048576) := imul_nn (2851937/1048576) (2864031/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (2791/1024) (6047/1048576) (by norm_num) hx11
  have hc11 : (-9170404141/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4561821469/5000000000) := cos_encl2 _ (2791/1024) (isub (-9170404141/10000000000) (-4561821469/5000000000) (imul_py (-9147099591/10000000000) (-285842109/312500000) pt27.1 hd11.1 (by norm_num)) (imul_px (-466091/200000000) (466091/200000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (1994146281/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (818772001/2000000000) := sin_encl2 _ (2791/1024) (iadd (1994146281/5000000000) (818772001/2000000000) (imul_nn (1010260671/2500000000) (4041109883/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-26375061/5000000000) (26375061/5000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2600882/9765625) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2625016159/10000000000) := imul_px (-2600882/9765625) (-2625016159/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (229498951/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1188954179/10000000000) := imul_nn (229498951/2000000000) (1188954179/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (578379533/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (309850821/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (16342905993/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (33065375773/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (576715/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4658727/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (1477871/524288) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1484049/524288) := imul_nn (1477871/524288) (1484049/524288) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5785/2048) (3089/524288) (by norm_num) hx12
  have hc12 : (-4760232143/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-948358063/1000000000) := cos_encl2 _ (5785/2048) (isub (-4760232143/5000000000) (-948358063/1000000000) (imul_py (-9502104921/10000000000) (-1900387999/2000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-3671873/2000000000) (3671873/2000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (612009807/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (25376577/80000000) := sin_encl2 _ (5785/2048) (iadd (612009807/2000000000) (25376577/80000000) (imul_nn (3116033537/10000000000) (3116087623/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-27992251/5000000000) (27992251/5000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-528731871/2000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2607976533/10000000000) := imul_px (-528731871/2000000000) (-2607976533/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (420755429/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (220206649/2500000000) := imul_nn (420755429/5000000000) (220206649/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (-1486900289/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-264680607/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (8381830711/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (33946202369/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4425795/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2235183/8388608) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (381343/131072) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (382945/131072) := imul_nn (381343/131072) (382945/131072) hT hL13 (by norm_num)
  have hd13 := dtrig _ (5971/2048) (801/131072) (by norm_num) hx13
  have hc13 : (-4879628287/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9731678977/10000000000) := cos_encl2 _ (5971/2048) (isub (-4879628287/5000000000) (-9731678977/10000000000) (imul_py (-4872779383/5000000000) (-1949075357/2000000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-856113/625000000) (856113/625000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (272731069/1250000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (1150501727/5000000000) := sin_encl2 _ (5971/2048) (iadd (272731069/1250000000) (1150501727/5000000000) (imul_nn (89656203/400000000) (2241446931/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-59556523/10000000000) (59556523/10000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2600398587/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-513439371/2000000000) := imul_px (-2600398587/10000000000) (-513439371/2000000000) hp13 hc13 (by norm_num)
  have hi13 : (11511343/200000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (76639113/1250000000) := imul_nn (11511343/200000000) (76639113/1250000000) hp13 hs13 (by norm_num)
  have hS13 : (-1021824719/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-3625919283/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (17051444997/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (34559315273/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2129317/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (268923/1048576) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14 : (3139101/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3152355/1048576) := imul_nn (3139101/1048576) (3152355/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (3) (6627/1048576) (by norm_num) hx14
  have hc14 : (-1238605469/1250000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9890808467/10000000000) := cos_encl2 _ (3) (isub (-1238605469/1250000000) (-9890808467/10000000000) (imul_py (-9899924967/10000000000) (-2474931813/2500000000) pt36.1 hd14.1 (by norm_num)) (imul_px (-1783757/2000000000) (1783757/2000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (1348604373/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (368441901/2500000000) := sin_encl2 _ (3) (iadd (1348604373/10000000000) (368441901/2500000000) (imul_nn (176396487/1250000000) (1411200081/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-62567523/10000000000) (62567523/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-2541271199/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-78457097/312500000) := imul_px (-2541271199/10000000000) (-78457097/312500000) hp14 hc14 (by norm_num)
  have hi14 : (342322137/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (377969747/10000000000) := imul_nn (342322137/10000000000) (377969747/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-265142803/400000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-6136546387/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (34445212131/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (1746864251/500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4108691/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2076195/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15 : (1610409/524288) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1617239/524288) := imul_nn (1610409/524288) (1617239/524288) hT hL15 (by norm_num)
  have hd15 := dtrig _ (197/64) (3415/524288) (by norm_num) hx15
  have hc15 : (-9983997297/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-2493880771/2500000000) := cos_encl2 _ (197/64) (isub (-9983997297/10000000000) (-2493880771/2500000000) (imul_py (-1995973209/2000000000) (-155932099/156250000) pt39.1 hd15.1 (by norm_num)) (imul_px (-1032813/2500000000) (1032813/2500000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (28461613/500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (34962767/500000000) := sin_encl2 _ (197/64) (iadd (28461613/500000000) (34962767/500000000) (imul_nn (39639817/625000000) (19820329/312500000) pt39.2 hd15.1 (by norm_num)) (imul_nx (-16251203/2500000000) (16251203/2500000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-2471056613/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-48859527/200000000) := imul_px (-2471056613/10000000000) (-48859527/200000000) hp15 hc15 (by norm_num)
  have hi15 : (139403311/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (43266727/2500000000) := imul_nn (139403311/10000000000) (43266727/2500000000) hp15 hs15 (by norm_num)
  have hS15 : (-142181667/156250000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-8579522737/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (17292307721/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (4388793991/1250000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3973211/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16 : (1648967/524288) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (1655993/524288) := imul_nn (1648967/524288) (1655993/524288) hT hL16 (by norm_num)
  have hd16 := dtrig _ (6455/2048) (3513/524288) (by norm_num) hx16
  have hc16 : (-2500040257/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-4999280627/5000000000) := cos_encl2 _ (6455/2048) (isub (-2500040257/2500000000) (-4999280627/5000000000) (imul_py (-4999736689/5000000000) (-1249906113/1250000000) pt42.1 hd16.1 (by norm_num)) (imul_nx (-13753/200000000) (13753/200000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-8481399/500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-35622417/10000000000) := sin_encl2 _ (6455/2048) (iadd (-8481399/500000000) (-35622417/10000000000) (imul_py (-102626351/10000000000) (-51312023/5000000000) pt42.2 hd16.1 (by norm_num)) (imul_nx (-67001629/10000000000) (67001629/10000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-2394048379/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-295984697/1250000000) := imul_px (-2394048379/10000000000) (-295984697/1250000000) hp16 hc16 (by norm_num)
  have hi16 : (-20304553/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-1687233/2000000000) := imul_px (-20304553/5000000000) (-1687233/2000000000) hp16 hs16 (by norm_num)
  have hS16 : (-11493675067/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-10947400313/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (539750099/156250000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (35101915763/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (962505/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1946435/8388608) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17 : (1685023/524288) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (1692129/524288) := imul_nn (1685023/524288) (1692129/524288) hT hL17 (by norm_num)
  have hd17 := dtrig _ (1649/512) (3553/524288) (by norm_num) hx17
  have hc17 : (-249351989/250000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-9963139499/10000000000) := cos_encl2 _ (1649/512) (isub (-249351989/250000000) (-9963139499/10000000000) (imul_py (-623045249/625000000) (-398739803/400000000) pt45.1 hd17.1 (by norm_num)) (imul_nx (-669447/1250000000) (669447/1250000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-171567187/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-144541099/2000000000) := sin_encl2 _ (1649/512) (iadd (-171567187/2000000000) (-144541099/2000000000) (imul_py (-790279789/10000000000) (-790261641/10000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-33778073/5000000000) (33778073/5000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-462863387/2000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-2286332031/10000000000) := imul_px (-462863387/2000000000) (-2286332031/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (-199046361/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-41461447/2500000000) := imul_px (-199046361/10000000000) (-41461447/2500000000) hp17 hs17 (by norm_num)
  have hS17 : (-6903996001/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-1654216543/1250000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1373798399/400000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1397442799/400000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (934343/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3779813/16777216) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18 : (1719017/524288) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1726231/524288) := imul_nn (1719017/524288) (1726231/524288) hT hL18 (by norm_num)
  have hd18 := dtrig _ (6729/2048) (3607/524288) (by norm_num) hx18
  have hc18 : (-2476575207/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9886314117/10000000000) := cos_encl2 _ (6729/2048) (isub (-2476575207/2500000000) (-9886314117/10000000000) (imul_py (-9896424577/10000000000) (-309255949/312500000) pt48.1 hd18.1 (by norm_num)) (imul_nx (-9876251/10000000000) (9876251/10000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-150362741/1000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-1367422461/10000000000) := sin_encl2 _ (6729/2048) (iadd (-150362741/1000000000) (-1367422461/10000000000) (imul_py (-1435541923/10000000000) (-358876987/2500000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-68085487/10000000000) (68085487/10000000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-2231834213/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-2202322099/10000000000) := imul_px (-2231834213/10000000000) (-2202322099/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (-84689713/2500000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-60922699/2000000000) := imul_px (-84689713/2500000000) (-60922699/2000000000) hp18 hs18 (by norm_num)
  have hS18 : (-3207965243/2000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-15436054443/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (34006201123/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (216446603/62500000) := SI_step 17 hI17 hi18 (by norm_num)
  have e1 := imul_nx (7416541783/10000000000) (7769290823/10000000000) hM hS18 (by norm_num)
  have e2 := imul_nn (19287892199/5000000000) (39447393397/10000000000) hT hI18 (by norm_num)
  have e3 := icmul (-20086507917/5000000000) (-19820898891/5000000000) (((18:ℕ)):ℝ) (by positivity) hr18 (by norm_num)
  have hPR : (5819310347/10000000000) ≤ PRe 18 σ t ∧ PRe 18 σ t ≤ (3787443219/5000000000) := iadd (5819310347/10000000000) (3787443219/5000000000) (iadd (45992326181/10000000000) (2360834211/500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-18270364549/10000000000) (-8755137129/5000000000) hT hS18 (by norm_num)
  have f2 := imul_py (-16774611733/10000000000) (-3267783389/2000000000) hM hI18 (by norm_num)
  have f3 := icmul (-762207417/1250000000) (-548304291/1000000000) (((18:ℕ)):ℝ) (by positivity) hi18 (by norm_num)
  have hPI : (1775797653/5000000000) ≤ PIm 18 σ t ∧ PIm 18 σ t ≤ (5361996811/10000000000) := isub (1775797653/5000000000) (5361996811/10000000000) (isub (-482861901/2500000000) (-29426501/400000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (5819310347/10000000000)^2 ≤ PRe 18 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1775797653/5000000000)^2 ≤ PIm 18 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 18 σ t (33/64) (133/256) (729/640) (3779813/16777216) (5819310347/10000000000) (1775797653/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp18.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx1 (σ t : ℝ) (h1 : (133/256) ≤ σ) (h2 : σ ≤ (67/128)) (h3 : (363/320) ≤ t) (h4 : t ≤ (729/640)) : ZC σ t := by
  refine ⟨16, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (363/320) ≤ t ∧ t ≤ (729/640) := ⟨h3, h4⟩
  have hM : (-123/256) ≤ σ - 1 ∧ σ - 1 ≤ (-61/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5851881/8388608) := rpow_mid 2 (by norm_num) rp51 rp52 h1 h2
  have hx2 : (824483/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (828253/1048576) := imul_nn (824483/1048576) (828253/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (807/1024) (1885/1048576) (by norm_num) hx2
  have hc2 : (1407855971/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7064782471/10000000000) := cos_encl2 _ (807/1024) (isub (1407855971/2000000000) (7064782471/10000000000) (imul_nn (1410405093/2000000000) (7052036861/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-1274561/1000000000) (1274561/1000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (221167467/312500000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (44392031/62500000) := sin_encl2 _ (807/1024) (iadd (221167467/312500000) (44392031/62500000) (imul_nn (7090036223/10000000000) (7090047681/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-12677279/10000000000) (12677279/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4897311677/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1232095549/2500000000) := imul_nn (4897311677/10000000000) (1232095549/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (4923803757/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2477425411/5000000000) := imul_nn (4923803757/10000000000) (2477425411/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (14897311677/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3732095549/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4923803757/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2477425411/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (18517/32768) := rpow_mid 3 (by norm_num) rp53 rp54 h1 h2
  have hx3 : (1306775/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1312617/1048576) := imul_nn (1306775/1048576) (1312617/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1279/1024) (2921/1048576) (by norm_num) hx3
  have hc3 : (627210033/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3188916657/10000000000) := cos_encl2 _ (1279/1024) (isub (627210033/2000000000) (3188916657/10000000000) (imul_nn (126499091/400000000) (3162489547/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-2642711/1000000000) (2642711/1000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4738957923/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4747786021/5000000000) := sin_encl2 _ (1279/1024) (iadd (4738957923/5000000000) (4747786021/5000000000) (imul_nn (9486725539/10000000000) (9486762349/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-8809693/10000000000) (8809693/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (55142921/312500000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1802037651/10000000000) := imul_nn (55142921/312500000) (1802037651/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (5332975557/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1341472683/2500000000) := imul_nn (5332975557/10000000000) (1341472683/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (16661885149/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16730419847/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (5128389657/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (5160370777/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8164527/16777216) := rpow_mid 4 (by norm_num) rp55 rp56 h1 h2
  have hx4 : (824333/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (827891/524288) := imul_nn (824333/524288) (827891/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3227/2048) (1779/524288) (by norm_num) hx4
  have hc4 : (-41401901/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-2988173/2000000000) := cos_encl2 _ (3227/2048) (isub (-41401901/5000000000) (-2988173/2000000000) (imul_py (-1954899/400000000) (-190907/39062500) pt6.1 hd4.1 (by norm_num)) (imul_px (-33931327/10000000000) (33931327/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (2499914293/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (10000046407/10000000000) := sin_encl2 _ (3227/2048) (iadd (2499914293/2500000000) (10000046407/10000000000) (imul_nn (1999964601/2000000000) (4999940287/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_nx (-165833/10000000000) (165833/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-2518497/625000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-7231607/10000000000) := imul_px (-2518497/625000000) (-7231607/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (193599477/400000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (48664599/100000000) := imul_nn (193599477/400000000) (48664599/100000000) hp4 hs4 (by norm_num)
  have hS4 : (16621589197/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (209039853/125000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (15096766239/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7593600727/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3635409/8388608) := rpow_mid 5 (by norm_num) rp57 rp58 h1 h2
  have hx5 : (1914391/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1922537/1048576) := imul_nn (1914391/1048576) (1922537/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3747/2048) (4073/1048576) (by norm_num) hx5
  have hc5 : (-2596693977/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-504315071/2000000000) := cos_encl2 _ (3747/2048) (isub (-2596693977/10000000000) (-504315071/2000000000) (imul_py (-3998663/15625000) (-639781253/2500000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-37549657/10000000000) (37549657/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (150890327/156250000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1935386981/2000000000) := sin_encl2 _ (3747/2048) (iadd (150890327/156250000) (1935386981/2000000000) (imul_nn (2416730363/2500000000) (9666994381/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-2485131/2500000000) (2485131/2500000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-1125341017/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1085937157/10000000000) := imul_px (-1125341017/10000000000) (-1085937157/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (4158858229/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (209686853/500000000) := imul_nn (4158858229/10000000000) (209686853/500000000) hp5 hs5 (by norm_num)
  have hS5 : (774812409/500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (15637251083/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (4813906117/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9690469257/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3306863/8388608) := rpow_mid 6 (by norm_num) rp59 rp60 h1 h2
  have hx6 : (2131037/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2140067/1048576) := imul_nn (2131037/1048576) (2140067/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4171/2048) (4515/1048576) (by norm_num) hx6
  have hc6 : (-4530069019/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-445308621/1000000000) := cos_encl2 _ (4171/2048) (isub (-4530069019/10000000000) (-445308621/1000000000) (imul_py (-2245799217/5000000000) (-898311359/2000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-7694117/2000000000) (7694117/2000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (1783018249/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (8953854277/10000000000) := sin_encl2 _ (4171/2048) (iadd (1783018249/2000000000) (8953854277/10000000000) (imul_nn (2233607837/2500000000) (4467257087/5000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-19340103/10000000000) (19340103/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-892896511/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-871600311/5000000000) := imul_px (-892896511/5000000000) (-871600311/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (1744946299/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3529688051/10000000000) := imul_nn (1744946299/5000000000) (3529688051/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (6855227579/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (13894050461/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (11372758533/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (4582125313/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6104713/16777216) := rpow_mid 7 (by norm_num) rp61 rp62 h1 h2
  have hx7 : (2314537/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2324183/1048576) := imul_nn (2314537/1048576) (2324183/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2265/1024) (4823/1048576) (by norm_num) hx7
  have hc7 : (-6017778233/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-5943990483/10000000000) := cos_encl2 _ (2265/1024) (isub (-6017778233/10000000000) (-5943990483/10000000000) (imul_py (-747614499/1250000000) (-1495213181/2500000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-36862241/10000000000) (36862241/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (7986683077/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4020893577/5000000000) := sin_encl2 _ (2265/1024) (iadd (7986683077/10000000000) (4020893577/5000000000) (imul_nn (8014192727/10000000000) (62611543/78125000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-550193/200000000) (550193/200000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-547421113/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1073227747/5000000000) := imul_px (-547421113/2500000000) (-1073227747/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (360512433/1250000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2926159059/10000000000) := imul_nn (360512433/1250000000) (2926159059/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (5760385353/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (11747594967/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2562961653/1000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3229598203/1250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2847781/8388608) := rpow_mid 8 (by norm_num) rp63 rp64 h1 h2
  have hx8 : (1236725/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1241867/524288) := imul_nn (1236725/524288) (1241867/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4841/2048) (2571/524288) (by norm_num) hx8
  have hc8 : (-1431767891/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1772482749/2500000000) := cos_encl2 _ (4841/2048) (isub (-1431767891/2000000000) (-1772482749/2500000000) (imul_py (-7124428057/10000000000) (-3562171197/5000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-17205699/5000000000) (17205699/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (279291229/400000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (3526119273/5000000000) := sin_encl2 _ (4841/2048) (iadd (279291229/400000000) (3526119273/5000000000) (imul_nn (877152181/1250000000) (7017301823/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-34936723/10000000000) (34936723/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2430296777/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1193715049/5000000000) := imul_px (-2430296777/10000000000) (-1193715049/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (2351180451/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2394107693/10000000000) := imul_nn (2351180451/10000000000) (2394107693/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (9090473929/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (9360164869/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (27980796981/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (28230893317/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5357489/16777216) := rpow_mid 9 (by norm_num) rp65 rp66 h1 h2
  have hx9 : (2613409/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2624351/1048576) := imul_nn (2613409/1048576) (2624351/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5115/2048) (5471/1048576) (by norm_num) hx9
  have hc9 : (-8028128713/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3982682377/5000000000) := cos_encl2 _ (5115/2048) (isub (-8028128713/10000000000) (-3982682377/5000000000) (imul_py (-3998400579/5000000000) (-7996692309/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-6265511/2000000000) (6265511/2000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (5962457301/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (1209197297/2000000000) := sin_encl2 _ (5115/2048) (iadd (5962457301/10000000000) (1209197297/2000000000) (imul_nn (6004181029/10000000000) (6004262757/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-2607733/625000000) (2607733/625000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2563632207/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-504369879/2000000000) := imul_px (-2563632207/10000000000) (-504369879/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (377545029/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (965336147/5000000000) := imul_nn (377545029/2000000000) (965336147/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (3263420861/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (3419157737/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (14934261063/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (30161565611/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5026691/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (317007/1048576) := rpow_mid 10 (by norm_num) rp67 rp68 h1 h2
  have hx10 : (2738447/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2750193/1048576) := imul_nn (2738447/1048576) (2750193/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (335/128) (5873/1048576) (by norm_num) hx10
  have hc10 : (-2171065771/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-4314019903/5000000000) := cos_encl2 _ (335/128) (isub (-2171065771/2500000000) (-4314019903/5000000000) (imul_py (-8656219333/10000000000) (-8656083557/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-28043751/10000000000) (28043751/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (2479210201/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1011092937/2000000000) := sin_encl2 _ (335/128) (iadd (2479210201/5000000000) (1011092937/2000000000) (imul_nn (200276131/400000000) (1251745453/2500000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-48482873/10000000000) (48482873/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2625438869/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-646270663/2500000000) := imul_px (-2625438869/10000000000) (-646270663/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (742806411/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (764187667/5000000000) := imul_nn (742806411/5000000000) (764187667/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (3901402853/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2126616411/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (7838533737/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (6337988189/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4782067/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4827075/16777216) := rpow_mid 11 (by norm_num) rp69 rp70 h1 h2
  have hx11 : (2851937/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2864031/1048576) := imul_nn (2851937/1048576) (2864031/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (2791/1024) (6047/1048576) (by norm_num) hx11
  have hc11 : (-9170404141/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4561821469/5000000000) := cos_encl2 _ (2791/1024) (isub (-9170404141/10000000000) (-4561821469/5000000000) (imul_py (-9147099591/10000000000) (-285842109/312500000) pt27.1 hd11.1 (by norm_num)) (imul_px (-466091/200000000) (466091/200000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (1994146281/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (818772001/2000000000) := sin_encl2 _ (2791/1024) (iadd (1994146281/5000000000) (818772001/2000000000) (imul_nn (1010260671/2500000000) (4041109883/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-26375061/5000000000) (26375061/5000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-263847283/1000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2600543011/10000000000) := imul_px (-263847283/1000000000) (-2600543011/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (17762447/156250000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1177869397/10000000000) := imul_nn (17762447/156250000) (1177869397/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1262930023/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1652689811/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (8122732889/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (16433905171/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4569153/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4613725/16777216) := rpow_mid 12 (by norm_num) rp71 rp72 h1 h2
  have hx12 : (1477871/524288) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1484049/524288) := imul_nn (1477871/524288) (1484049/524288) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5785/2048) (3089/524288) (by norm_num) hx12
  have hc12 : (-4760232143/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-948358063/1000000000) := cos_encl2 _ (5785/2048) (isub (-4760232143/5000000000) (-948358063/1000000000) (imul_py (-9502104921/10000000000) (-1900387999/2000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-3671873/2000000000) (3671873/2000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (612009807/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (25376577/80000000) := sin_encl2 _ (5785/2048) (iadd (612009807/2000000000) (25376577/80000000) (imul_nn (3116033537/10000000000) (3116087623/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-27992251/5000000000) (27992251/5000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-523624469/2000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2582784347/10000000000) := imul_px (-523624469/2000000000) (-2582784347/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (833382143/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (436159029/5000000000) := imul_nn (833382143/10000000000) (436159029/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-677596161/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-116261817/1250000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (33324313699/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (84350321/25000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4381673/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (553225/2097152) := rpow_mid 13 (by norm_num) rp73 rp74 h1 h2
  have hx13 : (381343/131072) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (382945/131072) := imul_nn (381343/131072) (382945/131072) hT hL13 (by norm_num)
  have hd13 := dtrig _ (5971/2048) (801/131072) (by norm_num) hx13
  have hc13 : (-4879628287/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9731678977/10000000000) := cos_encl2 _ (5971/2048) (isub (-4879628287/5000000000) (-9731678977/10000000000) (imul_py (-4872779383/5000000000) (-1949075357/2000000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-856113/625000000) (856113/625000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (272731069/1250000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (1150501727/5000000000) := sin_encl2 _ (5971/2048) (iadd (272731069/1250000000) (1150501727/5000000000) (imul_nn (89656203/400000000) (2241446931/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-59556523/10000000000) (59556523/10000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-1287237339/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-508320749/2000000000) := imul_px (-1287237339/5000000000) (-508320749/2000000000) hp13 hc13 (by norm_num)
  have hi13 : (569829159/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (121400131/2000000000) := imul_nn (569829159/10000000000) (121400131/2000000000) hp13 hs13 (by norm_num)
  have hS13 : (-3929667/10000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-3471698281/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (16947071429/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (6869425811/2000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2107479/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4258639/16777216) := rpow_mid 14 (by norm_num) rp75 rp76 h1 h2
  have hx14 : (3139101/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3152355/1048576) := imul_nn (3139101/1048576) (3152355/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (3) (6627/1048576) (by norm_num) hx14
  have hc14 : (-1238605469/1250000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9890808467/10000000000) := cos_encl2 _ (3) (isub (-1238605469/1250000000) (-9890808467/10000000000) (imul_py (-9899924967/10000000000) (-2474931813/2500000000) pt36.1 hd14.1 (by norm_num)) (imul_px (-1783757/2000000000) (1783757/2000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (1348604373/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (368441901/2500000000) := sin_encl2 _ (3) (iadd (1348604373/10000000000) (368441901/2500000000) (imul_nn (176396487/1250000000) (1411200081/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-62567523/10000000000) (62567523/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-2515208033/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-2484878437/10000000000) := imul_px (-2515208033/10000000000) (-2484878437/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (13552453/400000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (187046653/5000000000) := imul_nn (13552453/400000000) (187046653/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-6444875033/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-2978288359/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (34232954183/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (34721222361/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4065457/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (513587/2097152) := rpow_mid 15 (by norm_num) rp77 rp78 h1 h2
  have hx15 : (1610409/524288) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1617239/524288) := imul_nn (1610409/524288) (1617239/524288) hT hL15 (by norm_num)
  have hd15 := dtrig _ (197/64) (3415/524288) (by norm_num) hx15
  have hc15 : (-9983997297/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-2493880771/2500000000) := cos_encl2 _ (197/64) (isub (-9983997297/10000000000) (-2493880771/2500000000) (imul_py (-1995973209/2000000000) (-155932099/156250000) pt39.1 hd15.1 (by norm_num)) (imul_px (-1032813/2500000000) (1032813/2500000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (28461613/500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (34962767/500000000) := sin_encl2 _ (197/64) (iadd (28461613/500000000) (34962767/500000000) (imul_nn (39639817/625000000) (19820329/312500000) pt39.2 hd15.1 (by norm_num)) (imul_nx (-16251203/2500000000) (16251203/2500000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-611263659/2500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-1208634977/5000000000) := imul_px (-611263659/2500000000) (-1208634977/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (137936429/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (171245791/10000000000) := imul_nn (137936429/10000000000) (171245791/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (-8889929669/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-523365417/625000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (8592722653/2500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (4361558519/1250000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (982603/4194304) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (124163/524288) := rpow_mid 16 (by norm_num) rp79 rp80 h1 h2
  have hx16 : (1648967/524288) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (1655993/524288) := imul_nn (1648967/524288) (1655993/524288) hT hL16 (by norm_num)
  have hd16 := dtrig _ (6455/2048) (3513/524288) (by norm_num) hx16
  have hc16 : (-2500040257/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-4999280627/5000000000) := cos_encl2 _ (6455/2048) (isub (-2500040257/2500000000) (-4999280627/5000000000) (imul_py (-4999736689/5000000000) (-1249906113/1250000000) pt42.1 hd16.1 (by norm_num)) (imul_nx (-13753/200000000) (13753/200000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-8481399/500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-35622417/10000000000) := sin_encl2 _ (6455/2048) (iadd (-8481399/500000000) (-35622417/10000000000) (imul_py (-102626351/10000000000) (-51312023/5000000000) pt42.2 hd16.1 (by norm_num)) (imul_nx (-67001629/10000000000) (67001629/10000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-1184129709/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-1171185527/5000000000) := imul_px (-1184129709/5000000000) (-1171185527/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (-2008583/500000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-2086323/2500000000) := imul_px (-2008583/500000000) (-2086323/2500000000) hp16 hs16 (by norm_num)
  have hS16 : (-11258189087/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-5358108863/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (4291339869/1250000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1744206143/500000000) := SI_step 15 hI15 hi16 (by norm_num)
  have e1 := imul_nx (510694751/1000000000) (2704604019/5000000000) hM hS16 (by norm_num)
  have e2 := imul_nn (38943909311/10000000000) (9933799049/2500000000) hT hI16 (by norm_num)
  have e3 := icmul (-1184129709/312500000) (-1171185527/312500000) (((16:ℕ)):ℝ) (by positivity) hr16 (by norm_num)
  have hPR : (6158706133/10000000000) ≤ PRe 16 σ t ∧ PRe 16 σ t ≤ (766646737/1000000000) := iadd (6158706133/10000000000) (766646737/1000000000) (iadd (44050856821/10000000000) (22572202117/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-12823781007/10000000000) (-6078104741/5000000000) hT hS16 (by norm_num)
  have f2 := imul_py (-8380365453/5000000000) (-65442933/40000000) hM hI16 (by norm_num)
  have f3 := icmul (-2008583/31250000) (-2086323/156250000) (((16:ℕ)):ℝ) (by positivity) hi16 (by norm_num)
  have hPI : (734095383/2000000000) ≤ PIm 16 σ t ∧ PIm 16 σ t ≤ (327954249/625000000) := isub (734095383/2000000000) (327954249/625000000) (isub (3536952243/10000000000) (287782589/625000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6158706133/10000000000)^2 ≤ PRe 16 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (734095383/2000000000)^2 ≤ PIm 16 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 16 σ t (133/256) (67/128) (729/640) (124163/524288) (6158706133/10000000000) (734095383/2000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp16.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx2 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (133/256)) (h3 : (729/640) ≤ t) (h4 : t ≤ (183/160)) : ZC σ t := by
  refine ⟨19, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (729/640) ≤ t ∧ t ≤ (183/160) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-123/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11703757/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (413791/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (415649/524288) := imul_nn (413791/524288) (415649/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (405/512) (929/524288) (by norm_num) hx2
  have hc2 : (3509312181/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1760958651/2500000000) := cos_encl2 _ (405/512) (isub (3509312181/5000000000) (1760958651/2500000000) (imul_nn (7031223963/10000000000) (7031235003/10000000000) pt81.1 hd2.1 (by norm_num)) (imul_px (-12599601/10000000000) (12599601/10000000000) pt81.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (709820749/1000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1780784081/2500000000) := sin_encl2 _ (405/512) (iadd (709820749/1000000000) (1780784081/2500000000) (imul_nn (284426653/400000000) (7110677489/10000000000) pt81.2 hd2.1 (by norm_num)) (imul_px (-2491767/2000000000) (2491767/2000000000) pt81.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (306011267/625000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4927091943/10000000000) := imul_nn (306011267/625000000) (4927091943/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (198067893/400000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (311410169/625000000) := imul_nn (198067893/400000000) (311410169/625000000) hp2 hs2 (by norm_num)
  have hS2 : (931011267/625000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14927091943/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (198067893/400000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (311410169/625000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9480699/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (164007/131072) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (164697/131072) := imul_nn (164007/131072) (164697/131072) hT hL3 (by norm_num)
  have hd3 := dtrig _ (321/256) (345/131072) (by norm_num) hx3
  have hc3 : (3091108309/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (628228159/2000000000) := cos_encl2 _ (321/256) (isub (3091108309/10000000000) (628228159/2000000000) (imul_nn (1558059577/5000000000) (62322599/200000000) pt82.1 hd3.1 (by norm_num)) (imul_px (-5002169/2000000000) (5002169/2000000000) pt82.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9493856029/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1902058627/2000000000) := sin_encl2 _ (321/256) (iadd (9493856029/10000000000) (1902058627/2000000000) (imul_nn (9502058123/10000000000) (9502091041/10000000000) pt82.2 hd3.1 (by norm_num)) (imul_px (-4101047/5000000000) (4101047/5000000000) pt82.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1746765819/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (71306951/400000000) := imul_nn (1746765819/10000000000) (71306951/400000000) hp3 hc3 (by norm_num)
  have hi3 : (5364918193/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5397322587/10000000000) := imul_nn (5364918193/10000000000) (5397322587/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (16642946091/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8354882859/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (5158307759/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10379885291/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (4082261/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1655781/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1663003/1048576) := imul_nn (1655781/1048576) (1663003/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3241/2048) (3611/1048576) (by norm_num) hx4
  have hc4 : (-75832087/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-82793849/10000000000) := cos_encl2 _ (3241/2048) (isub (-75832087/5000000000) (-82793849/10000000000) (imul_py (-1465367/125000000) (-117228663/10000000000) pt83.1 hd4.1 (by norm_num)) (imul_px (-17217407/5000000000) (17217407/5000000000) pt83.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9998849843/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4999858273/5000000000) := sin_encl2 _ (3241/2048) (iadd (9998849843/10000000000) (4999858273/5000000000) (imul_nn (2499813387/2500000000) (9999312841/10000000000) pt83.2 hd4.1 (by norm_num)) (imul_nx (-80741/2000000000) (80741/2000000000) pt83.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-14841437/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-20145541/5000000000) := imul_px (-14841437/2000000000) (-20145541/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (4865874619/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4892723153/10000000000) := imul_nn (4865874619/10000000000) (4892723153/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (8284369453/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4167368659/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (15182490137/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3818152111/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7270813/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (961037/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (965107/524288) := imul_nn (961037/524288) (965107/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1881/1024) (2035/524288) (by norm_num) hx5
  have hc5 : (-2667326467/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-103696407/400000000) := cos_encl2 _ (1881/1024) (isub (-2667326467/10000000000) (-103696407/400000000) (imul_py (-2629878227/10000000000) (-525971683/2000000000) pt84.1 hd5.1 (by norm_num)) (imul_px (-468103/125000000) (468103/125000000) pt84.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9637711097/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9658199281/10000000000) := sin_encl2 _ (1881/1024) (iadd (9637711097/10000000000) (9658199281/10000000000) (imul_nn (192958377/200000000) (1205998941/1250000000) pt84.2 hd5.1 (by norm_num)) (imul_nx (-10207753/10000000000) (10207753/10000000000) pt84.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-581620799/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1123483753/10000000000) := imul_px (-581620799/5000000000) (-1123483753/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (4176735587/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1053003757/2500000000) := imul_nn (4176735587/10000000000) (1053003757/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (3851374327/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (15545990883/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (4839806431/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1217788967/625000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6613721/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (2139639/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2148873/1048576) := imul_nn (2139639/1048576) (2148873/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1047/512) (4617/1048576) (by norm_num) hx6
  have hc6 : (-4604780459/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-226319393/500000000) := cos_encl2 _ (1047/512) (isub (-4604780459/10000000000) (-226319393/500000000) (imul_py (-4565606289/10000000000) (-456556203/1000000000) pt85.1 hd6.1 (by norm_num)) (imul_px (-3917417/1000000000) (3917417/1000000000) pt85.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (8876733887/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (8917025907/10000000000) := sin_encl2 _ (1047/512) (iadd (8876733887/10000000000) (8917025907/10000000000) (imul_nn (4448418387/5000000000) (444846151/500000000) pt85.2 hd6.1 (by norm_num)) (imul_nx (-20102887/10000000000) (20102887/10000000000) pt85.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1827994437/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1784340527/10000000000) := imul_px (-1827994437/10000000000) (-1784340527/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (3499283869/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3539859043/10000000000) := imul_nn (3499283869/10000000000) (3539859043/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (13577502871/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3440412589/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (22858509593/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (4604896503/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1526177/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (1162091/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1166997/524288) := imul_nn (1162091/524288) (1166997/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4549/2048) (2453/524288) (by norm_num) hx7
  have hc7 : (-6092244141/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-3008853541/5000000000) := cos_encl2 _ (4549/2048) (isub (-6092244141/10000000000) (-3008853541/5000000000) (imul_py (-6055008749/10000000000) (-3027471237/5000000000) pt86.1 hd7.1 (by norm_num)) (imul_px (-581803/156250000) (581803/156250000) pt86.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (198250739/250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (7986776127/10000000000) := sin_encl2 _ (4549/2048) (iadd (198250739/250000000) (7986776127/10000000000) (imul_nn (7958359289/10000000000) (3979223199/5000000000) pt86.2 hd7.1 (by norm_num)) (imul_nx (-28329729/10000000000) (28329729/10000000000) pt86.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-2233694717/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-34213387/156250000) := imul_px (-2233694717/10000000000) (-34213387/156250000) hp7 hc7 (by norm_num)
  have hi7 : (2885491543/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2928316599/10000000000) := imul_nn (2885491543/10000000000) (2928316599/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (5671904077/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2892998397/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1609000071/625000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (12976399557/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5695557/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5742015/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (2483671/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2493993/1048576) := imul_nn (2483671/1048576) (2493993/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4861/2048) (5161/1048576) (by norm_num) hx8
  have hc8 : (-7226810059/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1789583499/2500000000) := cos_encl2 _ (4861/2048) (isub (-7226810059/10000000000) (-1789583499/2500000000) (imul_py (-7192615589/10000000000) (-3596264233/5000000000) pt87.1 hd8.1 (by norm_num)) (imul_px (-3419447/1000000000) (3419447/1000000000) pt87.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (1382381649/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (3491397629/5000000000) := sin_encl2 _ (4861/2048) (iadd (1382381649/2000000000) (3491397629/5000000000) (imul_nn (277892387/400000000) (1736848457/2500000000) pt87.2 hd8.1 (by norm_num)) (imul_nx (-3540143/1000000000) (3540143/1000000000) pt87.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2473381267/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-303765381/1250000000) := imul_px (-2473381267/10000000000) (-303765381/1250000000) hp8 hc8 (by norm_num)
  have hi8 : (2346466027/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (477973403/2000000000) := imul_nn (2346466027/10000000000) (477973403/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (8870426887/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (457093527/500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (28090467163/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (28342666129/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1339371/4194304) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2701835/8388608) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (2624113/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2635151/1048576) := imul_nn (2624113/1048576) (2635151/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (321/128) (5519/1048576) (by norm_num) hx9
  have hc9 : (-4044557999/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8026666043/10000000000) := cos_encl2 _ (321/128) (isub (-4044557999/5000000000) (-8026666043/10000000000) (imul_py (-2014486707/2500000000) (-8057835213/10000000000) pt88.1 hd9.1 (by norm_num)) (imul_px (-3116917/1000000000) (3116917/1000000000) pt88.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (1175891289/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (5964361717/10000000000) := sin_encl2 _ (321/128) (iadd (1175891289/2000000000) (5964361717/10000000000) (imul_nn (5921868067/10000000000) (1184390019/2000000000) pt88.2 hd9.1 (by norm_num)) (imul_nx (-21205811/5000000000) (21205811/5000000000) pt88.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2605373469/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1281581369/5000000000) := imul_px (-2605373469/10000000000) (-1281581369/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (938746149/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1921024471/10000000000) := imul_nn (938746149/5000000000) (1921024471/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (3132526709/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (3289353901/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (29967959461/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (151318453/50000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5072107/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5117939/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (171887/65536) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (172625/65536) := imul_nn (171887/65536) (172625/65536) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5383/2048) (369/65536) (by norm_num) hx10
  have hc10 : (-4369772843/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-4342061143/5000000000) := cos_encl2 _ (5383/2048) (isub (-4369772843/5000000000) (-4342061143/5000000000) (imul_py (-4355951517/5000000000) (-4355882469/5000000000) pt89.1 hd10.1 (by norm_num)) (imul_px (-6910663/2500000000) (6910663/2500000000) pt89.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (4860324577/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (4958507021/10000000000) := sin_encl2 _ (5383/2048) (iadd (4860324577/10000000000) (4958507021/10000000000) (imul_nn (613672111/1250000000) (490945471/1000000000) pt89.2 hd10.1 (by norm_num)) (imul_nx (-49052311/10000000000) (49052311/10000000000) pt89.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-333253009/1250000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-1312696857/5000000000) := imul_px (-333253009/1250000000) (-1312696857/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (1469378847/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (756303563/5000000000) := imul_nn (1469378847/10000000000) (756303563/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (1799514673/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (494164261/1250000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (7859334577/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (15888148863/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2413535/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2436251/8388608) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (2863703/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2875817/1048576) := imul_nn (2863703/1048576) (2875817/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5605/2048) (6057/1048576) (by norm_num) hx11
  have hc11 : (-9214653611/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-366760151/400000000) := cos_encl2 _ (5605/2048) (isub (-9214653611/10000000000) (-366760151/400000000) (imul_py (-919190537/1000000000) (-574484501/625000000) pt90.1 hd11.1 (by norm_num)) (imul_px (-22748241/10000000000) (22748241/10000000000) pt90.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (776993823/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1995613581/5000000000) := sin_encl2 _ (5605/2048) (iadd (776993823/2000000000) (1995613581/5000000000) (imul_nn (3938065287/10000000000) (393813099/1000000000) pt90.2 hd11.1 (by norm_num)) (imul_nx (-13274043/2500000000) (13274043/2500000000) pt90.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-535230853/2000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-659516797/2500000000) := imul_px (-535230853/2000000000) (-659516797/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (139720871/1250000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1159147163/10000000000) := imul_nn (139720871/1250000000) (1159147163/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (922875081/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (13152469/100000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (8138776319/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (32935444889/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (576715/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4658727/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (741989/262144) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (745115/262144) := imul_nn (741989/262144) (745115/262144) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5809/2048) (1563/262144) (by norm_num) hx12
  have hc12 : (-9555882373/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9519884663/10000000000) := cos_encl2 _ (5809/2048) (isub (-9555882373/10000000000) (-9519884663/10000000000) (imul_py (-9537968287/10000000000) (-9537798749/10000000000) pt91.1 hd12.1 (by norm_num)) (imul_px (-8957043/5000000000) (8957043/5000000000) pt91.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (2947601097/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (765348083/2500000000) := sin_encl2 _ (5809/2048) (iadd (2947601097/10000000000) (765348083/2500000000) (imul_nn (3004470011/10000000000) (1502261709/5000000000) pt91.2 hd12.1 (by norm_num)) (imul_nx (-28434457/5000000000) (28434457/5000000000) pt91.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-331686789/1250000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2617960111/10000000000) := imul_px (-331686789/1250000000) (-2617960111/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (810587771/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (212523209/2500000000) := imul_nn (810587771/10000000000) (212523209/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (-1730619231/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-1302713211/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (33365693047/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1351421509/400000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4425795/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2235183/8388608) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (3063559/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3076345/1048576) := imul_nn (3063559/1048576) (3076345/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (1499/512) (6393/1048576) (by norm_num) hx13
  have hc13 : (-1957026569/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4879536173/5000000000) := cos_encl2 _ (1499/512) (isub (-1957026569/2000000000) (-4879536173/5000000000) (imul_py (-76345261/78125000) (-9772011783/10000000000) pt92.1 hd13.1 (by norm_num)) (imul_px (-12939437/10000000000) (12939437/10000000000) pt92.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (1031349801/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (1090949023/5000000000) := sin_encl2 _ (1499/512) (iadd (1031349801/5000000000) (1090949023/5000000000) (imul_nn (2122279101/10000000000) (2122318547/10000000000) pt92.2 hd13.1 (by norm_num)) (imul_nx (-59579499/10000000000) (59579499/10000000000) pt92.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-1303646719/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2574423169/10000000000) := imul_px (-1303646719/5000000000) (-2574423169/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (544135903/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (290688361/5000000000) := imul_nn (544135903/10000000000) (290688361/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-4337912669/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-193856819/500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (678196579/200000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (34366914447/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2129317/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (268923/1048576) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14 : (3152011/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3165045/1048576) := imul_nn (3152011/1048576) (3165045/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (6169/2048) (6517/1048576) (by norm_num) hx14
  have hc14 : (-2481108133/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-4954101481/5000000000) := cos_encl2 _ (6169/2048) (isub (-2481108133/2500000000) (-4954101481/5000000000) (imul_py (-9916413509/10000000000) (-1983244397/2000000000) pt93.1 hd14.1 (by norm_num)) (imul_px (-8019023/10000000000) (8019023/10000000000) pt93.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (1228592869/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (675940353/5000000000) := sin_encl2 _ (6169/2048) (iadd (1228592869/10000000000) (675940353/5000000000) (imul_nn (1290224327/10000000000) (40320289/312500000) pt93.2 hd14.1 (by norm_num)) (imul_nx (-30815729/5000000000) (30815729/5000000000) pt93.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-101810767/400000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-314380303/1250000000) := imul_px (-101810767/400000000) (-314380303/1250000000) hp14 hc14 (by norm_num)
  have hi14 : (77964773/2500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (346710029/10000000000) := imul_nn (77964773/2500000000) (346710029/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-1720795461/2500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-1598044701/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (17110844021/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (8678406119/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4108691/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2076195/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15 : (3234131/1048576) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (3247789/1048576) := imul_nn (3234131/1048576) (3247789/1048576) hT hL15 (by norm_num)
  have hd15 := dtrig _ (3165/1024) (6829/1048576) (by norm_num) hx15
  have hc15 : (-9990418817/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-4991798307/5000000000) := cos_encl2 _ (3165/1024) (isub (-9990418817/10000000000) (-4991798307/5000000000) (imul_py (-624194601/625000000) (-1997380363/2000000000) pt94.1 hd15.1 (by norm_num)) (imul_px (-3305201/10000000000) (3305201/10000000000) pt94.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (442452043/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (572547797/10000000000) := sin_encl2 _ (3165/1024) (iadd (442452043/10000000000) (572547797/10000000000) (imul_nn (253747269/5000000000) (253752651/5000000000) pt94.2 hd15.1 (by norm_num)) (imul_nx (-13008499/2000000000) (13008499/2000000000) pt94.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-49452919/200000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-1222476767/5000000000) := imul_px (-49452919/200000000) (-1222476767/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (108355207/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (141706571/10000000000) := imul_nn (108355207/10000000000) (141706571/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (-4677913897/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-4418566169/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (34330043249/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (34855331047/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3973211/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16 : (3311353/1048576) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3325191/1048576) := imul_nn (3311353/1048576) (3325191/1048576) hT hL16 (by norm_num)
  have hd16 := dtrig _ (6481/2048) (6919/1048576) (by norm_num) hx16
  have hc16 : (-9998879491/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-4997816171/5000000000) := cos_encl2 _ (6481/2048) (isub (-9998879491/10000000000) (-4997816171/5000000000) (imul_py (-4998682369/5000000000) (-1999429419/2000000000) pt95.1 hd16.1 (by norm_num)) (imul_nx (-1514753/10000000000) (1514753/10000000000) pt95.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-288602/9765625) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-163588773/10000000000) := sin_encl2 _ (6481/2048) (iadd (-288602/9765625) (-163588773/10000000000) (imul_py (-22956111/1000000000) (-229556111/10000000000) pt95.2 hd16.1 (by norm_num)) (imul_nx (-32983669/5000000000) (32983669/5000000000) pt95.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-1196870789/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-473436789/2000000000) := imul_px (-1196870789/5000000000) (-473436789/2000000000) hp16 hc16 (by norm_num)
  have hi16 : (-70749801/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-2421337/625000000) := imul_px (-70749801/10000000000) (-2421337/625000000) hp16 hs16 (by norm_num)
  have hS16 : (-2937392343/2500000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-11204316283/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (4282411681/1250000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (6963317931/2000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (962505/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1946435/8388608) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17 : (3383971/1048576) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (3397981/1048576) := imul_nn (3383971/1048576) (3397981/1048576) hT hL17 (by norm_num)
  have hd17 := dtrig _ (6623/2048) (7005/1048576) (by norm_num) hx17
  have hc17 : (-4981798099/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-621941257/625000000) := cos_encl2 _ (6623/2048) (isub (-4981798099/5000000000) (-621941257/625000000) (imul_py (-9957439253/10000000000) (-9957217057/10000000000) pt96.1 hd17.1 (by norm_num)) (imul_nx (-1231389/2000000000) (1231389/2000000000) pt96.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-61759467/625000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-171017957/2000000000) := sin_encl2 _ (6623/2048) (iadd (-61759467/625000000) (-171017957/2000000000) (imul_py (-14400483/156250000) (-184322069/2000000000) pt96.2 hd17.1 (by norm_num)) (imul_nx (-831507/125000000) (831507/125000000) pt96.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-2311884447/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-17840313/78125000) := imul_px (-2311884447/10000000000) (-17840313/78125000) hp17 hc17 (by norm_num)
  have hi17 : (-229283883/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-49056303/2500000000) := imul_px (-229283883/10000000000) (-49056303/2500000000) hp17 hs17 (by norm_num)
  have hS17 : (-14061453819/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-13487876347/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (6806001913/2000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (34620364443/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (934343/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3779813/16777216) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18 : (3452241/1048576) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (3466927/1048576) := imul_nn (3452241/1048576) (3466927/1048576) hT hL18 (by norm_num)
  have hd18 := dtrig _ (6757/2048) (7343/1048576) (by norm_num) hx18
  have hc18 : (-4943436561/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-4932316093/5000000000) := cos_encl2 _ (6757/2048) (isub (-4943436561/5000000000) (-4932316093/5000000000) (imul_py (-2468968433/2500000000) (-1234453947/1250000000) pt97.1 hd18.1 (by norm_num)) (imul_nx (-1099939/1000000000) (1099939/1000000000) pt97.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-819932647/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-1501508639/10000000000) := sin_encl2 _ (6757/2048) (iadd (-819932647/5000000000) (-1501508639/10000000000) (imul_py (-98169139/625000000) (-1570667709/10000000000) pt97.2 hd18.1 (by norm_num)) (imul_nx (-6915907/1000000000) (6915907/1000000000) pt97.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-2227457259/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-2197492129/10000000000) := imul_px (-2227457259/10000000000) (-2197492129/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (-184726243/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-334483167/10000000000) := imul_px (-184726243/5000000000) (-334483167/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (-8144455539/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-3921342119/2500000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (33660557079/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (8571470319/2500000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3633851/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3675893/16777216) := rpow_mid 19 (by norm_num) rp99 rp100 h1 h2
  have hx19 : (3516819/1048576) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (3531373/1048576) := imul_nn (3516819/1048576) (3531373/1048576) hT hL19 (by norm_num)
  have hd19 := dtrig _ (6883/2048) (7277/1048576) (by norm_num) hx19
  have hc19 : (-1955141697/2000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-19033761/19531250) := cos_encl2 _ (6883/2048) (isub (-1955141697/2000000000) (-19033761/19531250) (imul_py (-4880307291/5000000000) (-1952075907/2000000000) pt98.1 hd19.1 (by norm_num)) (imul_nx (-15093903/10000000000) (15093903/10000000000) pt98.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-448537307/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2107159013/10000000000) := sin_encl2 _ (6883/2048) (iadd (-448537307/2000000000) (-2107159013/10000000000) (imul_py (-1087474481/5000000000) (-1087448293/5000000000) pt98.2 hd19.1 (by norm_num)) (imul_nx (-67737573/10000000000) (67737573/10000000000) pt98.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-535465157/2500000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-84430971/400000000) := imul_px (-535465157/2500000000) (-84430971/400000000) hp19 hc19 (by norm_num)
  have hi19 : (-98274657/2000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-456398837/10000000000) := imul_px (-98274657/2000000000) (-456398837/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-9215385853/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-17796142751/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (16584591897/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (33829482439/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have e1 := imul_nx (4275245231/5000000000) (4463702523/5000000000) hM hS19 (by norm_num)
  have e2 := imul_nn (7556354683/2000000000) (1934623527/500000000) hT hI19 (by norm_num)
  have e3 := icmul (-10173837983/2500000000) (-1604188449/400000000) (((19:ℕ)):ℝ) (by positivity) hr19 (by norm_num)
  have hPR : (1127382389/2000000000) ≤ PRe 19 σ t ∧ PRe 19 σ t ≤ (7515164361/10000000000) := iadd (1127382389/2000000000) (7515164361/10000000000) (iadd (46332263877/10000000000) (23809937793/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-21080195139/10000000000) (-5067729713/2500000000) hT hS19 (by norm_num)
  have f2 := imul_py (-16386155557/10000000000) (-3984189069/2500000000) hM hI19 (by norm_num)
  have f3 := icmul (-1867218483/2000000000) (-8671577903/10000000000) (((19:ℕ)):ℝ) (by positivity) hi19 (by norm_num)
  have hPI : (22050869/62500000) ≤ PIm 19 σ t ∧ PIm 19 σ t ≤ (34070807/62500000) := isub (22050869/62500000) (34070807/62500000) (isub (-5143438863/10000000000) (-776952659/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1127382389/2000000000)^2 ≤ PRe 19 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (22050869/62500000)^2 ≤ PIm 19 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 19 σ t (33/64) (133/256) (183/160) (3675893/16777216) (1127382389/2000000000) (22050869/62500000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp19.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx3 (σ t : ℝ) (h1 : (133/256) ≤ σ) (h2 : σ ≤ (67/128)) (h3 : (729/640) ≤ t) (h4 : t ≤ (183/160)) : ZC σ t := by
  refine ⟨16, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (729/640) ≤ t ∧ t ≤ (183/160) := ⟨h3, h4⟩
  have hM : (-123/256) ≤ σ - 1 ∧ σ - 1 ≤ (-61/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5851881/8388608) := rpow_mid 2 (by norm_num) rp51 rp52 h1 h2
  have hx2 : (413791/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (415649/524288) := imul_nn (413791/524288) (415649/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (405/512) (929/524288) (by norm_num) hx2
  have hc2 : (3509312181/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1760958651/2500000000) := cos_encl2 _ (405/512) (isub (3509312181/5000000000) (1760958651/2500000000) (imul_nn (7031223963/10000000000) (7031235003/10000000000) pt81.1 hd2.1 (by norm_num)) (imul_px (-12599601/10000000000) (12599601/10000000000) pt81.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (709820749/1000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1780784081/2500000000) := sin_encl2 _ (405/512) (iadd (709820749/1000000000) (1780784081/2500000000) (imul_nn (284426653/400000000) (7110677489/10000000000) pt81.2 hd2.1 (by norm_num)) (imul_px (-2491767/2000000000) (2491767/2000000000) pt81.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2441470701/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2456884497/5000000000) := imul_nn (2441470701/5000000000) (2456884497/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (4938308341/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4969089761/10000000000) := imul_nn (4938308341/10000000000) (4969089761/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (7441470701/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7456884497/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4938308341/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4969089761/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (18517/32768) := rpow_mid 3 (by norm_num) rp53 rp54 h1 h2
  have hx3 : (164007/131072) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (164697/131072) := imul_nn (164007/131072) (164697/131072) hT hL3 (by norm_num)
  have hd3 := dtrig _ (321/256) (345/131072) (by norm_num) hx3
  have hc3 : (3091108309/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (628228159/2000000000) := cos_encl2 _ (321/256) (isub (3091108309/10000000000) (628228159/2000000000) (imul_nn (1558059577/5000000000) (62322599/200000000) pt82.1 hd3.1 (by norm_num)) (imul_px (-5002169/2000000000) (5002169/2000000000) pt82.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9493856029/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1902058627/2000000000) := sin_encl2 _ (321/256) (iadd (9493856029/10000000000) (1902058627/2000000000) (imul_nn (9502058123/10000000000) (9502091041/10000000000) pt82.2 hd3.1 (by norm_num)) (imul_px (-4101047/5000000000) (4101047/5000000000) pt82.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (217410733/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1775039799/10000000000) := imul_nn (217410733/1250000000) (1775039799/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2670972341/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2687104767/5000000000) := imul_nn (2670972341/5000000000) (2687104767/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (8311113633/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16688808793/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (10280253023/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2068659859/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8164527/16777216) := rpow_mid 4 (by norm_num) rp55 rp56 h1 h2
  have hx4 : (1655781/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1663003/1048576) := imul_nn (1655781/1048576) (1663003/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3241/2048) (3611/1048576) (by norm_num) hx4
  have hc4 : (-75832087/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-82793849/10000000000) := cos_encl2 _ (3241/2048) (isub (-75832087/5000000000) (-82793849/10000000000) (imul_py (-1465367/125000000) (-117228663/10000000000) pt83.1 hd4.1 (by norm_num)) (imul_px (-17217407/5000000000) (17217407/5000000000) pt83.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9998849843/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4999858273/5000000000) := sin_encl2 _ (3241/2048) (iadd (9998849843/10000000000) (4999858273/5000000000) (imul_nn (2499813387/2500000000) (9999312841/10000000000) pt83.2 hd4.1 (by norm_num)) (imul_nx (-80741/2000000000) (80741/2000000000) pt83.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-3690321/500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-2504593/625000000) := imul_px (-3690321/500000000) (-2504593/625000000) hp4 hc4 (by norm_num)
  have hi4 : (2419798083/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (7786079/16000000) := imul_nn (2419798083/5000000000) (7786079/16000000) hp4 hs4 (by norm_num)
  have hS4 : (8274210423/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3329747061/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (15119849189/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1520959867/1000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3635409/8388608) := rpow_mid 5 (by norm_num) rp57 rp58 h1 h2
  have hx5 : (961037/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (965107/524288) := imul_nn (961037/524288) (965107/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1881/1024) (2035/524288) (by norm_num) hx5
  have hc5 : (-2667326467/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-103696407/400000000) := cos_encl2 _ (1881/1024) (isub (-2667326467/10000000000) (-103696407/400000000) (imul_py (-2629878227/10000000000) (-525971683/2000000000) pt84.1 hd5.1 (by norm_num)) (imul_px (-468103/125000000) (468103/125000000) pt84.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9637711097/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9658199281/10000000000) := sin_encl2 _ (1881/1024) (iadd (9637711097/10000000000) (9658199281/10000000000) (imul_nn (192958377/200000000) (1205998941/1250000000) pt84.2 hd5.1 (by norm_num)) (imul_nx (-10207753/10000000000) (10207753/10000000000) pt84.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-1155951339/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-558221377/5000000000) := imul_px (-1155951339/10000000000) (-558221377/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (4150559517/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2092808759/5000000000) := imul_nn (4150559517/10000000000) (2092808759/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (15392469507/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (15532292551/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (9635204353/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (4848804047/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3306863/8388608) := rpow_mid 6 (by norm_num) rp59 rp60 h1 h2
  have hx6 : (2139639/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2148873/1048576) := imul_nn (2139639/1048576) (2148873/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1047/512) (4617/1048576) (by norm_num) hx6
  have hc6 : (-4604780459/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-226319393/500000000) := cos_encl2 _ (1047/512) (isub (-4604780459/10000000000) (-226319393/500000000) (imul_py (-4565606289/10000000000) (-456556203/1000000000) pt85.1 hd6.1 (by norm_num)) (imul_px (-3917417/1000000000) (3917417/1000000000) pt85.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (8876733887/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (8917025907/10000000000) := sin_encl2 _ (1047/512) (iadd (8876733887/10000000000) (8917025907/10000000000) (imul_nn (4448418387/5000000000) (444846151/500000000) pt85.2 hd6.1 (by norm_num)) (imul_nx (-20102887/10000000000) (20102887/10000000000) pt85.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-14181601/78125000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1771895211/10000000000) := imul_px (-14181601/78125000) (-1771895211/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (694975453/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (54924531/156250000) := imul_nn (694975453/2000000000) (54924531/156250000) hp6 hs6 (by norm_num)
  have hS6 : (13577224579/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (688019867/500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (22745285971/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (5727596543/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6104713/16777216) := rpow_mid 7 (by norm_num) rp61 rp62 h1 h2
  have hx7 : (1162091/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1166997/524288) := imul_nn (1162091/524288) (1166997/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4549/2048) (2453/524288) (by norm_num) hx7
  have hc7 : (-6092244141/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-3008853541/5000000000) := cos_encl2 _ (4549/2048) (isub (-6092244141/10000000000) (-3008853541/5000000000) (imul_py (-6055008749/10000000000) (-3027471237/5000000000) pt86.1 hd7.1 (by norm_num)) (imul_px (-581803/156250000) (581803/156250000) pt86.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (198250739/250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (7986776127/10000000000) := sin_encl2 _ (4549/2048) (iadd (198250739/250000000) (7986776127/10000000000) (imul_nn (7958359289/10000000000) (3979223199/5000000000) pt86.2 hd7.1 (by norm_num)) (imul_nx (-28329729/10000000000) (28329729/10000000000) pt86.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1108390153/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-543268889/2500000000) := imul_px (-1108390153/5000000000) (-543268889/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (357955139/1250000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1453071119/5000000000) := imul_nn (357955139/1250000000) (1453071119/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (11360444273/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1448415223/1250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (25608927083/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2581652841/1000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2847781/8388608) := rpow_mid 8 (by norm_num) rp63 rp64 h1 h2
  have hx8 : (2483671/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2493993/1048576) := imul_nn (2483671/1048576) (2493993/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4861/2048) (5161/1048576) (by norm_num) hx8
  have hc8 : (-7226810059/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1789583499/2500000000) := cos_encl2 _ (4861/2048) (isub (-7226810059/10000000000) (-1789583499/2500000000) (imul_py (-7192615589/10000000000) (-3596264233/5000000000) pt87.1 hd8.1 (by norm_num)) (imul_px (-3419447/1000000000) (3419447/1000000000) pt87.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (1382381649/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (3491397629/5000000000) := sin_encl2 _ (4861/2048) (iadd (1382381649/2000000000) (3491397629/5000000000) (imul_nn (277892387/400000000) (1736848457/2500000000) pt87.2 hd8.1 (by norm_num)) (imul_nx (-3540143/1000000000) (3540143/1000000000) pt87.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-245337157/1000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-602615951/2500000000) := imul_px (-245337157/1000000000) (-602615951/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (72733861/312500000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (47410659/200000000) := imul_nn (72733861/312500000) (47410659/200000000) hp8 hs8 (by norm_num)
  have hS8 : (8907072703/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (458842899/500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (5587282127/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (352338267/125000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5357489/16777216) := rpow_mid 9 (by norm_num) rp65 rp66 h1 h2
  have hx9 : (2624113/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2635151/1048576) := imul_nn (2624113/1048576) (2635151/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (321/128) (5519/1048576) (by norm_num) hx9
  have hc9 : (-4044557999/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8026666043/10000000000) := cos_encl2 _ (321/128) (isub (-4044557999/5000000000) (-8026666043/10000000000) (imul_py (-2014486707/2500000000) (-8057835213/10000000000) pt88.1 hd9.1 (by norm_num)) (imul_px (-3116917/1000000000) (3116917/1000000000) pt88.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (1175891289/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (5964361717/10000000000) := sin_encl2 _ (321/128) (iadd (1175891289/2000000000) (5964361717/10000000000) (imul_nn (5921868067/10000000000) (1184390019/2000000000) pt88.2 hd9.1 (by norm_num)) (imul_nx (-21205811/5000000000) (21205811/5000000000) pt88.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-322888419/1250000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1270628749/5000000000) := imul_px (-322888419/1250000000) (-1270628749/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (1861446919/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (476151739/2500000000) := imul_nn (1861446919/10000000000) (476151739/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (6323965351/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (3317800241/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (14898928777/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (7522917079/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5026691/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (317007/1048576) := rpow_mid 10 (by norm_num) rp67 rp68 h1 h2
  have hx10 : (171887/65536) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (172625/65536) := imul_nn (171887/65536) (172625/65536) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5383/2048) (369/65536) (by norm_num) hx10
  have hc10 : (-4369772843/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-4342061143/5000000000) := cos_encl2 _ (5383/2048) (isub (-4369772843/5000000000) (-4342061143/5000000000) (imul_py (-4355951517/5000000000) (-4355882469/5000000000) pt89.1 hd10.1 (by norm_num)) (imul_px (-6910663/2500000000) (6910663/2500000000) pt89.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (4860324577/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (4958507021/10000000000) := sin_encl2 _ (5383/2048) (iadd (4860324577/10000000000) (4958507021/10000000000) (imul_nn (613672111/1250000000) (490945471/1000000000) pt89.2 hd10.1 (by norm_num)) (imul_nx (-49052311/10000000000) (49052311/10000000000) pt89.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-528430397/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-650471439/2500000000) := imul_px (-528430397/2000000000) (-650471439/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (728110963/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (749531477/5000000000) := imul_nn (728110963/5000000000) (749531477/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (1840906683/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2016857363/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (781351987/250000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (3159073127/1000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4782067/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4827075/16777216) := rpow_mid 11 (by norm_num) rp69 rp70 h1 h2
  have hx11 : (2863703/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2875817/1048576) := imul_nn (2863703/1048576) (2875817/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5605/2048) (6057/1048576) (by norm_num) hx11
  have hc11 : (-9214653611/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-366760151/400000000) := cos_encl2 _ (5605/2048) (isub (-9214653611/10000000000) (-366760151/400000000) (imul_py (-919190537/1000000000) (-574484501/625000000) pt90.1 hd11.1 (by norm_num)) (imul_px (-22748241/10000000000) (22748241/10000000000) pt90.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (776993823/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1995613581/5000000000) := sin_encl2 _ (5605/2048) (iadd (776993823/2000000000) (1995613581/5000000000) (imul_nn (3938065287/10000000000) (393813099/1000000000) pt90.2 hd11.1 (by norm_num)) (imul_nx (-13274043/2500000000) (13274043/2500000000) pt90.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-1325602057/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-653368091/2500000000) := imul_px (-1325602057/5000000000) (-653368091/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (553672987/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1148340277/10000000000) := imul_nn (553672987/5000000000) (1148340277/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (257652313/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (710121181/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (16180712727/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (32739071547/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4569153/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4613725/16777216) := rpow_mid 12 (by norm_num) rp71 rp72 h1 h2
  have hx12 : (741989/262144) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (745115/262144) := imul_nn (741989/262144) (745115/262144) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5809/2048) (1563/262144) (by norm_num) hx12
  have hc12 : (-9555882373/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9519884663/10000000000) := cos_encl2 _ (5809/2048) (isub (-9555882373/10000000000) (-9519884663/10000000000) (imul_py (-9537968287/10000000000) (-9537798749/10000000000) pt91.1 hd12.1 (by norm_num)) (imul_px (-8957043/5000000000) (8957043/5000000000) pt91.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (2947601097/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (765348083/2500000000) := sin_encl2 _ (5809/2048) (iadd (2947601097/10000000000) (765348083/2500000000) (imul_nn (3004470011/10000000000) (1502261709/5000000000) pt91.2 hd12.1 (by norm_num)) (imul_nx (-28434457/5000000000) (28434457/5000000000) pt91.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2627862299/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2592671487/10000000000) := imul_px (-2627862299/10000000000) (-2592671487/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (802757763/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (841881177/10000000000) := imul_nn (802757763/10000000000) (841881177/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-1597253047/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-9379433/80000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (33164183217/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (8395238181/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4381673/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (553225/2097152) := rpow_mid 13 (by norm_num) rp73 rp74 h1 h2
  have hx13 : (3063559/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3076345/1048576) := imul_nn (3063559/1048576) (3076345/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (1499/512) (6393/1048576) (by norm_num) hx13
  have hc13 : (-1957026569/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4879536173/5000000000) := cos_encl2 _ (1499/512) (isub (-1957026569/2000000000) (-4879536173/5000000000) (imul_py (-76345261/78125000) (-9772011783/10000000000) pt92.1 hd13.1 (by norm_num)) (imul_px (-12939437/10000000000) (12939437/10000000000) pt92.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (1031349801/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (1090949023/5000000000) := sin_encl2 _ (1499/512) (iadd (1031349801/5000000000) (1090949023/5000000000) (imul_nn (2122279101/10000000000) (2122318547/10000000000) pt92.2 hd13.1 (by norm_num)) (imul_nx (-59579499/10000000000) (59579499/10000000000) pt92.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-322662599/1250000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1274379009/5000000000) := imul_px (-322662599/1250000000) (-1274379009/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (269355629/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (287790429/5000000000) := imul_nn (269355629/5000000000) (287790429/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-4178553839/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-3721187143/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1348115779/400000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (17078266791/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2107479/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4258639/16777216) := rpow_mid 14 (by norm_num) rp75 rp76 h1 h2
  have hx14 : (3152011/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3165045/1048576) := imul_nn (3152011/1048576) (3165045/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (6169/2048) (6517/1048576) (by norm_num) hx14
  have hc14 : (-2481108133/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-4954101481/5000000000) := cos_encl2 _ (6169/2048) (isub (-2481108133/2500000000) (-4954101481/5000000000) (imul_py (-9916413509/10000000000) (-1983244397/2000000000) pt93.1 hd14.1 (by norm_num)) (imul_px (-8019023/10000000000) (8019023/10000000000) pt93.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (1228592869/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (675940353/5000000000) := sin_encl2 _ (6169/2048) (iadd (1228592869/10000000000) (675940353/5000000000) (imul_nn (1290224327/10000000000) (40320289/312500000) pt93.2 hd14.1 (by norm_num)) (imul_nx (-30815729/5000000000) (30815729/5000000000) pt93.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-1259582503/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-1244624237/5000000000) := imul_px (-1259582503/5000000000) (-1244624237/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (154330353/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (171577093/5000000000) := imul_nn (154330353/5000000000) (171577093/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-1339543769/2000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-6210435617/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (34011555181/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (4312460971/1250000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4065457/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (513587/2097152) := rpow_mid 15 (by norm_num) rp77 rp78 h1 h2
  have hx15 : (3234131/1048576) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (3247789/1048576) := imul_nn (3234131/1048576) (3247789/1048576) hT hL15 (by norm_num)
  have hd15 := dtrig _ (3165/1024) (6829/1048576) (by norm_num) hx15
  have hc15 : (-9990418817/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-4991798307/5000000000) := cos_encl2 _ (3165/1024) (isub (-9990418817/10000000000) (-4991798307/5000000000) (imul_py (-624194601/625000000) (-1997380363/2000000000) pt94.1 hd15.1 (by norm_num)) (imul_px (-3305201/10000000000) (3305201/10000000000) pt94.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (442452043/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (572547797/10000000000) := sin_encl2 _ (3165/1024) (iadd (442452043/10000000000) (572547797/10000000000) (imul_nn (253747269/5000000000) (253752651/5000000000) pt94.2 hd15.1 (by norm_num)) (imul_nx (-13008499/2000000000) (13008499/2000000000) pt94.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-9786509/40000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-604806583/2500000000) := imul_px (-9786509/40000000) (-604806583/2500000000) hp15 hc15 (by norm_num)
  have hi15 : (13401879/1250000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (17526931/1250000000) := imul_nn (13401879/1250000000) (17526931/1250000000) hp15 hs15 (by norm_num)
  have hS15 : (-1828869219/2000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-8629661949/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (34118770213/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (2164993951/625000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (982603/4194304) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (124163/524288) := rpow_mid 16 (by norm_num) rp79 rp80 h1 h2
  have hx16 : (3311353/1048576) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3325191/1048576) := imul_nn (3311353/1048576) (3325191/1048576) hT hL16 (by norm_num)
  have hd16 := dtrig _ (6481/2048) (6919/1048576) (by norm_num) hx16
  have hc16 : (-9998879491/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-4997816171/5000000000) := cos_encl2 _ (6481/2048) (isub (-9998879491/10000000000) (-4997816171/5000000000) (imul_py (-4998682369/5000000000) (-1999429419/2000000000) pt95.1 hd16.1 (by norm_num)) (imul_nx (-1514753/10000000000) (1514753/10000000000) pt95.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-288602/9765625) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-163588773/10000000000) := sin_encl2 _ (6481/2048) (iadd (-288602/9765625) (-163588773/10000000000) (imul_py (-22956111/1000000000) (-229556111/10000000000) pt95.2 hd16.1 (by norm_num)) (imul_nx (-32983669/5000000000) (32983669/5000000000) pt95.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-1183977961/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-73177653/312500000) := imul_px (-1183977961/5000000000) (-73177653/312500000) hp16 hc16 (by norm_num)
  have hi16 : (-69987677/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-19162037/5000000000) := imul_px (-69987677/10000000000) (-19162037/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (-11512302017/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-2194269369/2000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (4256097817/1250000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (17300789571/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have e1 := imul_nx (4084791/7812500) (69141267/125000000) hM hS16 (by norm_num)
  have e2 := imul_nn (38783691357/10000000000) (2473472259/625000000) hT hI16 (by norm_num)
  have e3 := icmul (-1183977961/312500000) (-73177653/19531250) (((16:ℕ)):ℝ) (by positivity) hr16 (by norm_num)
  have hPR : (1224985817/2000000000) ≤ PRe 16 σ t ∧ PRe 16 σ t ≤ (238746849/312500000) := iadd (1224985817/2000000000) (238746849/312500000) (iadd (44012223837/10000000000) (1409589297/312500000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-1645899429/1250000000) (-2499409953/2000000000) hT hS16 (by norm_num)
  have f2 := imul_py (-16624977479/10000000000) (-16226372927/10000000000) hM hI16 (by norm_num)
  have f3 := icmul (-69987677/625000000) (-19162037/312500000) (((16:ℕ)):ℝ) (by positivity) hi16 (by norm_num)
  have hPI : (3672362679/10000000000) ≤ PIm 16 σ t ∧ PIm 16 σ t ≤ (2623865273/5000000000) := isub (3672362679/10000000000) (2623865273/5000000000) (isub (611835499/2000000000) (2063963857/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1224985817/2000000000)^2 ≤ PRe 16 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3672362679/10000000000)^2 ≤ PIm 16 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 16 σ t (133/256) (67/128) (183/160) (124163/524288) (1224985817/2000000000) (3672362679/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp16.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx4 (σ t : ℝ) (h1 : (67/128) ≤ σ) (h2 : σ ≤ (135/256)) (h3 : (363/320) ≤ t) (h4 : t ≤ (729/640)) : ZC σ t := by
  refine ⟨14, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (363/320) ≤ t ∧ t ≤ (729/640) := ⟨h3, h4⟩
  have hM : (-61/128) ≤ σ - 1 ∧ σ - 1 ≤ (-121/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5820275/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2918029/4194304) := rpow_mid 2 (by norm_num) rp101 rp102 h1 h2
  have hx2 : (824483/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (828253/1048576) := imul_nn (824483/1048576) (828253/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (807/1024) (1885/1048576) (by norm_num) hx2
  have hc2 : (1407855971/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7064782471/10000000000) := cos_encl2 _ (807/1024) (isub (1407855971/2000000000) (7064782471/10000000000) (imul_nn (1410405093/2000000000) (7052036861/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-1274561/1000000000) (1274561/1000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (221167467/312500000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (44392031/62500000) := sin_encl2 _ (807/1024) (iadd (221167467/312500000) (44392031/62500000) (imul_nn (7090036223/10000000000) (7090047681/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-12677279/10000000000) (12677279/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4884069509/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (245752813/500000000) := imul_nn (4884069509/10000000000) (245752813/500000000) hp2 hc2 (by norm_num)
  have hi2 : (982097991/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4941453317/10000000000) := imul_nn (982097991/2000000000) (4941453317/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (14884069509/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (745752813/500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (982097991/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4941453317/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (2349919/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4720053/8388608) := rpow_mid 3 (by norm_num) rp103 rp104 h1 h2
  have hx3 : (1306775/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1312617/1048576) := imul_nn (1306775/1048576) (1312617/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1279/1024) (2921/1048576) (by norm_num) hx3
  have hc3 : (627210033/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3188916657/10000000000) := cos_encl2 _ (1279/1024) (isub (627210033/2000000000) (3188916657/10000000000) (imul_nn (126499091/400000000) (3162489547/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-2642711/1000000000) (2642711/1000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4738957923/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4747786021/5000000000) := sin_encl2 _ (1279/1024) (iadd (4738957923/5000000000) (4747786021/5000000000) (imul_nn (9486725539/10000000000) (9486762349/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-8809693/10000000000) (8809693/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (109813569/625000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1794321017/10000000000) := imul_nn (109813569/625000000) (1794321017/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (5310138351/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1335728267/2500000000) := imul_nn (5310138351/10000000000) (1335728267/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (16641086613/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16709377277/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (5110314153/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2056873277/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (4038287/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4060217/8388608) := rpow_mid 4 (by norm_num) rp105 rp106 h1 h2
  have hx4 : (824333/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (827891/524288) := imul_nn (824333/524288) (827891/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3227/2048) (1779/524288) (by norm_num) hx4
  have hc4 : (-41401901/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-2988173/2000000000) := cos_encl2 _ (3227/2048) (isub (-41401901/5000000000) (-2988173/2000000000) (imul_py (-1954899/400000000) (-190907/39062500) pt6.1 hd4.1 (by norm_num)) (imul_px (-33931327/10000000000) (33931327/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (2499914293/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (10000046407/10000000000) := sin_encl2 _ (3227/2048) (iadd (2499914293/2500000000) (10000046407/10000000000) (imul_nn (1999964601/2000000000) (4999940287/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_nx (-165833/10000000000) (165833/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-40078331/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-899069/1250000000) := imul_px (-40078331/10000000000) (-899069/1250000000) hp4 hc4 (by norm_num)
  have hi4 : (1203462051/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2420089151/5000000000) := imul_nn (1203462051/2500000000) (2420089151/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (8300504141/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (668087389/400000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1503447651/1000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (15124544687/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1794991/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7225251/16777216) := rpow_mid 5 (by norm_num) rp107 rp108 h1 h2
  have hx5 : (1914391/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1922537/1048576) := imul_nn (1914391/1048576) (1922537/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3747/2048) (4073/1048576) (by norm_num) hx5
  have hc5 : (-2596693977/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-504315071/2000000000) := cos_encl2 _ (3747/2048) (isub (-2596693977/10000000000) (-504315071/2000000000) (imul_py (-3998663/15625000) (-639781253/2500000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-37549657/10000000000) (37549657/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (150890327/156250000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1935386981/2000000000) := sin_encl2 _ (3747/2048) (iadd (150890327/156250000) (1935386981/2000000000) (imul_nn (2416730363/2500000000) (9666994381/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-2485131/2500000000) (2485131/2500000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-2184157/19531250) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1079131381/10000000000) := imul_px (-2184157/19531250) (-1079131381/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (1033198467/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2083727229/5000000000) := imul_nn (1033198467/2500000000) (2083727229/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (7741359949/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (488220417/312500000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (9583635189/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (3858399829/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3260893/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6567597/16777216) := rpow_mid 6 (by norm_num) rp109 rp110 h1 h2
  have hx6 : (2131037/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2140067/1048576) := imul_nn (2131037/1048576) (2140067/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4171/2048) (4515/1048576) (by norm_num) hx6
  have hc6 : (-4530069019/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-445308621/1000000000) := cos_encl2 _ (4171/2048) (isub (-4530069019/10000000000) (-445308621/1000000000) (imul_py (-2245799217/5000000000) (-898311359/2000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-7694117/2000000000) (7694117/2000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (1783018249/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (8953854277/10000000000) := sin_encl2 _ (4171/2048) (iadd (1783018249/2000000000) (8953854277/10000000000) (imul_nn (2233607837/2500000000) (4467257087/5000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-19340103/10000000000) (19340103/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-354667517/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1731042581/10000000000) := imul_px (-354667517/2000000000) (-1731042581/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (3465552167/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (701013881/2000000000) := imul_nn (3465552167/10000000000) (701013881/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (13709382313/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (13892010763/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (4526564509/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (455941371/200000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6012603/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6058485/16777216) := rpow_mid 7 (by norm_num) rp111 rp112 h1 h2
  have hx7 : (2314537/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2324183/1048576) := imul_nn (2314537/1048576) (2324183/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2265/1024) (4823/1048576) (by norm_num) hx7
  have hc7 : (-6017778233/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-5943990483/10000000000) := cos_encl2 _ (2265/1024) (isub (-6017778233/10000000000) (-5943990483/10000000000) (imul_py (-747614499/1250000000) (-1495213181/2500000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-36862241/10000000000) (36862241/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (7986683077/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4020893577/5000000000) := sin_encl2 _ (2265/1024) (iadd (7986683077/10000000000) (4020893577/5000000000) (imul_nn (8014192727/10000000000) (62611543/78125000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-550193/200000000) (550193/200000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-543275761/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-2130201757/10000000000) := imul_px (-543275761/2500000000) (-2130201757/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2862260021/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2904000691/10000000000) := imul_nn (2862260021/10000000000) (2904000691/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (11536279269/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (5880904503/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (12747541283/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (25701069241/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5603777/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2824743/8388608) := rpow_mid 8 (by norm_num) rp113 rp114 h1 h2
  have hx8 : (1236725/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1241867/524288) := imul_nn (1236725/524288) (1241867/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4841/2048) (2571/524288) (by norm_num) hx8
  have hc8 : (-1431767891/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1772482749/2500000000) := cos_encl2 _ (4841/2048) (isub (-1431767891/2000000000) (-1772482749/2500000000) (imul_py (-7124428057/10000000000) (-3562171197/5000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-17205699/5000000000) (17205699/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (279291229/400000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (3526119273/5000000000) := sin_encl2 _ (4841/2048) (iadd (279291229/400000000) (3526119273/5000000000) (imul_nn (877152181/1250000000) (7017301823/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-34936723/10000000000) (34936723/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-150664759/625000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-592028979/2500000000) := imul_px (-150664759/625000000) (-592028979/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (2332159527/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1187369911/5000000000) := imul_nn (2332159527/10000000000) (1187369911/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (14601029/16000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (939369309/1000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (27827242093/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (28075809063/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5266303/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5311703/16777216) := rpow_mid 9 (by norm_num) rp115 rp116 h1 h2
  have hx9 : (2613409/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2624351/1048576) := imul_nn (2613409/1048576) (2624351/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5115/2048) (5471/1048576) (by norm_num) hx9
  have hc9 : (-8028128713/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3982682377/5000000000) := cos_encl2 _ (5115/2048) (isub (-8028128713/10000000000) (-3982682377/5000000000) (imul_py (-3998400579/5000000000) (-7996692309/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-6265511/2000000000) (6265511/2000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (5962457301/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (1209197297/2000000000) := sin_encl2 _ (5115/2048) (iadd (5962457301/10000000000) (1209197297/2000000000) (imul_nn (6004181029/10000000000) (6004262757/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-2607733/625000000) (2607733/625000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-79428843/312500000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2500297087/10000000000) := imul_px (-79428843/312500000) (-2500297087/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (187159221/1000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (478543111/2500000000) := imul_nn (187159221/1000000000) (478543111/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (6583920149/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (6893396003/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (29698834303/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (29989981507/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4981681/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (628337/2097152) := rpow_mid 10 (by norm_num) rp117 rp118 h1 h2
  have hx10 : (2738447/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2750193/1048576) := imul_nn (2738447/1048576) (2750193/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (335/128) (5873/1048576) (by norm_num) hx10
  have hc10 : (-2171065771/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-4314019903/5000000000) := cos_encl2 _ (335/128) (isub (-2171065771/2500000000) (-4314019903/5000000000) (imul_py (-8656219333/10000000000) (-8656083557/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-28043751/10000000000) (28043751/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (2479210201/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1011092937/2000000000) := sin_encl2 _ (335/128) (iadd (2479210201/5000000000) (1011092937/2000000000) (imul_nn (200276131/400000000) (1251745453/2500000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-48482873/10000000000) (48482873/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-260193053/1000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2561935303/10000000000) := imul_px (-260193053/1000000000) (-2561935303/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (736155173/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (189336271/1250000000) := imul_nn (736155173/5000000000) (189336271/1250000000) hp10 hs10 (by norm_num)
  have hS10 : (3981989619/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (43314607/100000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (31171144649/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1260186867/400000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1184371/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (597759/2097152) := rpow_mid 11 (by norm_num) rp119 rp120 h1 h2
  have hx11 : (2851937/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2864031/1048576) := imul_nn (2851937/1048576) (2864031/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (2791/1024) (6047/1048576) (by norm_num) hx11
  have hc11 : (-9170404141/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4561821469/5000000000) := cos_encl2 _ (2791/1024) (isub (-9170404141/10000000000) (-4561821469/5000000000) (imul_py (-9147099591/10000000000) (-285842109/312500000) pt27.1 hd11.1 (by norm_num)) (imul_px (-466091/200000000) (466091/200000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (1994146281/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (818772001/2000000000) := sin_encl2 _ (2791/1024) (iadd (1994146281/5000000000) (818772001/2000000000) (imul_nn (1010260671/2500000000) (4041109883/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-26375061/5000000000) (26375061/5000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2613874249/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2576298263/10000000000) := imul_px (-2613874249/10000000000) (-2576298263/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1126198303/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1166888077/10000000000) := imul_nn (1126198303/10000000000) (1166888077/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (136811537/1000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1755162437/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (4037167869/1250000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4083944969/1250000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4525017/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2284579/8388608) := rpow_mid 12 (by norm_num) rp121 rp122 h1 h2
  have hx12 : (1477871/524288) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1484049/524288) := imul_nn (1477871/524288) (1484049/524288) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5785/2048) (3089/524288) (by norm_num) hx12
  have hc12 : (-4760232143/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-948358063/1000000000) := cos_encl2 _ (5785/2048) (isub (-4760232143/5000000000) (-948358063/1000000000) (imul_py (-9502104921/10000000000) (-1900387999/2000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-3671873/2000000000) (3671873/2000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (612009807/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (25376577/80000000) := sin_encl2 _ (5785/2048) (iadd (612009807/2000000000) (25376577/80000000) (imul_nn (3116033537/10000000000) (3116087623/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-27992251/5000000000) (27992251/5000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-1296416091/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2557835791/10000000000) := imul_px (-1296416091/5000000000) (-2557835791/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (825332039/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (172778353/2000000000) := imul_nn (825332039/10000000000) (172778353/2000000000) hp12 hs12 (by norm_num)
  have hS12 : (-306179203/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-401336677/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (33122674991/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (33535451517/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (2168995/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2190839/8388608) := rpow_mid 13 (by norm_num) rp123 rp124 h1 h2
  have hx13 : (381343/131072) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (382945/131072) := imul_nn (381343/131072) (382945/131072) hT hL13 (by norm_num)
  have hd13 := dtrig _ (5971/2048) (801/131072) (by norm_num) hx13
  have hc13 : (-4879628287/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9731678977/10000000000) := cos_encl2 _ (5971/2048) (isub (-4879628287/5000000000) (-9731678977/10000000000) (imul_py (-4872779383/5000000000) (-1949075357/2000000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-856113/625000000) (856113/625000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (272731069/1250000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (1150501727/5000000000) := sin_encl2 _ (5971/2048) (iadd (272731069/1250000000) (1150501727/5000000000) (imul_nn (89656203/400000000) (2241446931/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-59556523/10000000000) (59556523/10000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-1274404521/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1258132639/5000000000) := imul_px (-1274404521/5000000000) (-1258132639/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (564148259/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (600949301/10000000000) := imul_nn (564148259/10000000000) (600949301/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1886762927/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-414867329/1250000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (134747293/40000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (17068200409/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2085865/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4214963/16777216) := rpow_mid 14 (by norm_num) rp125 rp126 h1 h2
  have hx14 : (3139101/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3152355/1048576) := imul_nn (3139101/1048576) (3152355/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (3) (6627/1048576) (by norm_num) hx14
  have hc14 : (-1238605469/1250000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9890808467/10000000000) := cos_encl2 _ (3) (isub (-1238605469/1250000000) (-9890808467/10000000000) (imul_py (-9899924967/10000000000) (-2474931813/2500000000) pt36.1 hd14.1 (by norm_num)) (imul_px (-1783757/2000000000) (1783757/2000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (1348604373/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (368441901/2500000000) := sin_encl2 _ (3) (iadd (1348604373/10000000000) (368441901/2500000000) (imul_nn (176396487/1250000000) (1411200081/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-62567523/10000000000) (62567523/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-497882483/2000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-2459393883/10000000000) := imul_px (-497882483/2000000000) (-2459393883/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (13413461/400000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (185128329/5000000000) := imul_nn (13413461/400000000) (185128329/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-6262938269/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-1155666503/2000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (1360886391/400000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (8626664369/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_nx (2731164977/10000000000) (2984681519/10000000000) hM hS14 (by norm_num)
  have e2 := imul_nn (19296943747/5000000000) (9826309883/2500000000) hT hI14 (by norm_num)
  have e3 := icmul (-3485177381/1000000000) (-17215757181/5000000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (6473278661/10000000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (7858406689/10000000000) := iadd (6473278661/10000000000) (7858406689/10000000000) (iadd (41325052471/10000000000) (42289921051/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-7133878123/10000000000) (-3277397973/5000000000) hT hS14 (by norm_num)
  have f2 := imul_py (-8222289477/5000000000) (-2010098307/1250000000) hM hI14 (by norm_num)
  have f3 := icmul (93894227/200000000) (1295898303/2500000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (3763315121/10000000000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (2597535829/5000000000) := isub (3763315121/10000000000) (2597535829/5000000000) (isub (8946908333/10000000000) (309055719/312500000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6473278661/10000000000)^2 ≤ PRe 14 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3763315121/10000000000)^2 ≤ PIm 14 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 14 σ t (67/128) (135/256) (729/640) (4214963/16777216) (6473278661/10000000000) (3763315121/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx5 (σ t : ℝ) (h1 : (135/256) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (363/320) ≤ t) (h4 : t ≤ (729/640)) : ZC σ t := by
  refine ⟨13, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (363/320) ≤ t ∧ t ≤ (729/640) := ⟨h3, h4⟩
  have hM : (-121/256) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11640555/16777216) := rpow_mid 2 (by norm_num) rp127 rp128 h1 h2
  have hx2 : (824483/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (828253/1048576) := imul_nn (824483/1048576) (828253/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (807/1024) (1885/1048576) (by norm_num) hx2
  have hc2 : (1407855971/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7064782471/10000000000) := cos_encl2 _ (807/1024) (isub (1407855971/2000000000) (7064782471/10000000000) (imul_nn (1410405093/2000000000) (7052036861/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-1274561/1000000000) (1274561/1000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (221167467/312500000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (44392031/62500000) := sin_encl2 _ (807/1024) (iadd (221167467/312500000) (44392031/62500000) (imul_nn (7090036223/10000000000) (7090047681/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-12677279/10000000000) (12677279/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (76107241/156250000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4901766117/10000000000) := imul_nn (76107241/156250000) (4901766117/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (306075777/625000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2464045899/5000000000) := imul_nn (306075777/625000000) (2464045899/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (232357241/156250000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14901766117/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (306075777/625000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2464045899/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9399681/16777216) := rpow_mid 3 (by norm_num) rp129 rp130 h1 h2
  have hx3 : (1306775/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1312617/1048576) := imul_nn (1306775/1048576) (1312617/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1279/1024) (2921/1048576) (by norm_num) hx3
  have hc3 : (627210033/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3188916657/10000000000) := cos_encl2 _ (1279/1024) (isub (627210033/2000000000) (3188916657/10000000000) (imul_nn (126499091/400000000) (3162489547/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-2642711/1000000000) (2642711/1000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4738957923/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4747786021/5000000000) := sin_encl2 _ (1279/1024) (iadd (4738957923/5000000000) (4747786021/5000000000) (imul_nn (9486725539/10000000000) (9486762349/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-8809693/10000000000) (8809693/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1749493073/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (893318633/5000000000) := imul_nn (1749493073/10000000000) (893318633/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (5287398877/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5320033319/10000000000) := imul_nn (5287398877/10000000000) (5320033319/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (16620356497/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16688403383/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (10184611309/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10248125117/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8076579/16777216) := rpow_mid 4 (by norm_num) rp131 rp132 h1 h2
  have hx4 : (824333/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (827891/524288) := imul_nn (824333/524288) (827891/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3227/2048) (1779/524288) (by norm_num) hx4
  have hc4 : (-41401901/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-2988173/2000000000) := cos_encl2 _ (3227/2048) (isub (-41401901/5000000000) (-2988173/2000000000) (imul_py (-1954899/400000000) (-190907/39062500) pt6.1 hd4.1 (by norm_num)) (imul_px (-33931327/10000000000) (33931327/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (2499914293/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (10000046407/10000000000) := sin_encl2 _ (3227/2048) (iadd (2499914293/2500000000) (10000046407/10000000000) (imul_nn (1999964601/2000000000) (4999940287/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_nx (-165833/10000000000) (165833/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-7972377/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-1788427/2500000000) := imul_px (-7972377/2000000000) (-1788427/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (2393925371/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1203509641/2500000000) := imul_nn (2393925371/5000000000) (1203509641/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (4145123653/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (667249987/400000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14972462051/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (15062163681/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7179969/16777216) := rpow_mid 5 (by norm_num) rp133 rp134 h1 h2
  have hx5 : (1914391/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1922537/1048576) := imul_nn (1914391/1048576) (1922537/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3747/2048) (4073/1048576) (by norm_num) hx5
  have hc5 : (-2596693977/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-504315071/2000000000) := cos_encl2 _ (3747/2048) (isub (-2596693977/10000000000) (-504315071/2000000000) (imul_py (-3998663/15625000) (-639781253/2500000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-37549657/10000000000) (37549657/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (150890327/156250000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1935386981/2000000000) := sin_encl2 _ (3747/2048) (iadd (150890327/156250000) (1935386981/2000000000) (imul_nn (2416730363/2500000000) (9666994381/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-2485131/2500000000) (2485131/2500000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-1111279861/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1072368289/10000000000) := imul_px (-1111279861/10000000000) (-1072368289/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (2053446489/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4141336241/10000000000) := imul_nn (2053446489/5000000000) (4141336241/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (15469214751/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (7804440693/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (19079355029/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9601749961/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6521791/16777216) := rpow_mid 6 (by norm_num) rp135 rp136 h1 h2
  have hx6 : (2131037/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2140067/1048576) := imul_nn (2131037/1048576) (2140067/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4171/2048) (4515/1048576) (by norm_num) hx6
  have hc6 : (-4530069019/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-445308621/1000000000) := cos_encl2 _ (4171/2048) (isub (-4530069019/10000000000) (-445308621/1000000000) (imul_py (-2245799217/5000000000) (-898311359/2000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-7694117/2000000000) (7694117/2000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (1783018249/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (8953854277/10000000000) := sin_encl2 _ (4171/2048) (iadd (1783018249/2000000000) (8953854277/10000000000) (imul_nn (2233607837/2500000000) (4467257087/5000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-19340103/10000000000) (19340103/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1760969363/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-429742303/2500000000) := imul_px (-1760969363/10000000000) (-429742303/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (1720690623/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3480623141/10000000000) := imul_nn (1720690623/5000000000) (3480623141/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (3427061347/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (6944956087/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (900829451/400000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22684123063/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (93947/262144) := rpow_mid 7 (by norm_num) rp137 rp138 h1 h2
  have hx7 : (2314537/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2324183/1048576) := imul_nn (2314537/1048576) (2324183/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2265/1024) (4823/1048576) (by norm_num) hx7
  have hc7 : (-6017778233/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-5943990483/10000000000) := cos_encl2 _ (2265/1024) (isub (-6017778233/10000000000) (-5943990483/10000000000) (imul_py (-747614499/1250000000) (-1495213181/2500000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-36862241/10000000000) (36862241/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (7986683077/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4020893577/5000000000) := sin_encl2 _ (2265/1024) (iadd (7986683077/10000000000) (4020893577/5000000000) (imul_nn (8014192727/10000000000) (62611543/78125000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-550193/200000000) (550193/200000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-134790471/625000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-2114070959/10000000000) := imul_px (-134790471/625000000) (-2114070959/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (568117153/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1441005283/5000000000) := imul_nn (568117153/2000000000) (1441005283/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (2887899463/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2355168243/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (634033051/250000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (25566133629/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2801891/8388608) := rpow_mid 8 (by norm_num) rp139 rp140 h1 h2
  have hx8 : (1236725/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1241867/524288) := imul_nn (1236725/524288) (1241867/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4841/2048) (2571/524288) (by norm_num) hx8
  have hc8 : (-1431767891/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1772482749/2500000000) := cos_encl2 _ (4841/2048) (isub (-1431767891/2000000000) (-1772482749/2500000000) (imul_py (-7124428057/10000000000) (-3562171197/5000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-17205699/5000000000) (17205699/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (279291229/400000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (3526119273/5000000000) := sin_encl2 _ (4841/2048) (iadd (279291229/400000000) (3526119273/5000000000) (imul_nn (877152181/1250000000) (7017301823/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-34936723/10000000000) (34936723/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2391134243/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2348958093/10000000000) := imul_px (-2391134243/10000000000) (-2348958093/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (2313292587/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2355528321/10000000000) := imul_nn (2313292587/10000000000) (2355528321/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (9160463609/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (4713441561/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (27674614627/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (558433239/200000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (1316577/4194304) := rpow_mid 9 (by norm_num) rp141 rp142 h1 h2
  have hx9 : (2613409/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2624351/1048576) := imul_nn (2613409/1048576) (2624351/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5115/2048) (5471/1048576) (by norm_num) hx9
  have hc9 : (-8028128713/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3982682377/5000000000) := cos_encl2 _ (5115/2048) (isub (-8028128713/10000000000) (-3982682377/5000000000) (imul_py (-3998400579/5000000000) (-7996692309/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-6265511/2000000000) (6265511/2000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (5962457301/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (1209197297/2000000000) := sin_encl2 _ (5115/2048) (iadd (5962457301/10000000000) (1209197297/2000000000) (imul_nn (6004181029/10000000000) (6004262757/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-2607733/625000000) (2607733/625000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-630000211/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-247892899/1000000000) := imul_px (-630000211/2500000000) (-247892899/1000000000) hp9 hc9 (by norm_num)
  have hi9 : (371119433/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1897813499/10000000000) := imul_nn (371119433/2000000000) (1897813499/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (1328092553/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1736988533/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (1845638237/625000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (29819475449/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2490843/8388608) := rpow_mid 10 (by norm_num) rp143 rp144 h1 h2
  have hx10 : (2738447/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2750193/1048576) := imul_nn (2738447/1048576) (2750193/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (335/128) (5873/1048576) (by norm_num) hx10
  have hc10 : (-2171065771/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-4314019903/5000000000) := cos_encl2 _ (335/128) (isub (-2171065771/2500000000) (-4314019903/5000000000) (imul_py (-8656219333/10000000000) (-8656083557/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-28043751/10000000000) (28043751/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (2479210201/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1011092937/2000000000) := sin_encl2 _ (335/128) (iadd (2479210201/5000000000) (1011092937/2000000000) (imul_nn (200276131/400000000) (1251745453/2500000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-48482873/10000000000) (48482873/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-515726469/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-1269497603/5000000000) := imul_px (-515726469/2000000000) (-1269497603/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (22798859/156250000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (750563671/5000000000) := imul_nn (22798859/156250000) (750563671/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (203091521/500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2204479463/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (1936833673/625000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (31320602791/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4737489/16777216) := rpow_mid 11 (by norm_num) rp145 rp146 h1 h2
  have hx11 : (2851937/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2864031/1048576) := imul_nn (2851937/1048576) (2864031/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (2791/1024) (6047/1048576) (by norm_num) hx11
  have hc11 : (-9170404141/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4561821469/5000000000) := cos_encl2 _ (2791/1024) (isub (-9170404141/10000000000) (-4561821469/5000000000) (imul_py (-9147099591/10000000000) (-285842109/312500000) pt27.1 hd11.1 (by norm_num)) (imul_px (-466091/200000000) (466091/200000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (1994146281/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (818772001/2000000000) := sin_encl2 _ (2791/1024) (iadd (1994146281/5000000000) (818772001/2000000000) (imul_nn (1010260671/2500000000) (4041109883/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-26375061/5000000000) (26375061/5000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-64737631/250000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-638069799/2500000000) := imul_px (-64737631/250000000) (-638069799/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (1115698653/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (578004621/5000000000) := imul_nn (1115698653/10000000000) (578004621/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (73616259/500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (185667973/1000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (32105037421/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (32476612033/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2262511/8388608) := rpow_mid 12 (by norm_num) rp147 rp148 h1 h2
  have hx12 : (1477871/524288) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1484049/524288) := imul_nn (1477871/524288) (1484049/524288) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5785/2048) (3089/524288) (by norm_num) hx12
  have hc12 : (-4760232143/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-948358063/1000000000) := cos_encl2 _ (5785/2048) (isub (-4760232143/5000000000) (-948358063/1000000000) (imul_py (-9502104921/10000000000) (-1900387999/2000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-3671873/2000000000) (3671873/2000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (612009807/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (25376577/80000000) := sin_encl2 _ (5785/2048) (iadd (612009807/2000000000) (25376577/80000000) (imul_nn (3116033537/10000000000) (3116087623/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-27992251/5000000000) (27992251/5000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-513557319/2000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2533127473/10000000000) := imul_px (-513557319/2000000000) (-2533127473/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (817359453/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (855546961/10000000000) := imul_nn (817359453/10000000000) (855546961/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-219092283/2000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-676447743/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (16461198437/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (16666079497/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4337995/16777216) := rpow_mid 13 (by norm_num) rp149 rp150 h1 h2
  have hx13 : (381343/131072) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (382945/131072) := imul_nn (381343/131072) (382945/131072) hT hL13 (by norm_num)
  have hd13 := dtrig _ (5971/2048) (801/131072) (by norm_num) hx13
  have hc13 : (-4879628287/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9731678977/10000000000) := cos_encl2 _ (5971/2048) (isub (-4879628287/5000000000) (-9731678977/10000000000) (imul_py (-4872779383/5000000000) (-1949075357/2000000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-856113/625000000) (856113/625000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (272731069/1250000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (1150501727/5000000000) := sin_encl2 _ (5971/2048) (iadd (272731069/1250000000) (1150501727/5000000000) (imul_nn (89656203/400000000) (2241446931/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-59556523/10000000000) (59556523/10000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2523398771/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1245590147/5000000000) := imul_px (-2523398771/10000000000) (-1245590147/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (55852419/1000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (148739539/2500000000) := imul_nn (55852419/1000000000) (148739539/2500000000) hp13 hs13 (by norm_num)
  have hS13 : (-1809430093/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-3167628037/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (4185115133/1250000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (678542343/200000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_nx (742412821/5000000000) (342095377/2000000000) hM hS13 (by norm_num)
  have e2 := imul_nn (37979919831/10000000000) (38645106879/10000000000) hT hI13 (by norm_num)
  have e3 := icmul (-32804184023/10000000000) (-16192671911/5000000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (133211229/200000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (3985119971/5000000000) := iadd (133211229/200000000) (3985119971/5000000000) (iadd (39464745473/10000000000) (10088895941/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-4122107931/10000000000) (-1796639027/5000000000) hT hS13 (by norm_num)
  have f2 := imul_py (-8017931983/5000000000) (-3923545437/2500000000) hM hI13 (by norm_num)
  have f3 := icmul (726081447/1000000000) (1933614007/2500000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (3837617789/10000000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (2590885721/5000000000) := isub (3837617789/10000000000) (2590885721/5000000000) (isub (11572073817/10000000000) (1555323239/1250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (133211229/200000000)^2 ≤ PRe 13 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3837617789/10000000000)^2 ≤ PIm 13 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 13 σ t (135/256) (17/32) (729/640) (4337995/16777216) (133211229/200000000) (3837617789/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx6 (σ t : ℝ) (h1 : (67/128) ≤ σ) (h2 : σ ≤ (135/256)) (h3 : (729/640) ≤ t) (h4 : t ≤ (183/160)) : ZC σ t := by
  refine ⟨15, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (729/640) ≤ t ∧ t ≤ (183/160) := ⟨h3, h4⟩
  have hM : (-61/128) ≤ σ - 1 ∧ σ - 1 ≤ (-121/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5820275/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2918029/4194304) := rpow_mid 2 (by norm_num) rp101 rp102 h1 h2
  have hx2 : (413791/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (415649/524288) := imul_nn (413791/524288) (415649/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (405/512) (929/524288) (by norm_num) hx2
  have hc2 : (3509312181/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1760958651/2500000000) := cos_encl2 _ (405/512) (isub (3509312181/5000000000) (1760958651/2500000000) (imul_nn (7031223963/10000000000) (7031235003/10000000000) pt81.1 hd2.1 (by norm_num)) (imul_px (-12599601/10000000000) (12599601/10000000000) pt81.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (709820749/1000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1780784081/2500000000) := sin_encl2 _ (405/512) (iadd (709820749/1000000000) (1780784081/2500000000) (imul_nn (284426653/400000000) (7110677489/10000000000) pt81.2 hd2.1 (by norm_num)) (imul_px (-2491767/2000000000) (2491767/2000000000) pt81.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4869738091/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4900482571/10000000000) := imul_nn (4869738091/10000000000) (4900482571/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (123123883/250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (991130751/2000000000) := imul_nn (123123883/250000000) (991130751/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (14869738091/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14900482571/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (123123883/250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (991130751/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (2349919/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4720053/8388608) := rpow_mid 3 (by norm_num) rp103 rp104 h1 h2
  have hx3 : (164007/131072) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (164697/131072) := imul_nn (164007/131072) (164697/131072) hT hL3 (by norm_num)
  have hd3 := dtrig _ (321/256) (345/131072) (by norm_num) hx3
  have hc3 : (3091108309/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (628228159/2000000000) := cos_encl2 _ (321/256) (isub (3091108309/10000000000) (628228159/2000000000) (imul_nn (1558059577/5000000000) (62322599/200000000) pt82.1 hd3.1 (by norm_num)) (imul_px (-5002169/2000000000) (5002169/2000000000) pt82.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9493856029/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1902058627/2000000000) := sin_encl2 _ (321/256) (iadd (9493856029/10000000000) (1902058627/2000000000) (imul_nn (9502058123/10000000000) (9502091041/10000000000) pt82.2 hd3.1 (by norm_num)) (imul_px (-4101047/5000000000) (4101047/5000000000) pt82.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (216479723/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (883719387/5000000000) := imul_nn (216479723/1250000000) (883719387/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (5319069067/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5351196247/10000000000) := imul_nn (5319069067/10000000000) (5351196247/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (132812607/80000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (3333584269/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (10244024387/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (5153425001/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (4038287/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4060217/8388608) := rpow_mid 4 (by norm_num) rp105 rp106 h1 h2
  have hx4 : (1655781/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1663003/1048576) := imul_nn (1655781/1048576) (1663003/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3241/2048) (3611/1048576) (by norm_num) hx4
  have hc4 : (-75832087/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-82793849/10000000000) := cos_encl2 _ (3241/2048) (isub (-75832087/5000000000) (-82793849/10000000000) (imul_py (-1465367/125000000) (-117228663/10000000000) pt83.1 hd4.1 (by norm_num)) (imul_px (-17217407/5000000000) (17217407/5000000000) pt83.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9998849843/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4999858273/5000000000) := sin_encl2 _ (3241/2048) (iadd (9998849843/10000000000) (4999858273/5000000000) (imul_nn (2499813387/2500000000) (9999312841/10000000000) pt83.2 hd4.1 (by norm_num)) (imul_nx (-80741/2000000000) (80741/2000000000) pt83.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-4587989/625000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-9964267/2500000000) := imul_px (-4587989/625000000) (-9964267/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (962691911/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1210004661/2500000000) := imul_nn (962691911/2000000000) (1210004661/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (16528168051/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (16628064277/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (7528741971/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7573434323/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1794991/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7225251/16777216) := rpow_mid 5 (by norm_num) rp107 rp108 h1 h2
  have hx5 : (961037/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (965107/524288) := imul_nn (961037/524288) (965107/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1881/1024) (2035/524288) (by norm_num) hx5
  have hc5 : (-2667326467/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-103696407/400000000) := cos_encl2 _ (1881/1024) (isub (-2667326467/10000000000) (-103696407/400000000) (imul_py (-2629878227/10000000000) (-525971683/2000000000) pt84.1 hd5.1 (by norm_num)) (imul_px (-468103/125000000) (468103/125000000) pt84.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9637711097/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9658199281/10000000000) := sin_encl2 _ (1881/1024) (iadd (9637711097/10000000000) (9658199281/10000000000) (imul_nn (192958377/200000000) (1205998941/1250000000) pt84.2 hd5.1 (by norm_num)) (imul_nx (-10207753/10000000000) (10207753/10000000000) pt84.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-1148706867/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-554722897/5000000000) := imul_px (-1148706867/10000000000) (-554722897/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (2062273583/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2079692901/5000000000) := imul_nn (2062273583/5000000000) (2079692901/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (240304081/156250000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (15518618483/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (4795507777/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1206640903/625000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3260893/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6567597/16777216) := rpow_mid 6 (by norm_num) rp109 rp110 h1 h2
  have hx6 : (2139639/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2148873/1048576) := imul_nn (2139639/1048576) (2148873/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1047/512) (4617/1048576) (by norm_num) hx6
  have hc6 : (-4604780459/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-226319393/500000000) := cos_encl2 _ (1047/512) (isub (-4604780459/10000000000) (-226319393/500000000) (imul_py (-4565606289/10000000000) (-456556203/1000000000) pt85.1 hd6.1 (by norm_num)) (imul_px (-3917417/1000000000) (3917417/1000000000) pt85.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (8876733887/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (8917025907/10000000000) := sin_encl2 _ (1047/512) (iadd (8876733887/10000000000) (8917025907/10000000000) (imul_nn (4448418387/5000000000) (444846151/500000000) pt85.2 hd6.1 (by norm_num)) (imul_nx (-20102887/10000000000) (20102887/10000000000) pt85.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-225323009/1250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1759537039/10000000000) := imul_px (-225323009/1250000000) (-1759537039/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (3450641559/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3490652597/10000000000) := imul_nn (3450641559/10000000000) (3490652597/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1697109639/1250000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3439770361/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (22632672667/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (4559381409/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6012603/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6058485/16777216) := rpow_mid 7 (by norm_num) rp111 rp112 h1 h2
  have hx7 : (1162091/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1166997/524288) := imul_nn (1162091/524288) (1166997/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4549/2048) (2453/524288) (by norm_num) hx7
  have hc7 : (-6092244141/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-3008853541/5000000000) := cos_encl2 _ (4549/2048) (isub (-6092244141/10000000000) (-3008853541/5000000000) (imul_py (-6055008749/10000000000) (-3027471237/5000000000) pt86.1 hd7.1 (by norm_num)) (imul_px (-581803/156250000) (581803/156250000) pt86.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (198250739/250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (7986776127/10000000000) := sin_encl2 _ (4549/2048) (iadd (198250739/250000000) (7986776127/10000000000) (imul_nn (7958359289/10000000000) (3979223199/5000000000) pt86.2 hd7.1 (by norm_num)) (imul_nx (-28329729/10000000000) (28329729/10000000000) pt86.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-439998743/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-2156620243/10000000000) := imul_px (-439998743/2000000000) (-2156620243/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1420978293/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2884135447/10000000000) := imul_nn (1420978293/5000000000) (2884135447/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (11376883397/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (11602461201/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (25474629253/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (6420260623/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5603777/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2824743/8388608) := rpow_mid 8 (by norm_num) rp113 rp114 h1 h2
  have hx8 : (2483671/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2493993/1048576) := imul_nn (2483671/1048576) (2493993/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4861/2048) (5161/1048576) (by norm_num) hx8
  have hc8 : (-7226810059/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1789583499/2500000000) := cos_encl2 _ (4861/2048) (isub (-7226810059/10000000000) (-1789583499/2500000000) (imul_py (-7192615589/10000000000) (-3596264233/5000000000) pt87.1 hd8.1 (by norm_num)) (imul_px (-3419447/1000000000) (3419447/1000000000) pt87.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (1382381649/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (3491397629/5000000000) := sin_encl2 _ (4861/2048) (iadd (1382381649/2000000000) (3491397629/5000000000) (imul_nn (277892387/400000000) (1736848457/2500000000) pt87.2 hd8.1 (by norm_num)) (imul_nx (-3540143/1000000000) (3540143/1000000000) pt87.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2433524267/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-29887041/125000000) := imul_px (-2433524267/10000000000) (-29887041/125000000) hp8 hc8 (by norm_num)
  have hi8 : (461730867/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (470271159/2000000000) := imul_nn (461730867/2000000000) (470271159/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (894335913/1000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (9211497921/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (6945820897/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (28032398287/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5266303/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5311703/16777216) := rpow_mid 9 (by norm_num) rp115 rp116 h1 h2
  have hx9 : (2624113/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2635151/1048576) := imul_nn (2624113/1048576) (2635151/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (321/128) (5519/1048576) (by norm_num) hx9
  have hc9 : (-4044557999/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8026666043/10000000000) := cos_encl2 _ (321/128) (isub (-4044557999/5000000000) (-8026666043/10000000000) (imul_py (-2014486707/2500000000) (-8057835213/10000000000) pt88.1 hd9.1 (by norm_num)) (imul_px (-3116917/1000000000) (3116917/1000000000) pt88.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (1175891289/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (5964361717/10000000000) := sin_encl2 _ (321/128) (iadd (1175891289/2000000000) (5964361717/10000000000) (imul_nn (5921868067/10000000000) (1184390019/2000000000) pt88.2 hd9.1 (by norm_num)) (imul_nx (-21205811/5000000000) (21205811/5000000000) pt88.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2561031683/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-629884831/2500000000) := imul_px (-2561031683/10000000000) (-629884831/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (1845538563/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (944164933/5000000000) := imul_nn (1845538563/10000000000) (944164933/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (6382327447/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (6691958597/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (29628822151/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (29920728153/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4981681/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (628337/2097152) := rpow_mid 10 (by norm_num) rp117 rp118 h1 h2
  have hx10 : (171887/65536) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (172625/65536) := imul_nn (171887/65536) (172625/65536) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5383/2048) (369/65536) (by norm_num) hx10
  have hc10 : (-4369772843/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-4342061143/5000000000) := cos_encl2 _ (5383/2048) (isub (-4369772843/5000000000) (-4342061143/5000000000) (imul_py (-4355951517/5000000000) (-4355882469/5000000000) pt89.1 hd10.1 (by norm_num)) (imul_px (-6910663/2500000000) (6910663/2500000000) pt89.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (4860324577/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (4958507021/10000000000) := sin_encl2 _ (5383/2048) (iadd (4860324577/10000000000) (4958507021/10000000000) (imul_nn (613672111/1250000000) (490945471/1000000000) pt89.2 hd10.1 (by norm_num)) (imul_nx (-49052311/10000000000) (49052311/10000000000) pt89.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-523698799/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-644646987/2500000000) := imul_px (-523698799/2000000000) (-644646987/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (1443182623/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1485640253/10000000000) := imul_nn (1443182623/10000000000) (1485640253/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (940958363/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (4113370649/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (15536002387/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (15703184203/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1184371/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (597759/2097152) := rpow_mid 11 (by norm_num) rp119 rp120 h1 h2
  have hx11 : (2863703/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2875817/1048576) := imul_nn (2863703/1048576) (2875817/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5605/2048) (6057/1048576) (by norm_num) hx11
  have hc11 : (-9214653611/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-366760151/400000000) := cos_encl2 _ (5605/2048) (isub (-9214653611/10000000000) (-366760151/400000000) (imul_py (-919190537/1000000000) (-574484501/625000000) pt90.1 hd11.1 (by norm_num)) (imul_px (-22748241/10000000000) (22748241/10000000000) pt90.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (776993823/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1995613581/5000000000) := sin_encl2 _ (5605/2048) (iadd (776993823/2000000000) (1995613581/5000000000) (imul_nn (3938065287/10000000000) (393813099/1000000000) pt90.2 hd11.1 (by norm_num)) (imul_nx (-13274043/2500000000) (13274043/2500000000) pt90.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-65662171/250000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2589107077/10000000000) := imul_px (-65662171/250000000) (-2589107077/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (274255559/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1137634257/10000000000) := imul_nn (274255559/2500000000) (1137634257/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (284336653/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (381065893/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3216902701/1000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (32544002663/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4525017/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2284579/8388608) := rpow_mid 12 (by norm_num) rp121 rp122 h1 h2
  have hx12 : (741989/262144) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (745115/262144) := imul_nn (741989/262144) (745115/262144) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5809/2048) (1563/262144) (by norm_num) hx12
  have hc12 : (-9555882373/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9519884663/10000000000) := cos_encl2 _ (5809/2048) (isub (-9555882373/10000000000) (-9519884663/10000000000) (imul_py (-9537968287/10000000000) (-9537798749/10000000000) pt91.1 hd12.1 (by norm_num)) (imul_px (-8957043/5000000000) (8957043/5000000000) pt91.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (2947601097/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (765348083/2500000000) := sin_encl2 _ (5809/2048) (iadd (2947601097/10000000000) (765348083/2500000000) (imul_nn (3004470011/10000000000) (1502261709/5000000000) pt91.2 hd12.1 (by norm_num)) (imul_nx (-28434457/5000000000) (28434457/5000000000) pt91.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2602478051/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1283813713/5000000000) := imul_px (-2602478051/10000000000) (-1283813713/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (397501739/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (833748893/10000000000) := imul_nn (397501739/5000000000) (833748893/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-1465131439/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-521681927/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (4120503811/1250000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (8344437889/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (2168995/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2190839/8388608) := rpow_mid 13 (by norm_num) rp123 rp124 h1 h2
  have hx13 : (3063559/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3076345/1048576) := imul_nn (3063559/1048576) (3076345/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (1499/512) (6393/1048576) (by norm_num) hx13
  have hc13 : (-1957026569/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4879536173/5000000000) := cos_encl2 _ (1499/512) (isub (-1957026569/2000000000) (-4879536173/5000000000) (imul_py (-76345261/78125000) (-9772011783/10000000000) pt92.1 hd13.1 (by norm_num)) (imul_px (-12939437/10000000000) (12939437/10000000000) pt92.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (1031349801/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (1090949023/5000000000) := sin_encl2 _ (1499/512) (iadd (1031349801/5000000000) (1090949023/5000000000) (imul_nn (2122279101/10000000000) (2122318547/10000000000) pt92.2 hd13.1 (by norm_num)) (imul_nx (-59579499/10000000000) (59579499/10000000000) pt92.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-511113421/2000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1261674113/5000000000) := imul_px (-511113421/2000000000) (-1261674113/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (133335147/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (35615171/625000000) := imul_nn (133335147/2500000000) (35615171/625000000) hp13 hs13 (by norm_num)
  have hS13 : (-251293659/625000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-44583901/125000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (8374342769/2500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (8486898573/2500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2085865/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4214963/16777216) := rpow_mid 14 (by norm_num) rp125 rp126 h1 h2
  have hx14 : (3152011/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3165045/1048576) := imul_nn (3152011/1048576) (3165045/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (6169/2048) (6517/1048576) (by norm_num) hx14
  have hc14 : (-2481108133/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-4954101481/5000000000) := cos_encl2 _ (6169/2048) (isub (-2481108133/2500000000) (-4954101481/5000000000) (imul_py (-9916413509/10000000000) (-1983244397/2000000000) pt93.1 hd14.1 (by norm_num)) (imul_px (-8019023/10000000000) (8019023/10000000000) pt93.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (1228592869/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (675940353/5000000000) := sin_encl2 _ (6169/2048) (iadd (1228592869/10000000000) (675940353/5000000000) (imul_nn (1290224327/10000000000) (40320289/312500000) pt93.2 hd14.1 (by norm_num)) (imul_nx (-30815729/5000000000) (30815729/5000000000) pt93.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-498665761/2000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-1231859551/5000000000) := imul_px (-498665761/2000000000) (-1231859551/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (152747563/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (169817423/5000000000) := imul_nn (152747563/5000000000) (169817423/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-6514027349/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-3015215591/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (16901433101/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (17143614569/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (2011339/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2032731/8388608) := rpow_mid 15 (by norm_num) rp151 rp152 h1 h2
  have hx15 : (3234131/1048576) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (3247789/1048576) := imul_nn (3234131/1048576) (3247789/1048576) hT hL15 (by norm_num)
  have hd15 := dtrig _ (3165/1024) (6829/1048576) (by norm_num) hx15
  have hc15 : (-9990418817/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-4991798307/5000000000) := cos_encl2 _ (3165/1024) (isub (-9990418817/10000000000) (-4991798307/5000000000) (imul_py (-624194601/625000000) (-1997380363/2000000000) pt94.1 hd15.1 (by norm_num)) (imul_px (-3305201/10000000000) (3305201/10000000000) pt94.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (442452043/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (572547797/10000000000) := sin_encl2 _ (3165/1024) (iadd (442452043/10000000000) (572547797/10000000000) (imul_nn (253747269/5000000000) (253752651/5000000000) pt94.2 hd15.1 (by norm_num)) (imul_nx (-13008499/2000000000) (13008499/2000000000) pt94.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-605220617/2500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-2393769887/10000000000) := imul_px (-605220617/2500000000) (-2393769887/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (13260857/1250000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (69370011/5000000000) := imul_nn (13260857/1250000000) (69370011/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (-8934909817/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-8424201069/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (16954476529/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (860649229/250000000) := SI_step 14 hI14 hi15 (by norm_num)
  have e1 := imul_nx (1990875643/5000000000) (53225537/125000000) hM hS15 (by norm_num)
  have e2 := imul_nn (19312208421/5000000000) (39374702227/10000000000) hT hI15 (by norm_num)
  have e3 := icmul (-1815661851/500000000) (-7181309661/2000000000) (((15:ℕ)):ℝ) (by positivity) hr15 (by norm_num)
  have hPR : (1573232777/2500000000) ≤ PRe 15 σ t ∧ PRe 15 σ t ≤ (3863098441/5000000000) := iadd (1573232777/2500000000) (3863098441/5000000000) (iadd (665721377/156250000) (43632745187/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-159676611/156250000) (-959569153/1000000000) hT hS15 (by norm_num)
  have f2 := imul_py (-2050765741/1250000000) (-16027278593/10000000000) hM hI15 (by norm_num)
  have f3 := icmul (39782571/250000000) (208110033/1000000000) (((15:ℕ)):ℝ) (by positivity) hi15 (by norm_num)
  have hPI : (3726875159/10000000000) ≤ PIm 15 σ t ∧ PIm 15 σ t ≤ (2609565779/5000000000) := isub (3726875159/10000000000) (2609565779/5000000000) (isub (5807975489/10000000000) (3405217199/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1573232777/2500000000)^2 ≤ PRe 15 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3726875159/10000000000)^2 ≤ PIm 15 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 15 σ t (67/128) (135/256) (183/160) (2032731/8388608) (1573232777/2500000000) (3726875159/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp15.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx7 (σ t : ℝ) (h1 : (135/256) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (729/640) ≤ t) (h4 : t ≤ (183/160)) : ZC σ t := by
  refine ⟨13, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (729/640) ≤ t ∧ t ≤ (183/160) := ⟨h3, h4⟩
  have hM : (-121/256) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11640555/16777216) := rpow_mid 2 (by norm_num) rp127 rp128 h1 h2
  have hx2 : (413791/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (415649/524288) := imul_nn (413791/524288) (415649/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (405/512) (929/524288) (by norm_num) hx2
  have hc2 : (3509312181/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1760958651/2500000000) := cos_encl2 _ (405/512) (isub (3509312181/5000000000) (1760958651/2500000000) (imul_nn (7031223963/10000000000) (7031235003/10000000000) pt81.1 hd2.1 (by norm_num)) (imul_px (-12599601/10000000000) (12599601/10000000000) pt81.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (709820749/1000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1780784081/2500000000) := sin_encl2 _ (405/512) (iadd (709820749/1000000000) (1780784081/2500000000) (imul_nn (284426653/400000000) (7110677489/10000000000) pt81.2 hd2.1 (by norm_num)) (imul_px (-2491767/2000000000) (2491767/2000000000) pt81.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4856570757/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2443615917/5000000000) := imul_nn (4856570757/10000000000) (2443615917/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (1227909671/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2471126919/5000000000) := imul_nn (1227909671/2500000000) (2471126919/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (14856570757/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7443615917/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1227909671/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2471126919/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9399681/16777216) := rpow_mid 3 (by norm_num) rp129 rp130 h1 h2
  have hx3 : (164007/131072) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (164697/131072) := imul_nn (164007/131072) (164697/131072) hT hL3 (by norm_num)
  have hd3 := dtrig _ (321/256) (345/131072) (by norm_num) hx3
  have hc3 : (3091108309/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (628228159/2000000000) := cos_encl2 _ (321/256) (isub (3091108309/10000000000) (628228159/2000000000) (imul_nn (1558059577/5000000000) (62322599/200000000) pt82.1 hd3.1 (by norm_num)) (imul_px (-5002169/2000000000) (5002169/2000000000) pt82.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9493856029/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1902058627/2000000000) := sin_encl2 _ (321/256) (iadd (9493856029/10000000000) (1902058627/2000000000) (imul_nn (9502058123/10000000000) (9502091041/10000000000) pt82.2 hd3.1 (by norm_num)) (imul_px (-4101047/5000000000) (4101047/5000000000) pt82.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (862210789/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1759870139/10000000000) := imul_nn (862210789/5000000000) (1759870139/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (5296291349/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5328281027/10000000000) := imul_nn (5296291349/10000000000) (5328281027/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (3316198467/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16647101973/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (10207930033/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2054106973/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8076579/16777216) := rpow_mid 4 (by norm_num) rp131 rp132 h1 h2
  have hx4 : (1655781/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1663003/1048576) := imul_nn (1655781/1048576) (1663003/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3241/2048) (3611/1048576) (by norm_num) hx4
  have hc4 : (-75832087/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-82793849/10000000000) := cos_encl2 _ (3241/2048) (isub (-75832087/5000000000) (-82793849/10000000000) (imul_py (-1465367/125000000) (-117228663/10000000000) pt83.1 hd4.1 (by norm_num)) (imul_px (-17217407/5000000000) (17217407/5000000000) pt83.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9998849843/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4999858273/5000000000) := sin_encl2 _ (3241/2048) (iadd (9998849843/10000000000) (4999858273/5000000000) (imul_nn (2499813387/2500000000) (9999312841/10000000000) pt83.2 hd4.1 (by norm_num)) (imul_nx (-80741/2000000000) (80741/2000000000) pt83.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-3650569/500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-19820909/5000000000) := imul_px (-3650569/500000000) (-19820909/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (4787464191/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (601734971/1250000000) := imul_nn (4787464191/10000000000) (601734971/1250000000) hp4 hs4 (by norm_num)
  have hS4 : (3301596191/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3321492031/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (937212139/625000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (15084414633/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7179969/16777216) := rpow_mid 5 (by norm_num) rp133 rp134 h1 h2
  have hx5 : (961037/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (965107/524288) := imul_nn (961037/524288) (965107/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1881/1024) (2035/524288) (by norm_num) hx5
  have hc5 : (-2667326467/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-103696407/400000000) := cos_encl2 _ (1881/1024) (isub (-2667326467/10000000000) (-103696407/400000000) (imul_py (-2629878227/10000000000) (-525971683/2000000000) pt84.1 hd5.1 (by norm_num)) (imul_px (-468103/125000000) (468103/125000000) pt84.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9637711097/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9658199281/10000000000) := sin_encl2 _ (1881/1024) (iadd (9637711097/10000000000) (9658199281/10000000000) (imul_nn (192958377/200000000) (1205998941/1250000000) pt84.2 hd5.1 (by norm_num)) (imul_nx (-10207753/10000000000) (10207753/10000000000) pt84.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-570753853/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1102492717/10000000000) := imul_px (-570753853/5000000000) (-1102492717/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (102467449/250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4133318153/10000000000) := imul_nn (102467449/250000000) (4133318153/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (15366473249/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (7752483719/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2386761523/1250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9608866393/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6521791/16777216) := rpow_mid 6 (by norm_num) rp135 rp136 h1 h2
  have hx6 : (2139639/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2148873/1048576) := imul_nn (2139639/1048576) (2148873/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1047/512) (4617/1048576) (by norm_num) hx6
  have hc6 : (-4604780459/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-226319393/500000000) := cos_encl2 _ (1047/512) (isub (-4604780459/10000000000) (-226319393/500000000) (imul_py (-4565606289/10000000000) (-456556203/1000000000) pt85.1 hd6.1 (by norm_num)) (imul_px (-3917417/1000000000) (3917417/1000000000) pt85.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (8876733887/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (8917025907/10000000000) := sin_encl2 _ (1047/512) (iadd (8876733887/10000000000) (8917025907/10000000000) (imul_nn (4448418387/5000000000) (444846151/500000000) pt85.2 hd6.1 (by norm_num)) (imul_nx (-20102887/10000000000) (20102887/10000000000) pt85.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1790011869/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1747264931/10000000000) := imul_px (-1790011869/10000000000) (-1747264931/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (685314927/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (866576721/2500000000) := imul_nn (685314927/2000000000) (866576721/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (678823069/500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (13757702507/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (22520666819/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (2268403967/1000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (93947/262144) := rpow_mid 7 (by norm_num) rp137 rp138 h1 h2
  have hx7 : (1162091/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1166997/524288) := imul_nn (1162091/524288) (1166997/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4549/2048) (2453/524288) (by norm_num) hx7
  have hc7 : (-6092244141/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-3008853541/5000000000) := cos_encl2 _ (4549/2048) (isub (-6092244141/10000000000) (-3008853541/5000000000) (imul_py (-6055008749/10000000000) (-3027471237/5000000000) pt86.1 hd7.1 (by norm_num)) (imul_px (-581803/156250000) (581803/156250000) pt86.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (198250739/250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (7986776127/10000000000) := sin_encl2 _ (4549/2048) (iadd (198250739/250000000) (7986776127/10000000000) (imul_nn (7958359289/10000000000) (3979223199/5000000000) pt86.2 hd7.1 (by norm_num)) (imul_nx (-28329729/10000000000) (28329729/10000000000) pt86.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-2183334581/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-2140289393/10000000000) := imul_px (-2183334581/10000000000) (-2140289393/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (705109019/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2862295749/10000000000) := imul_nn (705109019/2500000000) (2862295749/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (11393126799/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (5808706557/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (5068220579/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (25546335419/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2801891/8388608) := rpow_mid 8 (by norm_num) rp139 rp140 h1 h2
  have hx8 : (2483671/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2493993/1048576) := imul_nn (2483671/1048576) (2493993/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4861/2048) (5161/1048576) (by norm_num) hx8
  have hc8 : (-7226810059/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1789583499/2500000000) := cos_encl2 _ (4861/2048) (isub (-7226810059/10000000000) (-1789583499/2500000000) (imul_py (-7192615589/10000000000) (-3596264233/5000000000) pt87.1 hd8.1 (by norm_num)) (imul_px (-3419447/1000000000) (3419447/1000000000) pt87.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (1382381649/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (3491397629/5000000000) := sin_encl2 _ (4861/2048) (iadd (1382381649/2000000000) (3491397629/5000000000) (imul_nn (277892387/400000000) (1736848457/2500000000) pt87.2 hd8.1 (by norm_num)) (imul_nx (-3540143/1000000000) (3540143/1000000000) pt87.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1206918601/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-148226289/625000000) := imul_px (-1206918601/5000000000) (-148226289/625000000) hp8 hc8 (by norm_num)
  have hi8 : (45799551/200000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (583083367/2500000000) := imul_nn (45799551/200000000) (583083367/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (8979289597/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (924579249/1000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (5526216089/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (27878668887/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (1316577/4194304) := rpow_mid 9 (by norm_num) rp141 rp142 h1 h2
  have hx9 : (2624113/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2635151/1048576) := imul_nn (2624113/1048576) (2635151/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (321/128) (5519/1048576) (by norm_num) hx9
  have hc9 : (-4044557999/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8026666043/10000000000) := cos_encl2 _ (321/128) (isub (-4044557999/5000000000) (-8026666043/10000000000) (imul_py (-2014486707/2500000000) (-8057835213/10000000000) pt88.1 hd9.1 (by norm_num)) (imul_px (-3116917/1000000000) (3116917/1000000000) pt88.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (1175891289/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (5964361717/10000000000) := sin_encl2 _ (321/128) (iadd (1175891289/2000000000) (5964361717/10000000000) (imul_nn (5921868067/10000000000) (1184390019/2000000000) pt88.2 hd9.1 (by norm_num)) (imul_nx (-21205811/5000000000) (21205811/5000000000) pt88.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-1269572267/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2498006779/10000000000) := imul_px (-1269572267/5000000000) (-2498006779/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (1829766179/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1872191777/10000000000) := imul_nn (1829766179/10000000000) (1872191777/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (6440145063/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (6747785711/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (920651457/312500000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (3718857583/1250000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2490843/8388608) := rpow_mid 10 (by norm_num) rp143 rp144 h1 h2
  have hx10 : (171887/65536) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (172625/65536) := imul_nn (171887/65536) (172625/65536) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5383/2048) (369/65536) (by norm_num) hx10
  have hc10 : (-4369772843/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-4342061143/5000000000) := cos_encl2 _ (5383/2048) (isub (-4369772843/5000000000) (-4342061143/5000000000) (imul_py (-4355951517/5000000000) (-4355882469/5000000000) pt89.1 hd10.1 (by norm_num)) (imul_px (-6910663/2500000000) (6910663/2500000000) pt89.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (4860324577/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (4958507021/10000000000) := sin_encl2 _ (5383/2048) (iadd (4860324577/10000000000) (4958507021/10000000000) (imul_nn (613672111/1250000000) (490945471/1000000000) pt89.2 hd10.1 (by norm_num)) (imul_nx (-49052311/10000000000) (49052311/10000000000) pt89.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-1297523749/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-127774937/500000000) := imul_px (-1297523749/5000000000) (-127774937/500000000) hp10 hc10 (by norm_num)
  have hi10 : (357565017/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (294467509/2000000000) := imul_nn (357565017/2500000000) (294467509/2000000000) hp10 hs10 (by norm_num)
  have hS10 : (769019513/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (4192286971/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (7722776673/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (31223198209/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4737489/16777216) := rpow_mid 11 (by norm_num) rp145 rp146 h1 h2
  have hx11 : (2863703/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2875817/1048576) := imul_nn (2863703/1048576) (2875817/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5605/2048) (6057/1048576) (by norm_num) hx11
  have hc11 : (-9214653611/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-366760151/400000000) := cos_encl2 _ (5605/2048) (isub (-9214653611/10000000000) (-366760151/400000000) (imul_py (-919190537/1000000000) (-574484501/625000000) pt90.1 hd11.1 (by norm_num)) (imul_px (-22748241/10000000000) (22748241/10000000000) pt90.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (776993823/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1995613581/5000000000) := sin_encl2 _ (5605/2048) (iadd (776993823/2000000000) (1995613581/5000000000) (imul_nn (3938065287/10000000000) (393813099/1000000000) pt90.2 hd11.1 (by norm_num)) (imul_nx (-13274043/2500000000) (13274043/2500000000) pt90.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-650500061/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2564968593/10000000000) := imul_px (-650500061/2500000000) (-2564968593/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1086794597/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (563514077/5000000000) := imul_nn (1086794597/10000000000) (563514077/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (1243097321/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (813659189/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (31977901289/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (32350226363/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2262511/8388608) := rpow_mid 12 (by norm_num) rp147 rp148 h1 h2
  have hx12 : (741989/262144) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (745115/262144) := imul_nn (741989/262144) (745115/262144) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5809/2048) (1563/262144) (by norm_num) hx12
  have hc12 : (-9555882373/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9519884663/10000000000) := cos_encl2 _ (5809/2048) (isub (-9555882373/10000000000) (-9519884663/10000000000) (imul_py (-9537968287/10000000000) (-9537798749/10000000000) pt91.1 hd12.1 (by norm_num)) (imul_px (-8957043/5000000000) (8957043/5000000000) pt91.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (2947601097/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (765348083/2500000000) := sin_encl2 _ (5809/2048) (iadd (2947601097/10000000000) (765348083/2500000000) (imul_nn (3004470011/10000000000) (1502261709/5000000000) pt91.2 hd12.1 (by norm_num)) (imul_nx (-28434457/5000000000) (28434457/5000000000) pt91.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-257733929/1000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1271412261/5000000000) := imul_px (-257733929/1000000000) (-1271412261/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (787323861/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (103211907/1250000000) := imul_nn (787323861/10000000000) (103211907/1250000000) hp12 hs12 (by norm_num)
  have hS12 : (-1334241969/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-28609567/312500000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (655304503/200000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (33175921619/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4337995/16777216) := rpow_mid 13 (by norm_num) rp149 rp150 h1 h2
  have hx13 : (3063559/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3076345/1048576) := imul_nn (3063559/1048576) (3076345/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (1499/512) (6393/1048576) (by norm_num) hx13
  have hc13 : (-1957026569/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4879536173/5000000000) := cos_encl2 _ (1499/512) (isub (-1957026569/2000000000) (-4879536173/5000000000) (imul_py (-76345261/78125000) (-9772011783/10000000000) pt92.1 hd13.1 (by norm_num)) (imul_px (-12939437/10000000000) (12939437/10000000000) pt92.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (1031349801/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (1090949023/5000000000) := sin_encl2 _ (1499/512) (iadd (1031349801/5000000000) (1090949023/5000000000) (imul_nn (2122279101/10000000000) (2122318547/10000000000) pt92.2 hd13.1 (by norm_num)) (imul_nx (-59579499/10000000000) (59579499/10000000000) pt92.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-126504473/500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-312274079/1250000000) := imul_px (-126504473/500000000) (-312274079/1250000000) hp13 hc13 (by norm_num)
  have hi13 : (132005911/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (564161707/10000000000) := imul_nn (132005911/2500000000) (564161707/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-3864331429/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-426712347/1250000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (16646624397/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (16870041663/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_nx (1600171301/10000000000) (913250201/5000000000) hM hS13 (by norm_num)
  have e2 := imul_nn (9480772801/2500000000) (7718044061/2000000000) hT hI13 (by norm_num)
  have e3 := icmul (-1644558149/500000000) (-4059563027/1250000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (265283981/400000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (7940216491/10000000000) := iadd (265283981/400000000) (7940216491/10000000000) (iadd (7904652501/2000000000) (40416720707/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-276239317/625000000) (-1944208131/5000000000) hT hS13 (by norm_num)
  have f2 := imul_py (-797373063/500000000) (-3901552593/2500000000) hM hI13 (by norm_num)
  have f3 := icmul (1716076843/2500000000) (7334102191/10000000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (3852279109/10000000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (2597368813/5000000000) := isub (3852279109/10000000000) (2597368813/5000000000) (isub (111863813/100000000) (6029522499/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (265283981/400000000)^2 ≤ PRe 13 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3852279109/10000000000)^2 ≤ PIm 13 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 13 σ t (135/256) (17/32) (183/160) (4337995/16777216) (265283981/400000000) (3852279109/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

theorem cover (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (363/320) ≤ t) (h4 : t ≤ (183/160)) : ZC σ t := by
  rcases le_total σ (67/128) with g1 | g1
  · 
    rcases le_total t (729/640) with g2 | g2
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
    rcases le_total t (729/640) with g5 | g5
    · 
      rcases le_total σ (135/256) with g6 | g6
      · 
        exact bx4 σ t g1 g6 h3 g5
      · 
        exact bx5 σ t g6 h2 h3 g5
    · 
      rcases le_total σ (135/256) with g7 | g7
      · 
        exact bx6 σ t g1 g7 g5 h4
      · 
        exact bx7 σ t g7 h2 g5 h4

theorem zeta_ne_zero_rect (s : ℂ) : (33/64) ≤ s.re → s.re ≤ (17/32) → (363/320) ≤ |s.im| → |s.im| ≤ (183/160) → riemannZeta s ≠ 0 := by
  intro h1 h2 h0 h3
  exact zeta_of_ZC s (by linarith) (by linarith) (cover s.re |s.im| h1 h2 h0 h3)

end RB_T120_c64
end EM

#print axioms EM.RB_T120_c64.zeta_ne_zero_rect
