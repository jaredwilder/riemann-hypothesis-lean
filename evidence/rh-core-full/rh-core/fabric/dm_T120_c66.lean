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

namespace RB_T120_c66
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

theorem logb51 : (3931825632723369/1000000000000000) ≤ Real.log (((51:ℕ)):ℝ) ∧ Real.log (((51:ℕ)):ℝ) ≤ (1965912816362619/500000000000000) :=
  log_next 50 (by norm_num) 40 (391202300542719/100000000000000) (1956011502714529/500000000000000) (3931825632723369/1000000000000000) (1965912816362619/500000000000000) logb50.1 logb50.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb52 : (395124371858047/100000000000000) ≤ Real.log (((52:ℕ)):ℝ) ∧ Real.log (((52:ℕ)):ℝ) ≤ (197562185929117/50000000000000) :=
  log_next 51 (by norm_num) 40 (3931825632723369/1000000000000000) (1965912816362619/500000000000000) (395124371858047/100000000000000) (197562185929117/50000000000000) logb51.1 logb51.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb53 : (992572978387791/250000000000000) ≤ Real.log (((53:ℕ)):ℝ) ∧ Real.log (((53:ℕ)):ℝ) ≤ (794058382710607/200000000000000) :=
  log_next 52 (by norm_num) 40 (395124371858047/100000000000000) (197562185929117/50000000000000) (992572978387791/250000000000000) (794058382710607/200000000000000) logb52.1 logb52.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem pt0 : ((6961460623/10000000000) ≤ Real.cos (205/256) ∧ Real.cos (205/256) ≤ (435091289/625000000)) ∧ ((358950087/500000000) ≤ Real.sin (205/256) ∧ Real.sin (205/256) ≤ (7179001741/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (11831203/16777216) ≤ (((2:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (129/256) 129 256 (11831203/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 128 256 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((1483642719/5000000000) ≤ Real.cos (325/256) ∧ Real.cos (325/256) ≤ (2967285439/10000000000)) ∧ ((954961869/1000000000) ≤ Real.sin (325/256) ∧ Real.sin (325/256) ≤ (9549618691/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (602803/1048576) ≤ (((3:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (129/256) 129 256 (602803/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 128 256 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((-312493663/10000000000) ≤ Real.cos (3281/2048) ∧ Real.cos (3281/2048) ≤ (-156246831/5000000000)) ∧ ((312347381/312500000) ≤ Real.sin (3281/2048) ∧ Real.sin (3281/2048) ≤ (9995116193/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (4171651/8388608) ≤ (((4:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (129/256) 129 256 (4171651/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 128 256 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-712645039/2500000000) ≤ Real.cos (3809/2048) ∧ Real.cos (3809/2048) ≤ (-570116031/2000000000)) ∧ ((1198137831/1250000000) ≤ Real.sin (3809/2048) ∧ Real.sin (3809/2048) ≤ (9585102649/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (3727987/8388608) ≤ (((5:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (129/256) 129 256 (3727987/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 128 256 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((-2395004423/5000000000) ≤ Real.cos (265/128) ∧ Real.cos (265/128) ≤ (-958001769/2000000000)) ∧ ((438907209/500000000) ≤ Real.sin (265/128) ∧ Real.sin (265/128) ≤ (8778144181/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (850187/2097152) ≤ (((6:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (129/256) 129 256 (850187/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 128 256 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-195947873/312500000) ≤ Real.cos (4605/2048) ∧ Real.cos (4605/2048) ≤ (-1254066387/2000000000)) ∧ ((7789925379/10000000000) ≤ Real.sin (4605/2048) ∧ Real.sin (4605/2048) ≤ (389496269/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (6293171/16777216) ≤ (((7:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (129/256) 129 256 (6293171/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 128 256 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-924129611/1250000000) ≤ Real.cos (4921/2048) ∧ Real.cos (4921/2048) ≤ (-7393036887/10000000000)) ∧ ((269348861/400000000) ≤ Real.sin (4921/2048) ∧ Real.sin (4921/2048) ≤ (3366860763/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (5883653/16777216) ≤ (((8:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (129/256) 129 256 (5883653/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 8 (by norm_num) (1/2) 128 256 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((-329561737/400000000) ≤ Real.cos (325/128) ∧ Real.cos (325/128) ≤ (-257470107/312500000)) ∧ ((5667288897/10000000000) ≤ Real.sin (325/128) ∧ Real.sin (325/128) ≤ (2833644449/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (5544609/16777216) ≤ (((9:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (129/256) 129 256 (5544609/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (699051/2097152) :=
  rpow_hi 9 (by norm_num) (1/2) 128 256 (699051/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((-8865567011/10000000000) ≤ Real.cos (5449/2048) ∧ Real.cos (5449/2048) ≤ (-886556701/1000000000)) ∧ ((185047979/400000000) ≤ Real.sin (5449/2048) ∧ Real.sin (5449/2048) ≤ (1156549869/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (2628957/8388608) ≤ (((10:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (129/256) 129 256 (2628957/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (331589/1048576) :=
  rpow_hi 10 (by norm_num) (1/2) 128 256 (331589/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-4659672509/5000000000) ≤ Real.cos (2837/1024) ∧ Real.cos (2837/1024) ≤ (-9319345017/10000000000)) ∧ ((3626266459/10000000000) ≤ Real.sin (2837/1024) ∧ Real.sin (2837/1024) ≤ (181313323/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (2505679/8388608) ≤ (((11:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (129/256) 129 256 (2505679/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5058523/16777216) :=
  rpow_hi 11 (by norm_num) (1/2) 128 256 (5058523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-1204547129/1250000000) ≤ Real.cos (735/256) ∧ Real.cos (735/256) ≤ (-9636377031/10000000000)) ∧ ((1336061161/5000000000) ≤ Real.sin (735/256) ∧ Real.sin (735/256) ≤ (2672122323/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (4796379/16777216) ≤ (((12:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (129/256) 129 256 (4796379/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (151349/524288) :=
  rpow_hi 12 (by norm_num) (1/2) 128 256 (151349/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-2460620891/2500000000) ≤ Real.cos (3035/1024) ∧ Real.cos (3035/1024) ≤ (-9842483563/10000000000)) ∧ ((110494579/625000000) ≤ Real.sin (3035/1024) ∧ Real.sin (3035/1024) ≤ (353582653/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (4606771/16777216) ≤ (((13:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (129/256) 129 256 (4606771/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4653165/16777216) :=
  rpow_hi 13 (by norm_num) (1/2) 128 256 (4653165/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((-9957455673/10000000000) ≤ Real.cos (6245/2048) ∧ Real.cos (6245/2048) ≤ (-1244681959/1250000000)) ∧ ((921453491/10000000000) ≤ Real.sin (6245/2048) ∧ Real.sin (6245/2048) ≤ (230363373/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (4437911/16777216) ≤ (((14:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 14 (by norm_num) (129/256) 129 256 (4437911/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2241951/8388608) :=
  rpow_hi 14 (by norm_num) (1/2) 128 256 (2241951/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((-9999195287/10000000000) ≤ Real.cos (801/256) ∧ Real.cos (801/256) ≤ (-4999597643/5000000000)) ∧ ((15857579/1250000000) ≤ Real.sin (801/256) ∧ Real.sin (801/256) ≤ (126860633/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (2143137/8388608) ≤ (((15:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 15 (by norm_num) (129/256) 129 256 (2143137/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4331861/16777216) :=
  rpow_hi 15 (by norm_num) (1/2) 128 256 (4331861/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((-9980773373/10000000000) ≤ Real.cos (6561/2048) ∧ Real.cos (6561/2048) ≤ (-2495193343/2500000000)) ∧ ((-77476093/1250000000) ≤ Real.sin (6561/2048) ∧ Real.sin (6561/2048) ≤ (-619808743/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (4149121/16777216) ≤ (((16:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 16 (by norm_num) (129/256) 129 256 (4149121/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((16:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2097153/8388608) :=
  rpow_hi 16 (by norm_num) (1/2) 128 256 (2097153/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((-9912567423/10000000000) ≤ Real.cos (6705/2048) ∧ Real.cos (6705/2048) ≤ (-4956283711/5000000000)) ∧ ((-659736141/5000000000) ≤ Real.sin (6705/2048) ∧ Real.sin (6705/2048) ≤ (-1319472281/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (4024285/16777216) ≤ (((17:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 17 (by norm_num) (129/256) 129 256 (4024285/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((17:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4069075/16777216) :=
  rpow_hi 17 (by norm_num) (1/2) 128 256 (4069075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((-2451031331/2500000000) ≤ Real.cos (855/256) ∧ Real.cos (855/256) ≤ (-9804125323/10000000000)) ∧ ((-1969549859/10000000000) ≤ Real.sin (855/256) ∧ Real.sin (855/256) ≤ (-984774929/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (3910029/16777216) ≤ (((18:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 18 (by norm_num) (129/256) 129 256 (3910029/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((18:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1977215/8388608) :=
  rpow_hi 18 (by norm_num) (1/2) 128 256 (1977215/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((-9661966133/10000000000) ≤ Real.cos (871/256) ∧ Real.cos (871/256) ≤ (-2415491533/2500000000)) ∧ ((-1289031657/5000000000) ≤ Real.sin (871/256) ∧ Real.sin (871/256) ≤ (-2578063313/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (3804939/16777216) ≤ (((19:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 19 (by norm_num) (129/256) 129 256 (3804939/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((19:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (15035/65536) :=
  rpow_hi 19 (by norm_num) (1/2) 128 256 (15035/65536) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((-4746439487/5000000000) ≤ Real.cos (7089/2048) ∧ Real.cos (7089/2048) ≤ (-9492878973/10000000000)) ∧ ((-196505097/625000000) ≤ Real.sin (7089/2048) ∧ Real.sin (7089/2048) ≤ (-3144081551/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (3707853/16777216) ≤ (((20:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 20 (by norm_num) (129/256) 129 256 (3707853/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((20:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1875751/8388608) :=
  rpow_hi 20 (by norm_num) (1/2) 128 256 (1875751/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((-1859933633/2000000000) ≤ Real.cos (7205/2048) ∧ Real.cos (7205/2048) ≤ (-2324917041/2500000000)) ∧ ((-367643469/1000000000) ≤ Real.sin (7205/2048) ∧ Real.sin (7205/2048) ≤ (-3676434689/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp58 : (904451/4194304) ≤ (((21:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 21 (by norm_num) (129/256) 129 256 (904451/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((21:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3661091/16777216) :=
  rpow_hi 21 (by norm_num) (1/2) 128 256 (3661091/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt60 : ((-9088887423/10000000000) ≤ Real.cos (7315/2048) ∧ Real.cos (7315/2048) ≤ (-4544443711/5000000000)) ∧ ((-1042596681/2500000000) ≤ Real.sin (7315/2048) ∧ Real.sin (7315/2048) ≤ (-4170386723/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp61 : (3533983/16777216) ≤ (((22:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 22 (by norm_num) (129/256) 129 256 (3533983/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((22:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3576917/16777216) :=
  rpow_hi 22 (by norm_num) (1/2) 128 256 (3576917/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt63 : ((-110790307/125000000) ≤ Real.cos (1855/512) ∧ Real.cos (1855/512) ≤ (-8863224559/10000000000)) ∧ ((-4630685739/10000000000) ≤ Real.sin (1855/512) ∧ Real.sin (1855/512) ≤ (-2315342869/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp64 : (3455703/16777216) ≤ (((23:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 23 (by norm_num) (129/256) 129 256 (3455703/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((23:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1749147/8388608) :=
  rpow_hi 23 (by norm_num) (1/2) 128 256 (1749147/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt66 : ((-2156043091/2500000000) ≤ Real.cos (7521/2048) ∧ Real.cos (7521/2048) ≤ (-8624172363/10000000000)) ∧ ((-5061980941/10000000000) ≤ Real.sin (7521/2048) ∧ Real.sin (7521/2048) ≤ (-253099047/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp67 : (3382381/16777216) ≤ (((24:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 24 (by norm_num) (129/256) 129 256 (3382381/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((24:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3424637/16777216) :=
  rpow_hi 24 (by norm_num) (1/2) 128 256 (3424637/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt69 : ((-8377505829/10000000000) ≤ Real.cos (7617/2048) ∧ Real.cos (7617/2048) ≤ (-2094376457/2500000000)) ∧ ((-5460530753/10000000000) ≤ Real.sin (7617/2048) ∧ Real.sin (7617/2048) ≤ (-85320793/156250000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp70 : (1656757/8388608) ≤ (((25:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 25 (by norm_num) (129/256) 129 256 (1656757/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (((25:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1677723/8388608) :=
  rpow_hi 25 (by norm_num) (1/2) 128 256 (1677723/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt72 : ((-8120991417/10000000000) ≤ Real.cos (3855/1024) ∧ Real.cos (3855/1024) ≤ (-1015123927/1250000000)) ∧ ((-2917597403/5000000000) ≤ Real.sin (3855/1024) ∧ Real.sin (3855/1024) ≤ (-1167038961/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp73 : (1624335/8388608) ≤ (((26:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 26 (by norm_num) (129/256) 129 256 (1624335/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((26:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3290285/16777216) :=
  rpow_hi 26 (by norm_num) (1/2) 128 256 (3290285/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt75 : ((-7859823887/10000000000) ≤ Real.cos (7799/2048) ∧ Real.cos (7799/2048) ≤ (-3929911943/5000000000)) ∧ ((-6182488859/10000000000) ≤ Real.sin (7799/2048) ∧ Real.sin (7799/2048) ≤ (-3091244429/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp76 : (199217/1048576) ≤ (((27:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 27 (by norm_num) (129/256) 129 256 (199217/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (((27:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3228779/16777216) :=
  rpow_hi 27 (by norm_num) (1/2) 128 256 (3228779/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt78 : ((-379667759/500000000) ≤ Real.cos (7885/2048) ∧ Real.cos (7885/2048) ≤ (-7593355179/10000000000)) ∧ ((-6506992941/10000000000) ≤ Real.sin (7885/2048) ∧ Real.sin (7885/2048) ≤ (-325349647/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp79 : (3129591/16777216) ≤ (((28:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 28 (by norm_num) (129/256) 129 256 (3129591/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (((28:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1585299/8388608) :=
  rpow_hi 28 (by norm_num) (1/2) 128 256 (1585299/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt81 : ((-1464696233/2000000000) ≤ Real.cos (249/64) ∧ Real.cos (249/64) ≤ (-1830870291/2500000000)) ∧ ((-6809304197/10000000000) ≤ Real.sin (249/64) ∧ Real.sin (249/64) ≤ (-1702326049/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp82 : (1537369/8388608) ≤ (((29:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 29 (by norm_num) (129/256) 129 256 (1537369/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (((29:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3115453/16777216) :=
  rpow_hi 29 (by norm_num) (1/2) 128 256 (3115453/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt84 : ((-881063861/1250000000) ≤ Real.cos (8049/2048) ∧ Real.cos (8049/2048) ≤ (-7048510887/10000000000)) ∧ ((-443347063/625000000) ≤ Real.sin (8049/2048) ∧ Real.sin (8049/2048) ≤ (-7093553007/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp85 : (3022657/16777216) ≤ (((30:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 30 (by norm_num) (129/256) 129 256 (3022657/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (((30:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3063089/16777216) :=
  rpow_hi 30 (by norm_num) (1/2) 128 256 (3063089/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt87 : ((-3388445753/5000000000) ≤ Real.cos (4063/1024) ∧ Real.cos (4063/1024) ≤ (-1355378301/2000000000)) ∧ ((-114898203/156250000) ≤ Real.sin (4063/1024) ∧ Real.sin (4063/1024) ≤ (-7353484991/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp88 : (743281/4194304) ≤ (((31:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 31 (by norm_num) (129/256) 129 256 (743281/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (((31:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3013279/16777216) :=
  rpow_hi 31 (by norm_num) (1/2) 128 256 (3013279/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt90 : ((-6503115279/10000000000) ≤ Real.cos (8201/2048) ∧ Real.cos (8201/2048) ≤ (-3251557639/5000000000)) ∧ ((-3798338179/5000000000) ≤ Real.sin (8201/2048) ∧ Real.sin (8201/2048) ≤ (-7596676357/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp91 : (2925937/16777216) ≤ (((32:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 32 (by norm_num) (129/256) 129 256 (2925937/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (((32:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2965823/16777216) :=
  rpow_hi 32 (by norm_num) (1/2) 128 256 (2965823/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt93 : ((-3114130937/5000000000) ≤ Real.cos (4137/1024) ∧ Real.cos (4137/1024) ≤ (-6228261873/10000000000)) ∧ ((-782360237/1000000000) ≤ Real.sin (4137/1024) ∧ Real.sin (4137/1024) ≤ (-7823602369/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp94 : (1440459/8388608) ≤ (((33:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 33 (by norm_num) (129/256) 129 256 (1440459/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (((33:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2920541/16777216) :=
  rpow_hi 33 (by norm_num) (1/2) 128 256 (2920541/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt96 : ((-2976672699/5000000000) ≤ Real.cos (8345/2048) ∧ Real.cos (8345/2048) ≤ (-5953345397/10000000000)) ∧ ((-8034779311/10000000000) ≤ Real.sin (8345/2048) ∧ Real.sin (8345/2048) ≤ (-803477931/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp97 : (177369/1048576) ≤ (((34:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 34 (by norm_num) (129/256) 129 256 (177369/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (((34:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2877271/16777216) :=
  rpow_hi 34 (by norm_num) (1/2) 128 256 (2877271/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt99 : ((-1420833327/2500000000) ≤ Real.cos (8413/2048) ∧ Real.cos (8413/2048) ≤ (-5683333307/10000000000)) ∧ ((-822798411/1000000000) ≤ Real.sin (8413/2048) ∧ Real.sin (8413/2048) ≤ (-8227984109/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp100 : (174797/1048576) ≤ (((35:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 35 (by norm_num) (129/256) 129 256 (174797/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (((35:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1417935/8388608) :=
  rpow_hi 35 (by norm_num) (1/2) 128 256 (1417935/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt102 : ((-5411163053/10000000000) ≤ Real.cos (265/64) ∧ Real.cos (265/64) ≤ (-1352790763/2500000000)) ∧ ((-1681895531/2000000000) ≤ Real.sin (265/64) ∧ Real.sin (265/64) ≤ (-4204738827/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp103 : (2757331/16777216) ≤ (((36:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 36 (by norm_num) (129/256) 129 256 (2757331/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (((36:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2796205/16777216) :=
  rpow_hi 36 (by norm_num) (1/2) 128 256 (2796205/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt105 : ((-5141580339/10000000000) ≤ Real.cos (8545/2048) ∧ Real.cos (8545/2048) ≤ (-2570790169/5000000000)) ∧ ((-8576954683/10000000000) ≤ Real.sin (8545/2048) ∧ Real.sin (8545/2048) ≤ (-4288477341/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp106 : (679881/4194304) ≤ (((37:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 37 (by norm_num) (129/256) 129 256 (679881/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp107 : (((37:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (172385/1048576) :=
  rpow_hi 37 (by norm_num) (1/2) 128 256 (172385/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt108 : ((-4875347577/10000000000) ≤ Real.cos (269/64) ∧ Real.cos (269/64) ≤ (-609418447/1250000000)) ∧ ((-8731035793/10000000000) ≤ Real.sin (269/64) ∧ Real.sin (269/64) ≤ (-545689737/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp109 : (1341611/8388608) ≤ (((38:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 38 (by norm_num) (129/256) 129 256 (1341611/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (((38:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1360813/8388608) :=
  rpow_hi 38 (by norm_num) (1/2) 128 256 (1360813/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt111 : ((-2306584163/5000000000) ≤ Real.cos (8669/2048) ∧ Real.cos (8669/2048) ≤ (-184526733/400000000)) ∧ ((-1774470941/2000000000) ≤ Real.sin (8669/2048) ∧ Real.sin (8669/2048) ≤ (-554522169/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp112 : (1324165/8388608) ≤ (((39:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 39 (by norm_num) (129/256) 129 256 (1324165/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (((39:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2686507/16777216) :=
  rpow_hi 39 (by norm_num) (1/2) 128 256 (2686507/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt114 : ((-34810349/80000000) ≤ Real.cos (8729/2048) ∧ Real.cos (8729/2048) ≤ (-543911703/1250000000)) ∧ ((-9003679459/10000000000) ≤ Real.sin (8729/2048) ∧ Real.sin (8729/2048) ≤ (-4501839729/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp115 : (1307379/8388608) ≤ (((40:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 40 (by norm_num) (129/256) 129 256 (1307379/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp116 : (((40:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2652713/16777216) :=
  rpow_hi 40 (by norm_num) (1/2) 128 256 (2652713/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt117 : ((-2045070319/5000000000) ≤ Real.cos (2197/512) ∧ Real.cos (2197/512) ≤ (-4090140637/10000000000)) ∧ ((-4562640397/5000000000) ≤ Real.sin (2197/512) ∧ Real.sin (2197/512) ≤ (-9125280793/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp118 : (322803/2097152) ≤ (((41:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 41 (by norm_num) (129/256) 129 256 (322803/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp119 : (((41:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2620163/16777216) :=
  rpow_hi 41 (by norm_num) (1/2) 128 256 (2620163/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt120 : ((-3834614271/10000000000) ≤ Real.cos (8845/2048) ∧ Real.cos (8845/2048) ≤ (-383461427/1000000000)) ∧ ((-9235568927/10000000000) ≤ Real.sin (8845/2048) ∧ Real.sin (8845/2048) ≤ (-4617784463/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp121 : (318907/2097152) ≤ (((42:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 42 (by norm_num) (129/256) 129 256 (318907/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp122 : (((42:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2588783/16777216) :=
  rpow_hi 42 (by norm_num) (1/2) 128 256 (2588783/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt123 : ((-3580677207/10000000000) ≤ Real.cos (8901/2048) ∧ Real.cos (8901/2048) ≤ (-1790338603/5000000000)) ∧ ((-4668478091/5000000000) ≤ Real.sin (8901/2048) ∧ Real.sin (8901/2048) ≤ (-9336956181/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp124 : (78787/524288) ≤ (((43:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 43 (by norm_num) (129/256) 129 256 (78787/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp125 : (((43:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (319813/2097152) :=
  rpow_hi 43 (by norm_num) (1/2) 128 256 (319813/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt126 : ((-833317959/2500000000) ≤ Real.cos (8955/2048) ∧ Real.cos (8955/2048) ≤ (-666654367/2000000000)) ∧ ((-9428112159/10000000000) ≤ Real.sin (8955/2048) ∧ Real.sin (8955/2048) ≤ (-4714056079/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp127 : (2492145/16777216) ≤ (((44:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 44 (by norm_num) (129/256) 129 256 (2492145/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp128 : (((44:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2529263/16777216) :=
  rpow_hi 44 (by norm_num) (1/2) 128 256 (2529263/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt129 : ((-123527749/400000000) ≤ Real.cos (563/128) ∧ Real.cos (563/128) ≤ (-772048431/2500000000)) ∧ ((-9511207049/10000000000) ≤ Real.sin (563/128) ∧ Real.sin (563/128) ≤ (-1188900881/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp130 : (2464083/16777216) ≤ (((45:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 45 (by norm_num) (129/256) 129 256 (2464083/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp131 : (((45:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1250501/8388608) :=
  rpow_hi 45 (by norm_num) (1/2) 128 256 (1250501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt132 : ((-142286439/500000000) ≤ Real.cos (2265/512) ∧ Real.cos (2265/512) ≤ (-2845728779/10000000000)) ∧ ((-9586544097/10000000000) ≤ Real.sin (2265/512) ∧ Real.sin (2265/512) ≤ (-299579503/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp133 : (2436943/16777216) ≤ (((46:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 46 (by norm_num) (129/256) 129 256 (2436943/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp134 : (((46:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (618417/4194304) :=
  rpow_hi 46 (by norm_num) (1/2) 128 256 (618417/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt135 : ((-1303071863/5000000000) ≤ Real.cos (9111/2048) ∧ Real.cos (9111/2048) ≤ (-104245749/400000000)) ∧ ((-9654429807/10000000000) ≤ Real.sin (9111/2048) ∧ Real.sin (9111/2048) ≤ (-4827214903/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp136 : (602669/4194304) ≤ (((47:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 47 (by norm_num) (129/256) 129 256 (602669/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp137 : (((47:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2447211/16777216) :=
  rpow_hi 47 (by norm_num) (1/2) 128 256 (2447211/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt138 : ((-473937327/2000000000) ≤ Real.cos (9161/2048) ∧ Real.cos (9161/2048) ≤ (-1184843317/5000000000)) ∧ ((-9715172941/10000000000) ≤ Real.sin (9161/2048) ∧ Real.sin (9161/2048) ≤ (-485758647/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp139 : (2385237/16777216) ≤ (((48:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 48 (by norm_num) (129/256) 129 256 (2385237/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp140 : (((48:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2421585/16777216) :=
  rpow_hi 48 (by norm_num) (1/2) 128 256 (2421585/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt141 : ((-427317497/2000000000) ≤ Real.cos (4605/1024) ∧ Real.cos (4605/1024) ≤ (-534146871/2500000000)) ∧ ((-9769083577/10000000000) ≤ Real.sin (4605/1024) ∧ Real.sin (4605/1024) ≤ (-1221135447/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp142 : (1180291/8388608) ≤ (((49:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 49 (by norm_num) (129/256) 129 256 (1180291/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp143 : (((49:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (599187/4194304) :=
  rpow_hi 49 (by norm_num) (1/2) 128 256 (599187/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt144 : ((-955925859/5000000000) ≤ Real.cos (9257/2048) ∧ Real.cos (9257/2048) ≤ (-1911851717/10000000000)) ∧ ((-4907769937/5000000000) ≤ Real.sin (9257/2048) ∧ Real.sin (9257/2048) ≤ (-9815539873/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp145 : (73021/524288) ≤ (((50:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 50 (by norm_num) (129/256) 129 256 (73021/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp146 : (((50:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2372659/16777216) :=
  rpow_hi 50 (by norm_num) (1/2) 128 256 (2372659/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt147 : ((-843054543/5000000000) ≤ Real.cos (1163/256) ∧ Real.cos (1163/256) ≤ (-337221817/2000000000)) ∧ ((-9856826881/10000000000) ≤ Real.sin (1163/256) ∧ Real.sin (1163/256) ≤ (-3850323/3906250)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp148 : (2313471/16777216) ≤ (((51:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 51 (by norm_num) (129/256) 129 256 (2313471/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp149 : (((51:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2349283/16777216) :=
  rpow_hi 51 (by norm_num) (1/2) 128 256 (2349283/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt150 : ((-1464308831/10000000000) ≤ Real.cos (4675/1024) ∧ Real.cos (4675/1024) ≤ (-146430883/1000000000)) ∧ ((-4946104519/5000000000) ≤ Real.sin (4675/1024) ∧ Real.sin (4675/1024) ≤ (-9892209037/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp151 : (2290945/16777216) ≤ (((52:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 52 (by norm_num) (129/256) 129 256 (2290945/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp152 : (((52:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (290823/2097152) :=
  rpow_hi 52 (by norm_num) (1/2) 128 256 (290823/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt153 : ((-1246614743/10000000000) ≤ Real.cos (9395/2048) ∧ Real.cos (9395/2048) ≤ (-623307371/5000000000)) ∧ ((-9921993333/10000000000) ≤ Real.sin (9395/2048) ∧ Real.sin (9395/2048) ≤ (-2480498333/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp154 : (567265/4194304) ≤ (((53:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 53 (by norm_num) (129/256) 129 256 (567265/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp155 : (((53:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1152265/8388608) :=
  rpow_hi 53 (by norm_num) (1/2) 128 256 (1152265/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp156 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (65/128) 130 256 (2949803/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp157 : (((2:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (1478901/2097152) :=
  rpow_hi 2 (by norm_num) (129/256) 129 256 (1478901/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp158 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (65/128) 130 256 (9603547/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp159 : (((3:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (9644853/16777216) :=
  rpow_hi 3 (by norm_num) (129/256) 129 256 (9644853/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp160 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (65/128) 130 256 (2074561/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp161 : (((4:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (8343307/16777216) :=
  rpow_hi 4 (by norm_num) (129/256) 129 256 (8343307/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp162 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (65/128) 130 256 (7409247/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp163 : (((5:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (7455979/16777216) :=
  rpow_hi 5 (by norm_num) (129/256) 129 256 (7455979/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp164 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (65/128) 130 256 (3377029/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp165 : (((6:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (6801501/16777216) :=
  rpow_hi 6 (by norm_num) (129/256) 129 256 (6801501/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp166 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (65/128) 130 256 (6245517/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp167 : (((7:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (786647/2097152) :=
  rpow_hi 7 (by norm_num) (129/256) 129 256 (786647/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp168 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (65/128) 130 256 (2918027/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp169 : (((8:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2941829/8388608) :=
  rpow_hi 8 (by norm_num) (129/256) 129 256 (2941829/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp170 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (65/128) 130 256 (687153/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp171 : (((9:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2772307/8388608) :=
  rpow_hi 9 (by norm_num) (129/256) 129 256 (2772307/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp172 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (65/128) 130 256 (5210833/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp173 : (((10:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (5257919/16777216) :=
  rpow_hi 10 (by norm_num) (129/256) 129 256 (5257919/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp174 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (65/128) 130 256 (1241159/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp175 : (((11:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (5011363/16777216) :=
  rpow_hi 11 (by norm_num) (129/256) 129 256 (5011363/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp176 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (65/128) 130 256 (4750047/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp177 : (((12:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (149887/524288) :=
  rpow_hi 12 (by norm_num) (129/256) 129 256 (149887/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp178 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (65/128) 130 256 (4560845/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp179 : (((13:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (575847/2097152) :=
  rpow_hi 13 (by norm_num) (129/256) 129 256 (575847/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp180 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (65/128) 130 256 (1098099/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp181 : (((14:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (1109479/4194304) :=
  rpow_hi 14 (by norm_num) (129/256) 129 256 (1109479/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp182 : (4241171/16777216) ≤ (((15:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (65/128) 130 256 (4241171/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp183 : (((15:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (4286279/16777216) :=
  rpow_hi 15 (by norm_num) (129/256) 129 256 (4286279/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp184 : (2052213/8388608) ≤ (((16:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (65/128) 130 256 (2052213/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp185 : (((16:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2074563/8388608) :=
  rpow_hi 16 (by norm_num) (129/256) 129 256 (2074563/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp186 : (3979993/16777216) ≤ (((17:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (65/128) 130 256 (3979993/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp187 : (((17:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2012145/8388608) :=
  rpow_hi 17 (by norm_num) (129/256) 129 256 (2012145/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp188 : (3866131/16777216) ≤ (((18:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 18 (by norm_num) (65/128) 130 256 (3866131/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp189 : (((18:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (1955017/8388608) :=
  rpow_hi 18 (by norm_num) (129/256) 129 256 (1955017/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp190 : (1880713/8388608) ≤ (((19:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 19 (by norm_num) (65/128) 130 256 (1880713/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp191 : (((19:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (237809/1048576) :=
  rpow_hi 19 (by norm_num) (129/256) 129 256 (237809/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp192 : (916179/4194304) ≤ (((20:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 20 (by norm_num) (65/128) 130 256 (916179/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp193 : (((20:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (1853929/8388608) :=
  rpow_hi 20 (by norm_num) (129/256) 129 256 (1853929/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp194 : (3575033/16777216) ≤ (((21:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 21 (by norm_num) (65/128) 130 256 (3575033/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp195 : (((21:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (3617809/16777216) :=
  rpow_hi 21 (by norm_num) (129/256) 129 256 (3617809/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp196 : (3491569/16777216) ≤ (((22:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 22 (by norm_num) (65/128) 130 256 (3491569/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp197 : (((22:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (883497/4194304) :=
  rpow_hi 22 (by norm_num) (129/256) 129 256 (883497/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp198 : (853409/4194304) ≤ (((23:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 23 (by norm_num) (65/128) 130 256 (853409/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp199 : (((23:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (863927/4194304) :=
  rpow_hi 23 (by norm_num) (129/256) 129 256 (863927/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp200 : (3340651/16777216) ≤ (((24:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 24 (by norm_num) (65/128) 130 256 (3340651/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp201 : (((24:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (1691193/8388608) :=
  rpow_hi 24 (by norm_num) (129/256) 129 256 (1691193/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp202 : (204507/1048576) ≤ (((25:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 25 (by norm_num) (65/128) 130 256 (204507/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp203 : (((25:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (3313519/16777216) :=
  rpow_hi 25 (by norm_num) (129/256) 129 256 (3313519/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp204 : (3207587/16777216) ≤ (((26:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 26 (by norm_num) (65/128) 130 256 (3207587/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp205 : (((26:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (3248675/16777216) :=
  rpow_hi 26 (by norm_num) (129/256) 129 256 (3248675/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp206 : (3146699/16777216) ≤ (((27:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 27 (by norm_num) (65/128) 130 256 (3146699/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp207 : (((27:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (3187477/16777216) :=
  rpow_hi 27 (by norm_num) (129/256) 129 256 (3187477/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp208 : (3089119/16777216) ≤ (((28:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 28 (by norm_num) (65/128) 130 256 (3089119/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp209 : (((28:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (782399/4194304) :=
  rpow_hi 28 (by norm_num) (129/256) 129 256 (782399/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp210 : (3034559/16777216) ≤ (((29:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 29 (by norm_num) (65/128) 130 256 (3034559/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp211 : (((29:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (3074743/16777216) :=
  rpow_hi 29 (by norm_num) (129/256) 129 256 (3074743/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp212 : (745691/4194304) ≤ (((30:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 30 (by norm_num) (65/128) 130 256 (745691/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp213 : (((30:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (1511331/8388608) :=
  rpow_hi 30 (by norm_num) (129/256) 129 256 (1511331/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp214 : (2933509/16777216) ≤ (((31:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 31 (by norm_num) (65/128) 130 256 (2933509/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp215 : (((31:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2973129/16777216) :=
  rpow_hi 31 (by norm_num) (129/256) 129 256 (2973129/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp216 : (2886593/16777216) ≤ (((32:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 32 (by norm_num) (65/128) 130 256 (2886593/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp217 : (((32:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (1462971/8388608) :=
  rpow_hi 32 (by norm_num) (129/256) 129 256 (1462971/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp218 : (2841837/16777216) ≤ (((33:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 33 (by norm_num) (65/128) 130 256 (2841837/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp219 : (((33:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2880923/16777216) :=
  rpow_hi 33 (by norm_num) (129/256) 129 256 (2880923/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp220 : (349885/2097152) ≤ (((34:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 34 (by norm_num) (65/128) 130 256 (349885/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp221 : (((34:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2837909/16777216) :=
  rpow_hi 34 (by norm_num) (129/256) 129 256 (2837909/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp222 : (2758179/16777216) ≤ (((35:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 35 (by norm_num) (65/128) 130 256 (2758179/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp223 : (((35:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2796757/16777216) :=
  rpow_hi 35 (by norm_num) (129/256) 129 256 (2796757/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp224 : (2719003/16777216) ≤ (((36:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 36 (by norm_num) (65/128) 130 256 (2719003/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp225 : (((36:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (344667/2097152) :=
  rpow_hi 36 (by norm_num) (129/256) 129 256 (344667/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp226 : (1340717/8388608) ≤ (((37:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 37 (by norm_num) (65/128) 130 256 (1340717/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp227 : (((37:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2719529/16777216) :=
  rpow_hi 37 (by norm_num) (129/256) 129 256 (2719529/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp228 : (2645365/16777216) ≤ (((38:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 38 (by norm_num) (65/128) 130 256 (2645365/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp229 : (((38:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2683227/16777216) :=
  rpow_hi 38 (by norm_num) (129/256) 129 256 (2683227/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp230 : (652675/4194304) ≤ (((39:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 39 (by norm_num) (65/128) 130 256 (652675/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp231 : (((39:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2648335/16777216) :=
  rpow_hi 39 (by norm_num) (129/256) 129 256 (2648335/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp232 : (1288675/8388608) ≤ (((40:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 40 (by norm_num) (65/128) 130 256 (1288675/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp233 : (((40:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2614763/16777216) :=
  rpow_hi 40 (by norm_num) (129/256) 129 256 (2614763/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp234 : (1272617/8388608) ≤ (((41:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 41 (by norm_num) (65/128) 130 256 (1272617/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp235 : (((41:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2582429/16777216) :=
  rpow_hi 41 (by norm_num) (129/256) 129 256 (2582429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp236 : (2514277/16777216) ≤ (((42:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 42 (by norm_num) (65/128) 130 256 (2514277/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp237 : (((42:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2551261/16777216) :=
  rpow_hi 42 (by norm_num) (129/256) 129 256 (2551261/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp238 : (2484413/16777216) ≤ (((43:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 43 (by norm_num) (65/128) 130 256 (2484413/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp239 : (((43:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2521189/16777216) :=
  rpow_hi 43 (by norm_num) (129/256) 129 256 (2521189/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp240 : (2455577/16777216) ≤ (((44:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 44 (by norm_num) (65/128) 130 256 (2455577/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp241 : (((44:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (1246075/8388608) :=
  rpow_hi 44 (by norm_num) (129/256) 129 256 (1246075/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt242 : ((6936882403/10000000000) ≤ Real.cos (1647/2048) ∧ Real.cos (1647/2048) ≤ (1734220601/2500000000)) ∧ ((3601376907/5000000000) ≤ Real.sin (1647/2048) ∧ Real.sin (1647/2048) ≤ (1440550763/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt243 : ((2920621253/10000000000) ≤ Real.cos (1305/1024) ∧ Real.cos (1305/1024) ≤ (1460310627/5000000000)) ∧ ((956399349/1000000000) ≤ Real.sin (1305/1024) ∧ Real.sin (1305/1024) ≤ (9563993491/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt244 : ((-375932503/10000000000) ≤ Real.cos (1647/1024) ∧ Real.cos (1647/1024) ≤ (-187966251/5000000000)) ∧ ((9992931239/10000000000) ≤ Real.sin (1647/1024) ∧ Real.sin (1647/1024) ≤ (249823281/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt245 : ((-2920706459/10000000000) ≤ Real.cos (239/128) ∧ Real.cos (239/128) ≤ (-1460353229/5000000000)) ∧ ((956396747/1000000000) ≤ Real.sin (239/128) ∧ Real.sin (239/128) ≤ (9563967471/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt246 : ((-2431354221/5000000000) ≤ Real.cos (4257/2048) ∧ Real.cos (4257/2048) ≤ (-4862708441/10000000000)) ∧ ((8738081403/10000000000) ≤ Real.sin (4257/2048) ∧ Real.sin (4257/2048) ≤ (2184520351/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt247 : ((-6338555013/10000000000) ≤ Real.cos (4623/2048) ∧ Real.cos (4623/2048) ≤ (-1584638753/2500000000)) ∧ ((61876119/80000000) ≤ Real.sin (4623/2048) ∧ Real.sin (4623/2048) ≤ (1933628719/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt248 : ((-7458442317/10000000000) ≤ Real.cos (4941/2048) ∧ Real.cos (4941/2048) ≤ (-1864610579/2500000000)) ∧ ((166530099/250000000) ≤ Real.sin (4941/2048) ∧ Real.sin (4941/2048) ≤ (6661203961/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt249 : ((-8296721123/10000000000) ≤ Real.cos (5221/2048) ∧ Real.cos (5221/2048) ≤ (-4148360561/5000000000)) ∧ ((348906879/625000000) ≤ Real.sin (5221/2048) ∧ Real.sin (5221/2048) ≤ (1116502013/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt250 : ((-8914750043/10000000000) ≤ Real.cos (5471/2048) ∧ Real.cos (5471/2048) ≤ (-4457375021/5000000000)) ∧ ((4530698807/10000000000) ≤ Real.sin (5471/2048) ∧ Real.sin (5471/2048) ≤ (566337351/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt251 : ((-9359481147/10000000000) ≤ Real.cos (5697/2048) ∧ Real.cos (5697/2048) ≤ (-4679740573/5000000000)) ∧ ((352137937/1000000000) ≤ Real.sin (5697/2048) ∧ Real.sin (5697/2048) ≤ (3521379371/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt252 : ((-9667028579/10000000000) ≤ Real.cos (369/128) ∧ Real.cos (369/128) ≤ (-4833514289/5000000000)) ∧ ((511803027/2000000000) ≤ Real.sin (369/128) ∧ Real.sin (369/128) ≤ (79969223/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt253 : ((-9862525001/10000000000) ≤ Real.cos (3047/1024) ∧ Real.cos (3047/1024) ≤ (-394501/400000)) ∧ ((413113227/2500000000) ≤ Real.sin (3047/1024) ∧ Real.sin (3047/1024) ≤ (1652452909/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt254 : ((-4983980863/5000000000) ≤ Real.cos (3135/1024) ∧ Real.cos (3135/1024) ≤ (-398718469/400000000)) ∧ ((199959221/2500000000) ≤ Real.sin (3135/1024) ∧ Real.sin (3135/1024) ≤ (159967377/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt255 : ((-1) ≤ Real.cos (3217/1024) ∧ Real.cos (3217/1024) ≤ (-9999999999/10000000000)) ∧ ((-8909/1000000000) ≤ Real.sin (3217/1024) ∧ Real.sin (3217/1024) ≤ (-89089/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt256 : ((-9971734951/10000000000) ≤ Real.cos (1647/512) ∧ Real.cos (1647/512) ≤ (-199434699/200000000)) ∧ ((-751333531/10000000000) ≤ Real.sin (1647/512) ∧ Real.sin (1647/512) ≤ (-75133353/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt257 : ((-1978862223/2000000000) ≤ Real.cos (1683/512) ∧ Real.cos (1683/512) ≤ (-4947155557/5000000000)) ∧ ((-1450037093/10000000000) ≤ Real.sin (1683/512) ∧ Real.sin (1683/512) ≤ (-362509273/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt258 : ((-9776282443/10000000000) ≤ Real.cos (1717/512) ∧ Real.cos (1717/512) ≤ (-4888141221/5000000000)) ∧ ((-525850597/2500000000) ≤ Real.sin (1717/512) ∧ Real.sin (1717/512) ≤ (-2103402387/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt259 : ((-4812908639/5000000000) ≤ Real.cos (1749/512) ∧ Real.cos (1749/512) ≤ (-9625817277/10000000000)) ∧ ((-54198309/200000000) ≤ Real.sin (1749/512) ∧ Real.sin (1749/512) ≤ (-2709915449/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt260 : ((-9447408083/10000000000) ≤ Real.cos (3559/1024) ∧ Real.cos (3559/1024) ≤ (-4723704041/5000000000)) ∧ ((-409772813/1250000000) ≤ Real.sin (3559/1024) ∧ Real.sin (3559/1024) ≤ (-3278182503/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt261 : ((-9246678693/10000000000) ≤ Real.cos (3617/1024) ∧ Real.cos (3617/1024) ≤ (-2311669673/2500000000)) ∧ ((-951936617/2500000000) ≤ Real.sin (3617/1024) ∧ Real.sin (3617/1024) ≤ (-3807746467/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt262 : ((-9028924877/10000000000) ≤ Real.cos (459/128) ∧ Real.cos (459/128) ≤ (-2257231219/2500000000)) ∧ ((-2149332197/5000000000) ≤ Real.sin (459/128) ∧ Real.sin (459/128) ≤ (-4298664393/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt263 : ((-2198610943/2500000000) ≤ Real.cos (3725/1024) ∧ Real.cos (3725/1024) ≤ (-8794443771/10000000000)) ∧ ((-4760016677/10000000000) ≤ Real.sin (3725/1024) ∧ Real.sin (3725/1024) ≤ (-1190004169/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt264 : ((-66789841/78125000) ≤ Real.cos (7551/2048) ∧ Real.cos (7551/2048) ≤ (-8549099647/10000000000)) ∧ ((-5187763991/10000000000) ≤ Real.sin (7551/2048) ∧ Real.sin (7551/2048) ≤ (-518776399/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt265 : ((-8293894757/10000000000) ≤ Real.cos (239/64) ∧ Real.cos (239/64) ≤ (-2073473689/2500000000)) ∧ ((-5586708313/10000000000) ≤ Real.sin (239/64) ∧ Real.sin (239/64) ≤ (-698338539/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt266 : ((-8031738763/10000000000) ≤ Real.cos (7741/2048) ∧ Real.cos (7741/2048) ≤ (-4015869381/5000000000)) ∧ ((-5957446807/10000000000) ≤ Real.sin (7741/2048) ∧ Real.sin (7741/2048) ≤ (-2978723403/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt267 : ((-7762266997/10000000000) ≤ Real.cos (7831/2048) ∧ Real.cos (7831/2048) ≤ (-1940566749/2500000000)) ∧ ((-6304538927/10000000000) ≤ Real.sin (7831/2048) ∧ Real.sin (7831/2048) ≤ (-3152269463/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt268 : ((-7490760647/10000000000) ≤ Real.cos (7917/2048) ∧ Real.cos (7917/2048) ≤ (-3745380323/5000000000)) ∧ ((-6624839993/10000000000) ≤ Real.sin (7917/2048) ∧ Real.sin (7917/2048) ≤ (-828104999/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt269 : ((-7212814973/10000000000) ≤ Real.cos (8001/2048) ∧ Real.cos (8001/2048) ≤ (-1803203743/2500000000)) ∧ ((-1385284089/2000000000) ≤ Real.sin (8001/2048) ∧ Real.sin (8001/2048) ≤ (-1731605111/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt270 : ((-1387363647/2000000000) ≤ Real.cos (8081/2048) ∧ Real.cos (8081/2048) ≤ (-3468409117/5000000000)) ∧ ((-1440563123/2000000000) ≤ Real.sin (8081/2048) ∧ Real.sin (8081/2048) ≤ (-3601407807/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt271 : ((-416095507/625000000) ≤ Real.cos (8159/2048) ∧ Real.cos (8159/2048) ≤ (-6657528111/10000000000)) ∧ ((-59693789/80000000) ≤ Real.sin (8159/2048) ∧ Real.sin (8159/2048) ≤ (-932715453/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt272 : ((-6376108227/10000000000) ≤ Real.cos (8235/2048) ∧ Real.cos (8235/2048) ≤ (-3188054113/5000000000)) ∧ ((-770358643/1000000000) ≤ Real.sin (8235/2048) ∧ Real.sin (8235/2048) ≤ (-7703586429/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt273 : ((-762190693/1250000000) ≤ Real.cos (2077/512) ∧ Real.cos (2077/512) ≤ (-6097525543/10000000000)) ∧ ((-1585183677/2000000000) ≤ Real.sin (2077/512) ∧ Real.sin (2077/512) ≤ (-495369899/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt274 : ((-5819141247/10000000000) ≤ Real.cos (8379/2048) ∧ Real.cos (8379/2048) ≤ (-2909570623/5000000000)) ∧ ((-1016562799/1250000000) ≤ Real.sin (8379/2048) ∧ Real.sin (8379/2048) ≤ (-8132502391/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt275 : ((-1108379053/2000000000) ≤ Real.cos (33/8) ∧ Real.cos (33/8) ≤ (-173184227/312500000)) ∧ ((-4161952573/5000000000) ≤ Real.sin (33/8) ∧ Real.sin (33/8) ≤ (-1664781029/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt276 : ((-5270813323/10000000000) ≤ Real.cos (4257/1024) ∧ Real.cos (4257/1024) ≤ (-2635406661/5000000000)) ∧ ((-8498148441/10000000000) ≤ Real.sin (4257/1024) ∧ Real.sin (4257/1024) ≤ (-212453711/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt277 : ((-998851569/2000000000) ≤ Real.cos (2145/512) ∧ Real.cos (2145/512) ≤ (-1248564461/2500000000)) ∧ ((-541472921/625000000) ≤ Real.sin (2145/512) ∧ Real.sin (2145/512) ≤ (-1732713347/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt278 : ((-2362715433/5000000000) ≤ Real.cos (8643/2048) ∧ Real.cos (8643/2048) ≤ (-945086173/2000000000)) ∧ ((-8813075691/10000000000) ≤ Real.sin (8643/2048) ∧ Real.sin (8643/2048) ≤ (-881307569/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt279 : ((-4456504303/10000000000) ≤ Real.cos (8705/2048) ∧ Real.cos (8705/2048) ≤ (-2228252151/5000000000)) ∧ ((-8952070677/10000000000) ≤ Real.sin (8705/2048) ∧ Real.sin (8705/2048) ≤ (-2238017669/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt280 : ((-524045217/1250000000) ≤ Real.cos (8765/2048) ∧ Real.cos (8765/2048) ≤ (-838472347/2000000000)) ∧ ((-9078772113/10000000000) ≤ Real.sin (8765/2048) ∧ Real.sin (8765/2048) ≤ (-567423257/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt281 : ((-983400333/2500000000) ≤ Real.cos (8823/2048) ∧ Real.cos (8823/2048) ≤ (-3933601331/10000000000)) ∧ ((-9193844711/10000000000) ≤ Real.sin (8823/2048) ∧ Real.sin (8823/2048) ≤ (-919384471/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt282 : ((-458960779/1250000000) ≤ Real.cos (8881/2048) ∧ Real.cos (8881/2048) ≤ (-3671686231/10000000000)) ∧ ((-930154397/1000000000) ≤ Real.sin (8881/2048) ∧ Real.sin (8881/2048) ≤ (-9301543969/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt283 : ((-3416006293/10000000000) ≤ Real.cos (8937/2048) ∧ Real.cos (8937/2048) ≤ (-854001573/2500000000)) ∧ ((-4699226027/5000000000) ≤ Real.sin (8937/2048) ∧ Real.sin (8937/2048) ≤ (-9398452053/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt284 : ((-5067259/16000000) ≤ Real.cos (8991/2048) ∧ Real.cos (8991/2048) ≤ (-1583518437/5000000000)) ∧ ((-37940981/40000000) ≤ Real.sin (8991/2048) ∧ Real.sin (8991/2048) ≤ (-9485245249/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt285 : ((-291586577/1000000000) ≤ Real.cos (9045/2048) ∧ Real.cos (9045/2048) ≤ (-2915865769/10000000000)) ∧ ((-9565444413/10000000000) ≤ Real.sin (9045/2048) ∧ Real.sin (9045/2048) ≤ (-2391361103/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt286 : ((-1336039699/5000000000) ≤ Real.cos (9097/2048) ∧ Real.cos (9097/2048) ≤ (-2672079397/10000000000)) ∧ ((-1927277787/2000000000) ≤ Real.sin (9097/2048) ∧ Real.sin (9097/2048) ≤ (-4818194467/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt287 : ((-1215653529/5000000000) ≤ Real.cos (2287/512) ∧ Real.cos (2287/512) ≤ (-2431307057/10000000000)) ∧ ((-9699935361/10000000000) ≤ Real.sin (2287/512) ∧ Real.sin (2287/512) ≤ (-15156149/15625000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt288 : ((-438758241/2000000000) ≤ Real.cos (4599/1024) ∧ Real.cos (4599/1024) ≤ (-548447801/2500000000)) ∧ ((-2439099221/2500000000) ≤ Real.sin (4599/1024) ∧ Real.sin (4599/1024) ≤ (-9756396883/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt289 : ((-1959756177/10000000000) ≤ Real.cos (9247/2048) ∧ Real.cos (9247/2048) ≤ (-122484761/625000000)) ∧ ((-1225760961/1250000000) ≤ Real.sin (9247/2048) ∧ Real.sin (9247/2048) ≤ (-9806087687/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt290 : ((-2161761/12500000) ≤ Real.cos (9295/2048) ∧ Real.cos (9295/2048) ≤ (-1729408799/10000000000)) ∧ ((-9849322069/10000000000) ≤ Real.sin (9295/2048) ∧ Real.sin (9295/2048) ≤ (-2462330517/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt291 : ((-751469501/5000000000) ≤ Real.cos (4671/1024) ∧ Real.cos (4671/1024) ≤ (-1502939001/10000000000)) ∧ ((-79091309/80000000) ≤ Real.sin (4671/1024) ∧ Real.sin (4671/1024) ≤ (-1235801703/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt292 : ((-1280520459/10000000000) ≤ Real.cos (2347/512) ∧ Real.cos (2347/512) ≤ (-640260229/5000000000)) ∧ ((-4958837247/5000000000) ≤ Real.sin (2347/512) ∧ Real.sin (2347/512) ≤ (-9917674493/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp293 : (2941827/4194304) ≤ (((2:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (131/256) 131 256 (2941827/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp294 : (((2:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (11799217/16777216) :=
  rpow_hi 2 (by norm_num) (65/128) 130 256 (11799217/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp295 : (4781211/8388608) ≤ (((3:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (131/256) 131 256 (4781211/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp296 : (((3:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (300111/524288) :=
  rpow_hi 3 (by norm_num) (65/128) 130 256 (300111/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp297 : (2063357/4194304) ≤ (((4:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (131/256) 131 256 (2063357/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp298 : (((4:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (8298249/16777216) :=
  rpow_hi 4 (by norm_num) (65/128) 130 256 (8298249/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp299 : (1840703/4194304) ≤ (((5:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (131/256) 131 256 (1840703/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp300 : (((5:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1852313/4194304) :=
  rpow_hi 5 (by norm_num) (65/128) 130 256 (1852313/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp301 : (6706951/16777216) ≤ (((6:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (131/256) 131 256 (6706951/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp302 : (((6:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (6754063/16777216) :=
  rpow_hi 6 (by norm_num) (65/128) 130 256 (6754063/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp303 : (6198223/16777216) ≤ (((7:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (131/256) 131 256 (6198223/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp304 : (((7:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3122761/8388608) :=
  rpow_hi 7 (by norm_num) (65/128) 130 256 (3122761/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp305 : (5788841/16777216) ≤ (((8:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (131/256) 131 256 (5788841/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp306 : (((8:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (5836059/16777216) :=
  rpow_hi 8 (by norm_num) (65/128) 130 256 (5836059/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp307 : (1362561/4194304) ≤ (((9:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (131/256) 131 256 (1362561/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp308 : (((9:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (5497229/16777216) :=
  rpow_hi 9 (by norm_num) (65/128) 130 256 (5497229/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp309 : (5164175/16777216) ≤ (((10:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (131/256) 131 256 (5164175/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp310 : (((10:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2605419/8388608) :=
  rpow_hi 10 (by norm_num) (65/128) 130 256 (2605419/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp311 : (4918351/16777216) ≤ (((11:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (131/256) 131 256 (4918351/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp312 : (((11:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4964641/16777216) :=
  rpow_hi 11 (by norm_num) (65/128) 130 256 (4964641/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp313 : (4704163/16777216) ≤ (((12:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (131/256) 131 256 (4704163/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp314 : (((12:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1187513/4194304) :=
  rpow_hi 12 (by norm_num) (65/128) 130 256 (1187513/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp315 : (282211/1048576) ≤ (((13:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (131/256) 131 256 (282211/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp316 : (((13:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2280425/8388608) :=
  rpow_hi 13 (by norm_num) (65/128) 130 256 (2280425/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp317 : (1086837/4194304) ≤ (((14:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 14 (by norm_num) (131/256) 131 256 (1086837/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp318 : (((14:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4392401/16777216) :=
  rpow_hi 14 (by norm_num) (65/128) 130 256 (4392401/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp319 : (4196543/16777216) ≤ (((15:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 15 (by norm_num) (131/256) 131 256 (4196543/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp320 : (((15:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (530147/2097152) :=
  rpow_hi 15 (by norm_num) (65/128) 130 256 (530147/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp321 : (4060213/16777216) ≤ (((16:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 16 (by norm_num) (131/256) 131 256 (4060213/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp322 : (((16:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4104431/16777216) :=
  rpow_hi 16 (by norm_num) (65/128) 130 256 (4104431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp323 : (984047/4194304) ≤ (((17:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 17 (by norm_num) (131/256) 131 256 (984047/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp324 : (((17:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1989999/8388608) :=
  rpow_hi 17 (by norm_num) (65/128) 130 256 (1989999/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp325 : (1911363/8388608) ≤ (((18:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 18 (by norm_num) (131/256) 131 256 (1911363/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp326 : (((18:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (483267/2097152) :=
  rpow_hi 18 (by norm_num) (65/128) 130 256 (483267/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp327 : (3718411/16777216) ≤ (((19:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 19 (by norm_num) (131/256) 131 256 (3718411/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp328 : (((19:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3761431/16777216) :=
  rpow_hi 19 (by norm_num) (65/128) 130 256 (3761431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp329 : (3622081/16777216) ≤ (((20:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 20 (by norm_num) (131/256) 131 256 (3622081/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp330 : (((20:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3664721/16777216) :=
  rpow_hi 20 (by norm_num) (65/128) 130 256 (3664721/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp331 : (3532769/16777216) ≤ (((21:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 21 (by norm_num) (131/256) 131 256 (3532769/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp332 : (((21:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1787519/8388608) :=
  rpow_hi 21 (by norm_num) (65/128) 130 256 (1787519/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp333 : (3449663/16777216) ≤ (((22:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 22 (by norm_num) (131/256) 131 256 (3449663/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp334 : (((22:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1745787/8388608) :=
  rpow_hi 22 (by norm_num) (65/128) 130 256 (1745787/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp335 : (210755/1048576) ≤ (((23:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 23 (by norm_num) (131/256) 131 256 (210755/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp336 : (((23:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3413641/16777216) :=
  rpow_hi 23 (by norm_num) (65/128) 130 256 (3413641/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp337 : (3299435/16777216) ≤ (((24:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 24 (by norm_num) (131/256) 131 256 (3299435/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp338 : (((24:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (208791/1048576) :=
  rpow_hi 24 (by norm_num) (65/128) 130 256 (208791/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp339 : (3231227/16777216) ≤ (((25:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 25 (by norm_num) (131/256) 131 256 (3231227/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp340 : (((25:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3272117/16777216) :=
  rpow_hi 25 (by norm_num) (65/128) 130 256 (3272117/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp341 : (3167023/16777216) ≤ (((26:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 26 (by norm_num) (131/256) 131 256 (3167023/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp342 : (((26:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (400949/2097152) :=
  rpow_hi 26 (by norm_num) (65/128) 130 256 (400949/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp343 : (1553223/8388608) ≤ (((27:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 27 (by norm_num) (131/256) 131 256 (1553223/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp344 : (((27:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (196669/1048576) :=
  rpow_hi 27 (by norm_num) (65/128) 130 256 (196669/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp345 : (1524585/8388608) ≤ (((28:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 28 (by norm_num) (131/256) 131 256 (1524585/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp346 : (((28:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (772281/4194304) :=
  rpow_hi 28 (by norm_num) (65/128) 130 256 (772281/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp347 : (2994905/16777216) ≤ (((29:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 29 (by norm_num) (131/256) 131 256 (2994905/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp348 : (((29:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (758641/4194304) :=
  rpow_hi 29 (by norm_num) (65/128) 130 256 (758641/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp349 : (2943397/16777216) ≤ (((30:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 30 (by norm_num) (131/256) 131 256 (2943397/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp350 : (((30:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2982769/16777216) :=
  rpow_hi 30 (by norm_num) (65/128) 130 256 (2982769/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp351 : (1447211/8388608) ≤ (((31:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 31 (by norm_num) (131/256) 131 256 (1447211/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp352 : (((31:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1466757/8388608) :=
  rpow_hi 31 (by norm_num) (65/128) 130 256 (1466757/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp353 : (2847777/16777216) ≤ (((32:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 32 (by norm_num) (131/256) 131 256 (2847777/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp354 : (((32:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1443299/8388608) :=
  rpow_hi 32 (by norm_num) (65/128) 130 256 (1443299/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp355 : (1401643/8388608) ≤ (((33:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 33 (by norm_num) (131/256) 131 256 (1401643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp356 : (((33:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1420921/8388608) :=
  rpow_hi 33 (by norm_num) (65/128) 130 256 (1420921/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp357 : (690197/4194304) ≤ (((34:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 34 (by norm_num) (131/256) 131 256 (690197/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp358 : (((34:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2799085/16777216) :=
  rpow_hi 34 (by norm_num) (65/128) 130 256 (2799085/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp359 : (1360069/8388608) ≤ (((35:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 35 (by norm_num) (131/256) 131 256 (1360069/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp360 : (((35:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (344773/2097152) :=
  rpow_hi 35 (by norm_num) (65/128) 130 256 (344773/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp361 : (2681207/16777216) ≤ (((36:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 36 (by norm_num) (131/256) 131 256 (2681207/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp362 : (((36:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (84969/524288) :=
  rpow_hi 36 (by norm_num) (65/128) 130 256 (84969/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp363 : (2643877/16777216) ≤ (((37:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 37 (by norm_num) (131/256) 131 256 (2643877/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp364 : (((37:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2681439/16777216) :=
  rpow_hi 37 (by norm_num) (65/128) 130 256 (2681439/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp365 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (33/64) 132 256 (5867745/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp366 : (((2:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (11767313/16777216) :=
  rpow_hi 2 (by norm_num) (131/256) 131 256 (11767313/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp367 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (33/64) 132 256 (9521473/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp368 : (((3:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (9562427/16777216) :=
  rpow_hi 3 (by norm_num) (131/256) 131 256 (9562427/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp369 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (33/64) 132 256 (8208855/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp370 : (((4:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (8253433/16777216) :=
  rpow_hi 4 (by norm_num) (131/256) 131 256 (8253433/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp371 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (33/64) 132 256 (1829167/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp372 : (((5:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (7362817/16777216) :=
  rpow_hi 5 (by norm_num) (131/256) 131 256 (7362817/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp373 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (33/64) 132 256 (6660173/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp374 : (((6:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1676739/4194304) :=
  rpow_hi 6 (by norm_num) (131/256) 131 256 (1676739/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp375 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (33/64) 132 256 (768911/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp376 : (((7:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1549557/4194304) :=
  rpow_hi 7 (by norm_num) (131/256) 131 256 (1549557/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp377 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (33/64) 132 256 (2871005/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp378 : (((8:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (2894423/8388608) :=
  rpow_hi 8 (by norm_num) (131/256) 131 256 (2894423/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp379 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (33/64) 132 256 (5403665/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp380 : (((9:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (5450249/16777216) :=
  rpow_hi 9 (by norm_num) (131/256) 131 256 (5450249/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp381 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (33/64) 132 256 (2558967/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp382 : (((10:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1291045/4194304) :=
  rpow_hi 10 (by norm_num) (131/256) 131 256 (1291045/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp383 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (33/64) 132 256 (4872497/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp384 : (((11:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1229589/4194304) :=
  rpow_hi 11 (by norm_num) (131/256) 131 256 (1229589/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp385 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (33/64) 132 256 (2329361/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp386 : (((12:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (588021/2097152) :=
  rpow_hi 12 (by norm_num) (131/256) 131 256 (588021/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp387 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (33/64) 132 256 (4470361/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp388 : (((13:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (4515381/16777216) :=
  rpow_hi 13 (by norm_num) (131/256) 131 256 (4515381/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp389 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (33/64) 132 256 (4302763/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp390 : (((14:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (4347353/16777216) :=
  rpow_hi 14 (by norm_num) (131/256) 131 256 (4347353/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp391 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (33/64) 132 256 (4152385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp392 : (((15:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1049137/4194304) :=
  rpow_hi 15 (by norm_num) (131/256) 131 256 (1049137/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp393 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 16 (by norm_num) (33/64) 132 256 (4016477/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp394 : (((16:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (2030109/8388608) :=
  rpow_hi 16 (by norm_num) (131/256) 131 256 (2030109/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp395 : (3892865/16777216) ≤ (((17:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 17 (by norm_num) (33/64) 132 256 (3892865/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp396 : (((17:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (3936193/16777216) :=
  rpow_hi 17 (by norm_num) (131/256) 131 256 (3936193/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp397 : (118119/524288) ≤ (((18:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 18 (by norm_num) (33/64) 132 256 (118119/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp398 : (((18:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (3822731/16777216) :=
  rpow_hi 18 (by norm_num) (131/256) 131 256 (3822731/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp399 : (229743/1048576) ≤ (((19:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 19 (by norm_num) (33/64) 132 256 (229743/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp400 : (((19:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (232401/1048576) :=
  rpow_hi 19 (by norm_num) (131/256) 131 256 (232401/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp401 : (1789971/8388608) ≤ (((20:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 20 (by norm_num) (33/64) 132 256 (1789971/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp402 : (((20:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1811043/8388608) :=
  rpow_hi 20 (by norm_num) (131/256) 131 256 (1811043/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp403 : (3491003/16777216) ≤ (((21:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 21 (by norm_num) (33/64) 132 256 (3491003/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp404 : (((21:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1766387/8388608) :=
  rpow_hi 21 (by norm_num) (131/256) 131 256 (1766387/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp405 : (3408261/16777216) ≤ (((22:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 22 (by norm_num) (33/64) 132 256 (3408261/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp406 : (((22:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (862417/4194304) :=
  rpow_hi 22 (by norm_num) (131/256) 131 256 (862417/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp407 : (3331031/16777216) ≤ (((23:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 23 (by norm_num) (33/64) 132 256 (3331031/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp408 : (((23:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (3372085/16777216) :=
  rpow_hi 23 (by norm_num) (131/256) 131 256 (3372085/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp409 : (407341/2097152) ≤ (((24:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 24 (by norm_num) (33/64) 132 256 (407341/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp410 : (((24:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (206215/1048576) :=
  rpow_hi 24 (by norm_num) (131/256) 131 256 (206215/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp411 : (3190853/16777216) ≤ (((25:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 25 (by norm_num) (33/64) 132 256 (3190853/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp412 : (((25:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (6311/32768) :=
  rpow_hi 25 (by norm_num) (131/256) 131 256 (6311/32768) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp413 : (3126971/16777216) ≤ (((26:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 26 (by norm_num) (33/64) 132 256 (3126971/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp414 : (((26:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (791757/4194304) :=
  rpow_hi 26 (by norm_num) (131/256) 131 256 (791757/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp415 : (3066709/16777216) ≤ (((27:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 27 (by norm_num) (33/64) 132 256 (3066709/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp416 : (((27:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (3106451/16777216) :=
  rpow_hi 27 (by norm_num) (131/256) 131 256 (3106451/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp417 : (1504869/8388608) ≤ (((28:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 28 (by norm_num) (33/64) 132 256 (1504869/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp418 : (((28:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (3049175/16777216) :=
  rpow_hi 28 (by norm_num) (131/256) 131 256 (3049175/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp419 : (2955769/16777216) ≤ (((29:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 29 (by norm_num) (33/64) 132 256 (2955769/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp420 : (((29:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1497455/8388608) :=
  rpow_hi 29 (by norm_num) (131/256) 131 256 (1497455/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp421 : (1452275/8388608) ≤ (((30:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 30 (by norm_num) (33/64) 132 256 (1452275/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp422 : (((30:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1471701/8388608) :=
  rpow_hi 30 (by norm_num) (131/256) 131 256 (1471701/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp423 : (1304021/8388608) ≤ (((38:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 38 (by norm_num) (131/256) 131 256 (1304021/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp424 : (((38:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1322685/8388608) :=
  rpow_hi 38 (by norm_num) (65/128) 130 256 (1322685/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp425 : (2855855/16777216) ≤ (((31:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 31 (by norm_num) (33/64) 132 256 (2855855/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp426 : (((31:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (2894427/16777216) :=
  rpow_hi 31 (by norm_num) (131/256) 131 256 (2894427/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (129/256)) (h3 : (369/320) ≤ t) (h4 : t ≤ (741/640)) : ZC σ t := by
  refine ⟨53, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (369/320) ≤ t ∧ t ≤ (741/640) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-127/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11831203/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (837841/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (841519/1048576) := imul_nn (837841/1048576) (841519/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (205/256) (1839/1048576) (by norm_num) hx2
  have hc2 : (1737214833/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (871756401/1250000000) := cos_encl2 _ (205/256) (isub (1737214833/2500000000) (871756401/1250000000) (imul_nn (1740362479/2500000000) (435091289/625000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-1573823/1250000000) (1573823/1250000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (179169541/250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (17978027/25000000) := sin_encl2 _ (205/256) (iadd (179169541/250000000) (17978027/25000000) (imul_nn (7178990699/10000000000) (7179001741/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-12209059/10000000000) (12209059/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2450149219/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (986280013/2000000000) := imul_nn (2450149219/5000000000) (986280013/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (1010795217/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (5084955121/10000000000) := imul_nn (1010795217/2000000000) (5084955121/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (7450149219/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (2986280013/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1010795217/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (5084955121/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (602803/1048576) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1328375/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1334025/1048576) := imul_nn (1328375/1048576) (1334025/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (325/256) (2825/1048576) (by norm_num) hx3
  have hc3 : (588309351/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2993013353/10000000000) := cos_encl2 _ (325/256) (isub (588309351/2000000000) (2993013353/10000000000) (imul_nn (2967274669/10000000000) (2967285439/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-12863957/5000000000) (12863957/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9541589779/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (597350809/625000000) := sin_encl2 _ (325/256) (iadd (9541589779/10000000000) (597350809/625000000) (imul_nn (298424501/312500000) (9549618691/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-7994253/10000000000) (7994253/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1691029747/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (172801757/1000000000) := imul_nn (1691029747/10000000000) (172801757/1000000000) hp3 hc3 (by norm_num)
  have hi3 : (2742623779/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5518092017/10000000000) := imul_nn (2742623779/5000000000) (5518092017/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (3318265637/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (3331883527/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (10539223643/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (5301523569/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (4171651/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (838111/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (841761/524288) := imul_nn (838111/524288) (841761/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3281/2048) (1825/524288) (by norm_num) hx4
  have hc4 : (-21705361/625000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-55539931/2000000000) := cos_encl2 _ (3281/2048) (isub (-21705361/625000000) (-55539931/2000000000) (imul_py (-312493663/10000000000) (-39061471/1250000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-34792113/10000000000) (34792113/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4996983937/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2499050989/2500000000) := sin_encl2 _ (3281/2048) (iadd (4996983937/5000000000) (2499050989/2500000000) (imul_nn (9995055637/10000000000) (9995116193/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_nx (-1087763/10000000000) (1087763/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-17364293/1000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-69049957/5000000000) := imul_px (-17364293/1000000000) (-69049957/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (2484997873/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (499810317/1000000000) := imul_nn (2484997873/5000000000) (499810317/1000000000) hp4 hs4 (by norm_num)
  have hS4 : (3283537051/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (16521317721/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (15509219389/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3900287577/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3727987/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (973017/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (977191/524288) := imul_nn (973017/524288) (977191/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3809/2048) (2087/524288) (by norm_num) hx5
  have hc5 : (-2888734967/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2812402759/10000000000) := cos_encl2 _ (3809/2048) (isub (-2888734967/10000000000) (-2812402759/10000000000) (imul_py (-712645039/2500000000) (-285055757/1000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-38154811/10000000000) (38154811/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9573679583/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9596449773/10000000000) := sin_encl2 _ (3809/2048) (iadd (9573679583/10000000000) (9596449773/10000000000) (imul_nn (9585026707/10000000000) (9585102649/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-2836781/2500000000) (2836781/2500000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-1291882053/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1249861827/10000000000) := imul_px (-1291882053/10000000000) (-1249861827/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (425464547/1000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (536458059/1250000000) := imul_nn (425464547/1000000000) (536458059/1250000000) hp5 hs5 (by norm_num)
  have hS5 : (7562901601/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (7635727947/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (19763864859/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (994640739/500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (850187/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (1083233/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1087647/524288) := imul_nn (1083233/524288) (1087647/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (265/128) (2207/524288) (by norm_num) hx6
  have hc6 : (-2413480303/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-950602929/2000000000) := cos_encl2 _ (265/128) (isub (-2413480303/5000000000) (-950602929/2000000000) (imul_py (-2395004423/5000000000) (-957993281/2000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-461897/125000000) (461897/125000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4378951387/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (2199576953/2500000000) := sin_encl2 _ (265/128) (iadd (4378951387/5000000000) (2199576953/2500000000) (imul_nn (1755613281/2000000000) (8778144181/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-20163631/10000000000) (20163631/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1970599063/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-481718929/2500000000) := imul_px (-1970599063/10000000000) (-481718929/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (3550460379/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3591895303/10000000000) := imul_nn (3550460379/10000000000) (3591895303/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (13155204139/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (6672290089/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (11657162619/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (23484710083/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6293171/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (588219/262144) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (590661/262144) := imul_nn (588219/262144) (590661/262144) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4605/2048) (1221/262144) (by norm_num) hx7
  have hc7 : (-252264617/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-6233980429/10000000000) := cos_encl2 _ (4605/2048) (isub (-252264617/400000000) (-6233980429/10000000000) (imul_py (-195947873/312500000) (-3135131959/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-36283489/10000000000) (36283489/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (7760635269/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (781913099/1000000000) := sin_encl2 _ (4605/2048) (iadd (7760635269/10000000000) (781913099/1000000000) (imul_nn (7789840879/10000000000) (389496269/500000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-2920561/1000000000) (2920561/1000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-2383677477/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-233837991/1000000000) := imul_px (-2383677477/10000000000) (-233837991/1000000000) hp7 hc7 (by norm_num)
  have hi7 : (2911031533/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2955354841/10000000000) := imul_nn (2911031533/10000000000) (2955354841/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (5385763331/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2751550067/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (26225356771/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (6610016231/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5883653/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (1257167/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1262385/524288) := imul_nn (1257167/524288) (1262385/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4921/2048) (2609/524288) (by norm_num) hx8
  have hc8 : (-3713272861/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1471887303/2000000000) := cos_encl2 _ (4921/2048) (isub (-3713272861/5000000000) (-1471887303/2000000000) (imul_py (-924129611/1250000000) (-7392945349/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-16754417/5000000000) (16754417/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (6696848383/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (6770511293/10000000000) := sin_encl2 _ (4921/2048) (iadd (6696848383/10000000000) (6770511293/10000000000) (imul_nn (134672763/200000000) (3366860763/5000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-36789767/10000000000) (36789767/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2625681483/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-516180643/2000000000) := imul_px (-2625681483/10000000000) (-516180643/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (469707633/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (149608637/625000000) := imul_nn (469707633/2000000000) (149608637/625000000) hp8 hs8 (by norm_num)
  have hS8 : (8145845179/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (8425297053/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (3571736867/1250000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (7208450779/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5544609/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (1328375/524288) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1334025/524288) := imul_nn (1328375/524288) (1334025/524288) hT hL9 (by norm_num)
  have hd9 := dtrig _ (325/128) (2825/524288) (by norm_num) hx9
  have hc9 : (-8269580251/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4104193497/5000000000) := cos_encl2 _ (325/128) (isub (-8269580251/10000000000) (-4104193497/5000000000) (imul_py (-329561737/400000000) (-411946191/500000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-15268413/5000000000) (15268413/5000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (2811406259/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (2855841503/5000000000) := sin_encl2 _ (325/128) (iadd (2811406259/5000000000) (2855841503/5000000000) (imul_nn (2833603313/5000000000) (2833644449/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-11098527/2500000000) (11098527/2500000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-551305613/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2712744259/10000000000) := imul_px (-551305613/2000000000) (-2712744259/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (1858252101/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (475973811/2500000000) := imul_nn (1858252101/10000000000) (475973811/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (2694658557/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2856276397/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (30432147037/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (768442459/250000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2628957/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (2784145/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2795631/1048576) := imul_nn (2784145/1048576) (2795631/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5449/2048) (5743/1048576) (by norm_num) hx10
  have hc10 : (-4445452241/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-1105012071/1250000000) := cos_encl2 _ (5449/2048) (isub (-4445452241/5000000000) (-1105012071/1250000000) (imul_py (-8865567011/10000000000) (-8865434039/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-25337471/10000000000) (25337471/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (2288786903/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2337377879/5000000000) := sin_encl2 _ (5449/2048) (iadd (2288786903/5000000000) (2337377879/5000000000) (imul_nn (578266261/1250000000) (1156549869/2500000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-24278141/5000000000) (24278141/5000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2811552169/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-1385225877/5000000000) := imul_px (-2811552169/10000000000) (-1385225877/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (1434593761/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1478288257/10000000000) := imul_nn (1434593761/10000000000) (1478288257/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (515552989/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (36776263/125000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (15933370399/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (32215986617/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2505679/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (362375/131072) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (363897/131072) := imul_nn (362375/131072) (363897/131072) hT hL11 (by norm_num)
  have hd11 := dtrig _ (2837/1024) (761/131072) (by norm_num) hx11
  have hc11 : (-934039901/1000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-185962679/200000000) := cos_encl2 _ (2837/1024) (isub (-934039901/1000000000) (-185962679/200000000) (imul_py (-4659672509/5000000000) (-4659593971/5000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-2631749/1250000000) (2631749/1250000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (893024377/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (3680374291/10000000000) := sin_encl2 _ (2837/1024) (iadd (893024377/2500000000) (3680374291/10000000000) (imul_nn (3626205339/10000000000) (181313323/500000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-54107831/10000000000) (54107831/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-704059351/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-555470919/2000000000) := imul_px (-704059351/2500000000) (-555470919/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (66686643/625000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (22193501/200000000) := imul_nn (66686643/625000000) (22193501/200000000) hp11 hs11 (by norm_num)
  have hS11 : (-238472459/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (32949289/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (16466863543/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (33325661667/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4796379/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (751077/262144) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (754203/262144) := imul_nn (751077/262144) (754203/262144) hT hL12 (by norm_num)
  have hd12 := dtrig _ (735/256) (1563/262144) (by norm_num) hx12
  have hc12 : (-9652309219/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9620273557/10000000000) := cos_encl2 _ (735/256) (isub (-9652309219/10000000000) (-9620273557/10000000000) (imul_py (-1204547129/1250000000) (-602262859/625000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-15932187/10000000000) (15932187/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (1307309581/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1364788993/5000000000) := sin_encl2 _ (735/256) (iadd (1307309581/5000000000) (1364788993/5000000000) (imul_nn (106882993/400000000) (2672122323/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-57455663/10000000000) (57455663/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2786383339/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1375153007/5000000000) := imul_px (-2786383339/10000000000) (-1375153007/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (747484233/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (787961767/10000000000) := imul_nn (747484233/10000000000) (787961767/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-1512427899/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-2585559569/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (33681211319/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (17056811717/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4606771/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (775345/262144) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (778575/262144) := imul_nn (775345/262144) (778575/262144) hT hL13 (by norm_num)
  have hd13 := dtrig _ (3035/1024) (1615/262144) (by norm_num) hx13
  have hc13 : (-2463343803/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-983140513/1000000000) := cos_encl2 _ (3035/1024) (isub (-2463343803/2500000000) (-983140513/1000000000) (imul_py (-2460620891/2500000000) (-4921148389/5000000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-85091/78125000) (85091/78125000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (1707242769/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (1828550209/10000000000) := sin_encl2 _ (3035/1024) (iadd (1707242769/10000000000) (1828550209/10000000000) (imul_nn (1767879713/10000000000) (353582653/2000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-3789809/625000000) (3789809/625000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-170802253/625000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-674888969/2500000000) := imul_px (-170802253/625000000) (-674888969/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (7324737/156250000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (126787213/2500000000) := imul_nn (7324737/156250000) (126787213/2500000000) hp13 hs13 (by norm_num)
  have hS13 : (-2878845923/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1057023089/2000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (34149994487/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (17310386143/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4437911/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14 : (398865/131072) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (400495/131072) := imul_nn (398865/131072) (400495/131072) hT hL14 (by norm_num)
  have hd14 := dtrig _ (6245/2048) (815/131072) (by norm_num) hx14
  have hc14 : (-9963185231/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9951533621/10000000000) := cos_encl2 _ (6245/2048) (isub (-9963185231/10000000000) (-9951533621/10000000000) (imul_py (-9957455673/10000000000) (-9957263179/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_px (-2864779/5000000000) (2864779/5000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (17190413/200000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (983368519/10000000000) := sin_encl2 _ (6245/2048) (iadd (17190413/200000000) (983368519/10000000000) (imul_nn (921435677/10000000000) (230363373/2500000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-61915027/10000000000) (61915027/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-2662774693/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-526476151/2000000000) := imul_px (-2662774693/10000000000) (-526476151/2000000000) hp14 hc14 (by norm_num)
  have hi14 : (45472099/2000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (131408217/5000000000) := imul_nn (45472099/2000000000) (131408217/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-8420466539/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-39587481/50000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (17188677491/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (436044859/125000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (2143137/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4331861/16777216) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15 : (3274071/1048576) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (3287721/1048576) := imul_nn (3274071/1048576) (3287721/1048576) hT hL15 (by norm_num)
  have hd15 := dtrig _ (801/256) (6825/1048576) (by norm_num) hx15
  have hc15 : (-10000021001/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-2499539441/2500000000) := cos_encl2 _ (801/256) (isub (-10000021001/10000000000) (-2499539441/2500000000) (imul_py (-9999195287/10000000000) (-4999491739/5000000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-412857/5000000000) (412857/5000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (61774909/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (47985917/2500000000) := sin_encl2 _ (801/256) (iadd (61774909/10000000000) (47985917/2500000000) (imul_nn (15857243/1250000000) (126860633/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_nx (-13016607/2000000000) (13016607/2000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-322749473/1250000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-2554347733/10000000000) := imul_px (-322749473/1250000000) (-2554347733/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (15782367/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (49559671/10000000000) := imul_nn (15782367/10000000000) (49559671/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (-11002462323/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-10471843933/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (34393137349/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (34933148391/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4149121/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2097153/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16 : (1676195/524288) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (1683037/524288) := imul_nn (1676195/524288) (1683037/524288) hT hL16 (by norm_num)
  have hd16 := dtrig _ (6561/2048) (3421/524288) (by norm_num) hx16
  have hc16 : (-199696353/200000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-9976516623/10000000000) := cos_encl2 _ (6561/2048) (isub (-199696353/200000000) (-9976516623/10000000000) (imul_py (-9980773373/10000000000) (-99805609/100000000) pt42.1 hd16.1 (by norm_num)) (imul_nx (-4044277/10000000000) (4044277/10000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-684933687/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-110934121/2000000000) := sin_encl2 _ (6561/2048) (iadd (-684933687/10000000000) (-110934121/2000000000) (imul_py (-77476093/1250000000) (-154948887/2500000000) pt42.2 hd16.1 (by norm_num)) (imul_nx (-65124943/10000000000) (65124943/10000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-2496205603/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-154203827/625000000) := imul_px (-2496205603/10000000000) (-154203827/625000000) hp16 hc16 (by norm_num)
  have hi16 : (-5351047/312500000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-68586929/5000000000) := imul_px (-5351047/312500000) (-68586929/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (-6749333963/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-2587821033/2000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (6844380769/2000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (34795974533/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (4024285/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (4069075/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17 : (3425749/1048576) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (3440171/1048576) := imul_nn (3425749/1048576) (3440171/1048576) hT hL17 (by norm_num)
  have hd17 := dtrig _ (6705/2048) (7211/1048576) (by norm_num) hx17
  have hc17 : (-4960820681/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-618953693/625000000) := cos_encl2 _ (6705/2048) (isub (-4960820681/5000000000) (-618953693/625000000) (imul_py (-9912567423/10000000000) (-9912333027/10000000000) pt45.1 hd17.1 (by norm_num)) (imul_nx (-9073939/10000000000) (9073939/10000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-346910117/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-625636447/5000000000) := sin_encl2 _ (6705/2048) (iadd (-346910117/2500000000) (-625636447/5000000000) (imul_py (-659736141/5000000000) (-32986027/250000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-34084093/5000000000) (34084093/5000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-2406352927/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-475091183/2000000000) := imul_px (-2406352927/10000000000) (-475091183/2000000000) hp17 hc17 (by norm_num)
  have hi17 : (-6731049/200000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-300137921/10000000000) := imul_px (-6731049/200000000) (-300137921/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (-15905020853/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-382864027/250000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (6777070279/2000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (8623959153/2500000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3910029/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1977215/8388608) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18 : (3494861/1048576) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (3509299/1048576) := imul_nn (3494861/1048576) (3509299/1048576) hT hL18 (by norm_num)
  have hd18 := dtrig _ (855/256) (7219/1048576) (by norm_num) hx18
  have hc18 : (-4908842419/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-1223791683/1250000000) := cos_encl2 _ (855/256) (isub (-4908842419/5000000000) (-1223791683/1250000000) (imul_py (-2451031331/2500000000) (-4901946489/5000000000) pt48.1 hd18.1 (by norm_num)) (imul_nx (-6779757/5000000000) (6779757/5000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-407409419/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-951002973/5000000000) := sin_encl2 _ (855/256) (iadd (-407409419/2000000000) (-951002973/5000000000) (imul_py (-1969549859/10000000000) (-984751591/5000000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-16874309/2500000000) (16874309/2500000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-1157025917/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1140847437/5000000000) := imul_px (-1157025917/5000000000) (-1140847437/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (-6001711/125000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-443273687/10000000000) := imul_px (-6001711/125000000) (-443273687/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (-18219072687/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-8798127977/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (6681042903/2000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (1362102517/400000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3804939/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (15035/65536) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19 : (890059/262144) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (893749/262144) := imul_nn (890059/262144) (893749/262144) hT hL19 (by norm_num)
  have hd19 := dtrig _ (871/256) (1845/262144) (by norm_num) hx19
  have hc19 : (-9680110843/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4821791059/5000000000) := cos_encl2 _ (871/256) (isub (-9680110843/10000000000) (-4821791059/5000000000) (imul_py (-9661966133/10000000000) (-2415431707/2500000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-1814471/1000000000) (1814471/1000000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-2646065357/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2509997417/10000000000) := sin_encl2 _ (871/256) (iadd (-2646065357/10000000000) (-2509997417/10000000000) (imul_py (-1289031657/5000000000) (-128899973/500000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-68002043/10000000000) (68002043/10000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-2220771279/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-2187087637/10000000000) := imul_px (-2220771279/10000000000) (-2187087637/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-607049449/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-142311857/2500000000) := imul_px (-607049449/10000000000) (-142311857/2500000000) hp19 hs19 (by norm_num)
  have hS19 : (-10219921983/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-19783343591/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (16399082533/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (33483315497/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3707853/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1875751/8388608) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20 : (1811077/524288) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (1818491/524288) := imul_nn (1811077/524288) (1818491/524288) hT hL20 (by norm_num)
  have hd20 := dtrig _ (7089/2048) (3707/524288) (by norm_num) hx20
  have hc20 : (-9515109333/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-9470411327/10000000000) := cos_encl2 _ (7089/2048) (isub (-9515109333/10000000000) (-9470411327/10000000000) (imul_py (-4746439487/5000000000) (-4746320843/5000000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-22230359/10000000000) (22230359/10000000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-1605600673/5000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-1538441583/5000000000) := sin_encl2 _ (7089/2048) (iadd (-1605600673/5000000000) (-1538441583/5000000000) (imul_py (-196505097/625000000) (-39300037/125000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-33559897/5000000000) (33559897/5000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-2127644521/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1046505363/5000000000) := imul_px (-2127644521/10000000000) (-1046505363/5000000000) hp20 hc20 (by norm_num)
  have hi20 : (-17951173/250000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-340003683/5000000000) := imul_px (-17951173/250000000) (-340003683/5000000000) hp20 hs20 (by norm_num)
  have hS20 : (-22567488487/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-21876354317/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (16040059073/5000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (32803308131/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (904451/4194304) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3661091/16777216) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21 : (3681251/1048576) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (3696669/1048576) := imul_nn (3681251/1048576) (3696669/1048576) hT hL21 (by norm_num)
  have hd21 := dtrig _ (7205/2048) (7709/1048576) (by norm_num) hx21
  have hc21 : (-1865339371/2000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-185447763/200000000) := cos_encl2 _ (7205/2048) (isub (-1865339371/2000000000) (-185447763/200000000) (imul_py (-1859933633/2000000000) (-232485421/250000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-2702869/1000000000) (2702869/1000000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-3744804691/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-901991333/2500000000) := sin_encl2 _ (7205/2048) (iadd (-3744804691/10000000000) (-901991333/2500000000) (imul_py (-367643469/1000000000) (-3676335333/10000000000) pt57.2 hd21.1 (by norm_num)) (imul_nx (-68370001/10000000000) (68370001/10000000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-2035253401/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-399895703/2000000000) := imul_px (-2035253401/10000000000) (-399895703/2000000000) hp21 hc21 (by norm_num)
  have hi21 : (-817183897/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-778014147/10000000000) := imul_px (-817183897/10000000000) (-778014147/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-192208921/78125000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-23316243/9765625) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (31262934249/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (1000790437/312500000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3533983/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3576917/16777216) := rpow_mid 22 (by norm_num) rp61 rp62 h1 h2
  have hx22 : (934375/262144) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (938265/262144) := imul_nn (934375/262144) (938265/262144) hT hL22 (by norm_num)
  have hd22 := dtrig _ (7315/2048) (1945/262144) (by norm_num) hx22
  have hc22 : (-9119829967/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-1811538941/2000000000) := cos_encl2 _ (7315/2048) (isub (-9119829967/10000000000) (-1811538941/2000000000) (imul_py (-9088887423/10000000000) (-9088637249/10000000000) pt60.1 hd22.1 (by norm_num)) (imul_nx (-1933909/625000000) (1933909/625000000) pt60.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-1059455627/2500000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-1025709037/2500000000) := sin_encl2 _ (7315/2048) (iadd (-1059455627/2500000000) (-1025709037/2500000000) (imul_py (-1042596681/2500000000) (-1042567983/2500000000) pt60.2 hd22.1 (by norm_num)) (imul_nx (-8429473/1250000000) (8429473/1250000000) pt60.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-972177829/5000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-238491141/1250000000) := imul_px (-972177829/5000000000) (-238491141/1250000000) hp22 hc22 (by norm_num)
  have hi22 : (-451753717/5000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-216057199/2500000000) := imul_px (-451753717/5000000000) (-216057199/2500000000) hp22 hs22 (by norm_num)
  have hS22 : (-13273548773/5000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-644594049/250000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (6071885363/2000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (7790266297/2500000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3455703/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1749147/8388608) := rpow_mid 23 (by norm_num) rp64 rp65 h1 h2
  have hx23 : (236953/65536) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (237927/65536) := imul_nn (236953/65536) (237927/65536) hT hL23 (by norm_num)
  have hd23 := dtrig _ (1855/512) (487/65536) (by norm_num) hx23
  have hc23 : (-4448817663/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-4414284539/5000000000) := cos_encl2 _ (1855/512) (isub (-4448817663/5000000000) (-4414284539/5000000000) (imul_py (-110790307/125000000) (-2215744961/2500000000) pt63.1 hd23.1 (by norm_num)) (imul_nx (-17205383/5000000000) (17205383/5000000000) pt63.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-469654863/1000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-4564694993/10000000000) := sin_encl2 _ (1855/512) (iadd (-469654863/1000000000) (-4564694993/10000000000) (imul_py (-4630685739/10000000000) (-1157639471/2500000000) pt63.2 hd23.1 (by norm_num)) (imul_nx (-65862891/10000000000) (65862891/10000000000) pt63.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-371057323/2000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-18184729/100000000) := imul_px (-371057323/2000000000) (-18184729/100000000) hp23 hc23 (by norm_num)
  have hi23 : (-122412353/1250000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-470108693/5000000000) := imul_px (-122412353/1250000000) (-470108693/5000000000) hp23 hs23 (by norm_num)
  have hS23 : (-28402384161/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-1380111743/500000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (29380127991/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (15110423901/5000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3382381/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (3424637/16777216) := rpow_mid 24 (by norm_num) rp67 rp68 h1 h2
  have hx24 : (3842709/1048576) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (3858795/1048576) := imul_nn (3842709/1048576) (3858795/1048576) hT hL24 (by norm_num)
  have hd24 := dtrig _ (7521/2048) (8043/1048576) (by norm_num) hx24
  have hc24 : (-2165749949/2500000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (-8585091229/10000000000) := cos_encl2 _ (7521/2048) (isub (-2165749949/2500000000) (-8585091229/10000000000) (imul_py (-2156043091/2500000000) (-8623918661/10000000000) pt66.1 hd24.1 (by norm_num)) (imul_nx (-4853429/1250000000) (4853429/1250000000) pt66.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24 : (-1025626363/2000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (-2497840577/5000000000) := sin_encl2 _ (7521/2048) (iadd (-1025626363/2000000000) (-2497840577/5000000000) (imul_py (-5061980941/10000000000) (-1265458007/2500000000) pt66.2 hd24.1 (by norm_num)) (imul_nx (-33075437/5000000000) (33075437/5000000000) pt66.1 hd24.2 (by norm_num)) (by norm_num))
  have hr24 : (-884164263/5000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (-865401311/5000000000) := imul_px (-884164263/5000000000) (-865401311/5000000000) hp24 hc24 (by norm_num)
  have hi24 : (-1046776173/10000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (-503578693/5000000000) := imul_px (-1046776173/10000000000) (-503578693/5000000000) hp24 hs24 (by norm_num)
  have hS24 : (-30170712687/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (-14666518741/5000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (14166675909/5000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (1825855651/625000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (1656757/8388608) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (1677723/8388608) := rpow_mid 25 (by norm_num) rp70 rp71 h1 h2
  have hx25 : (3891917/1048576) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (3907891/1048576) := imul_nn (3891917/1048576) (3907891/1048576) hT hL25 (by norm_num)
  have hd25 := dtrig _ (7617/2048) (7987/1048576) (by norm_num) hx25
  have hc25 : (-336763947/400000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (-2083917489/2500000000) := cos_encl2 _ (7617/2048) (isub (-336763947/400000000) (-2083917489/2500000000) (imul_py (-8377505829/10000000000) (-4188631401/5000000000) pt69.1 hd25.1 (by norm_num)) (imul_nx (-20796423/5000000000) (20796423/5000000000) pt69.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25 : (-1381085547/2500000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (-539656091/1000000000) := sin_encl2 _ (7617/2048) (iadd (-1381085547/2500000000) (-539656091/1000000000) (imul_py (-5460530753/10000000000) (-1092074469/2000000000) pt69.2 hd25.1 (by norm_num)) (imul_nx (-12762287/2000000000) (12762287/2000000000) pt69.1 hd25.2 (by norm_num)) (by norm_num))
  have hr25 : (-1683821141/10000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (-411575423/2500000000) := imul_px (-1683821141/10000000000) (-411575423/2500000000) hp25 hc25 (by norm_num)
  have hi25 : (-13810867/125000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (-1065825231/10000000000) := imul_px (-13810867/125000000) (-1065825231/10000000000) hp25 hs25 (by norm_num)
  have hS25 : (-7963633457/2500000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (-15489669587/5000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (13614241229/5000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (5629573037/2000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (1624335/8388608) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (3290285/16777216) := rpow_mid 26 (by norm_num) rp73 rp74 h1 h2
  have hx26 : (984873/262144) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (988887/262144) := imul_nn (984873/262144) (988887/262144) hT hL26 (by norm_num)
  have hd26 := dtrig _ (3855/1024) (2007/262144) (by norm_num) hx26
  have hc26 : (-8165666237/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-4038039293/5000000000) := cos_encl2 _ (3855/1024) (isub (-8165666237/10000000000) (-4038039293/5000000000) (imul_py (-8120991417/10000000000) (-4060376703/5000000000) pt72.1 hd26.1 (by norm_num)) (imul_nx (-2233741/500000000) (2233741/500000000) pt72.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26 : (-1474342477/2500000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (-1154569737/2000000000) := sin_encl2 _ (3855/1024) (iadd (-1474342477/2500000000) (-1154569737/2000000000) (imul_py (-2917597403/5000000000) (-5835023787/10000000000) pt72.2 hd26.1 (by norm_num)) (imul_nx (-31087551/5000000000) (31087551/5000000000) pt72.1 hd26.2 (by norm_num)) (by norm_num))
  have hr26 : (-800709997/5000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-156381811/1000000000) := imul_px (-800709997/5000000000) (-156381811/1000000000) hp26 hc26 (by norm_num)
  have hi26 : (-578285091/5000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (-139728787/1250000000) := imul_px (-578285091/5000000000) (-139728787/1250000000) hp26 hs26 (by norm_num)
  have hS26 : (-16727976911/5000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (-8135789321/2500000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (6517978069/2500000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (27030034889/10000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (199217/1048576) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (3228779/16777216) := rpow_mid 27 (by norm_num) rp76 rp77 h1 h2
  have hx27 : (1992425/524288) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (2000663/524288) := imul_nn (1992425/524288) (2000663/524288) hT hL27 (by norm_num)
  have hd27 := dtrig _ (7799/2048) (4119/524288) (by norm_num) hx27
  have hc27 : (-7908395801/10000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-7811009407/10000000000) := cos_encl2 _ (7799/2048) (isub (-7908395801/10000000000) (-7811009407/10000000000) (imul_py (-7859823887/10000000000) (-7859581321/10000000000) pt75.1 hd27.1 (by norm_num)) (imul_nx (-24285957/5000000000) (24285957/5000000000) pt75.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27 : (-780529817/1250000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (-6120548381/10000000000) := sin_encl2 _ (7799/2048) (iadd (-780529817/1250000000) (-6120548381/10000000000) (imul_py (-6182488859/10000000000) (-3091149029/5000000000) pt75.2 hd27.1 (by norm_num)) (imul_nx (-61749677/10000000000) (61749677/10000000000) pt75.1 hd27.2 (by norm_num)) (by norm_num))
  have hr27 : (-304394511/2000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-1483999119/10000000000) := imul_px (-304394511/2000000000) (-1483999119/10000000000) hp27 hc27 (by norm_num)
  have hi27 : (-600852557/5000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (-1162831579/10000000000) := imul_px (-600852557/5000000000) (-1162831579/10000000000) hp27 hs27 (by norm_num)
  have hS27 : (-34977926377/10000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (-34027156403/10000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (12435103581/5000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (2586720331/1000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (3129591/16777216) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (1585299/8388608) := rpow_mid 28 (by norm_num) rp79 rp80 h1 h2
  have hx28 : (2014381/524288) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (2022739/524288) := imul_nn (2014381/524288) (2022739/524288) hT hL28 (by norm_num)
  have hd28 := dtrig _ (7885/2048) (4179/524288) (by norm_num) hx28
  have hc28 : (-119456581/156250000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-7541247957/10000000000) := cos_encl2 _ (7885/2048) (isub (-119456581/156250000) (-7541247957/10000000000) (imul_py (-379667759/500000000) (-7593113961/10000000000) pt78.1 hd28.1 (by norm_num)) (imul_nx (-12966501/2500000000) (12966501/2500000000) pt78.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28 : (-1641879533/2500000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (-6446261041/10000000000) := sin_encl2 _ (7885/2048) (iadd (-1641879533/2500000000) (-6446261041/10000000000) (imul_py (-6506992941/10000000000) (-813348279/1250000000) pt78.2 hd28.1 (by norm_num)) (imul_nx (-60525191/10000000000) (60525191/10000000000) pt78.1 hd28.2 (by norm_num)) (by norm_num))
  have hr28 : (-361203/2500000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-351682629/2500000000) := imul_px (-361203/2500000) (-351682629/2500000000) hp28 hc28 (by norm_num)
  have hi28 : (-620572563/5000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (-150309209/1250000000) := imul_px (-620572563/5000000000) (-150309209/1250000000) hp28 hs28 (by norm_num)
  have hS28 : (-36422738377/10000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (-35433886919/10000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (5907265509/2500000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (12332364819/5000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (1537369/8388608) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (3115453/16777216) := rpow_mid 29 (by norm_num) rp82 rp83 h1 h2
  have hx29 : (4071151/1048576) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (4088081/1048576) := imul_nn (4071151/1048576) (4088081/1048576) hT hL29 (by norm_num)
  have hd29 := dtrig _ (249/64) (8465/1048576) (by norm_num) hx29
  have hc29 : (-3689225839/5000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-7268272011/10000000000) := cos_encl2 _ (249/64) (isub (-3689225839/5000000000) (-7268272011/10000000000) (imul_py (-1464696233/2000000000) (-1830810631/2500000000) pt81.1 hd29.1 (by norm_num)) (imul_nx (-54970513/10000000000) (54970513/10000000000) pt81.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29 : (-1373685117/2000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (-6749960923/10000000000) := sin_encl2 _ (249/64) (iadd (-1373685117/2000000000) (-6749960923/10000000000) (imul_py (-6809304197/10000000000) (-6809082311/10000000000) pt81.2 hd29.1 (by norm_num)) (imul_nx (-14780347/2500000000) (14780347/2500000000) pt81.1 hd29.2 (by norm_num)) (by norm_num))
  have hr29 : (-171268131/1250000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-1332046517/10000000000) := imul_px (-171268131/1250000000) (-1332046517/10000000000) hp29 hc29 (by norm_num)
  have hi29 : (-1275435513/10000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (-247411267/2000000000) := imul_px (-1275435513/10000000000) (-247411267/2000000000) hp29 hs29 (by norm_num)
  have hS29 : (-1511715337/400000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (-9191483359/2500000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (22353626523/10000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (23427673303/10000000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (3022657/16777216) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (3063089/16777216) := rpow_mid 30 (by norm_num) rp85 rp86 h1 h2
  have hx30 : (4112521/1048576) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (4129655/1048576) := imul_nn (4112521/1048576) (4129655/1048576) hT hL30 (by norm_num)
  have hd30 := dtrig _ (8049/2048) (8567/1048576) (by norm_num) hx30
  have hc30 : (-1776616531/2500000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-6990320403/10000000000) := cos_encl2 _ (8049/2048) (isub (-1776616531/2500000000) (-6990320403/10000000000) (imul_py (-881063861/1250000000) (-7048275639/10000000000) pt84.1 hd30.1 (by norm_num)) (imul_nx (-14488809/2500000000) (14488809/2500000000) pt84.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30 : (-1787785061/2500000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-351786451/500000000) := sin_encl2 _ (8049/2048) (iadd (-1787785061/2500000000) (-351786451/500000000) (imul_py (-443347063/625000000) (-221666133/312500000) pt84.2 hd30.1 (by norm_num)) (imul_nx (-14396809/2500000000) (14396809/2500000000) pt84.1 hd30.2 (by norm_num)) (by norm_num))
  have hr30 : (-10136393/78125000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-629703429/5000000000) := imul_px (-10136393/78125000) (-629703429/5000000000) hp30 hc30 (by norm_num)
  have hi30 : (-326403663/2500000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-633793937/5000000000) := imul_px (-326403663/2500000000) (-633793937/5000000000) hp30 hs30 (by norm_num)
  have hS30 : (-39090341729/10000000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-19012670147/5000000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (21048011871/10000000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (22160085429/10000000000) := SI_step 29 hI29 hi30 (by norm_num)
  have hL31 := logb31
  have hp31 : (743281/4194304) ≤ (((31:ℕ)):ℝ)^(-σ) ∧ (((31:ℕ)):ℝ)^(-σ) ≤ (3013279/16777216) := rpow_mid 31 (by norm_num) rp88 rp89 h1 h2
  have hx31 : (518997/131072) ≤ t * Real.log (((31:ℕ)):ℝ) ∧ t * Real.log (((31:ℕ)):ℝ) ≤ (521131/131072) := imul_nn (518997/131072) (521131/131072) hT hL31 (by norm_num)
  have hd31 := dtrig _ (4063/1024) (1067/131072) (by norm_num) hx31
  have hc31 : (-6836753021/10000000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ≤ (-6716805441/10000000000) := cos_encl2 _ (4063/1024) (isub (-6836753021/10000000000) (-6716805441/10000000000) (imul_py (-3388445753/5000000000) (-1694166739/2500000000) pt87.1 hd31.1 (by norm_num)) (imul_nx (-11972303/2000000000) (11972303/2000000000) pt87.2 hd31.2 (by norm_num)) (by norm_num))
  have hs31 : (-7408652711/10000000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ≤ (-3649036809/5000000000) := sin_encl2 _ (4063/1024) (iadd (-7408652711/10000000000) (-3649036809/5000000000) (imul_py (-114898203/156250000) (-7353241337/10000000000) pt87.2 hd31.1 (by norm_num)) (imul_nx (-55167719/10000000000) (55167719/10000000000) pt87.1 hd31.2 (by norm_num)) (by norm_num))
  have hr31 : (-153489741/1250000000) ≤ rr 31 σ t ∧ rr 31 σ t ≤ (-47611941/400000000) := imul_px (-153489741/1250000000) (-47611941/400000000) hp31 hc31 (by norm_num)
  have hi31 : (-266126843/2000000000) ≤ ii 31 σ t ∧ ii 31 σ t ≤ (-1293306221/10000000000) := imul_px (-266126843/2000000000) (-1293306221/10000000000) hp31 hs31 (by norm_num)
  have hS31 : (-40318259657/10000000000) ≤ SR 31 σ t ∧ SR 31 σ t ≤ (-39215638819/10000000000) := SR_step 30 hS30 hr31 (by norm_num)
  have hI31 : (2464672207/1250000000) ≤ SI 31 σ t ∧ SI 31 σ t ≤ (2608347401/1250000000) := SI_step 30 hI30 hi31 (by norm_num)
  have hL32 := logb32
  have hp32 : (2925937/16777216) ≤ (((32:ℕ)):ℝ)^(-σ) ∧ (((32:ℕ)):ℝ)^(-σ) ≤ (2965823/16777216) := rpow_mid 32 (by norm_num) rp91 rp92 h1 h2
  have hx32 : (523779/131072) ≤ t * Real.log (((32:ℕ)):ℝ) ∧ t * Real.log (((32:ℕ)):ℝ) ≤ (525949/131072) := imul_nn (523779/131072) (525949/131072) hT hL32 (by norm_num)
  have hd32 := dtrig _ (8201/2048) (1085/131072) (by norm_num) hx32
  have hc32 : (-3282999877/5000000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ≤ (-3220003997/5000000000) := cos_encl2 _ (8201/2048) (isub (-3282999877/5000000000) (-3220003997/5000000000) (imul_py (-6503115279/10000000000) (-6502892469/10000000000) pt90.1 hd32.1 (by norm_num)) (imul_nx (-2515379/400000000) (2515379/400000000) pt90.2 hd32.2 (by norm_num)) (by norm_num))
  have hs32 : (-7650508451/10000000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ≤ (-1885645997/2500000000) := sin_encl2 _ (8201/2048) (iadd (-7650508451/10000000000) (-1885645997/2500000000) (imul_py (-3798338179/5000000000) (-7596416081/10000000000) pt90.2 hd32.1 (by norm_num)) (imul_nx (-53832093/10000000000) (53832093/10000000000) pt90.1 hd32.2 (by norm_num)) (by norm_num))
  have hr32 : (-1160716599/10000000000) ≤ rr 32 σ t ∧ rr 32 σ t ≤ (-561566879/5000000000) := imul_px (-1160716599/10000000000) (-561566879/5000000000) hp32 hc32 (by norm_num)
  have hi32 : (-270486521/2000000000) ≤ ii 32 σ t ∧ ii 32 σ t ≤ (-1315422389/10000000000) := imul_px (-270486521/2000000000) (-1315422389/10000000000) hp32 hs32 (by norm_num)
  have hS32 : (-162027251/39062500) ≤ SR 32 σ t ∧ SR 32 σ t ≤ (-40338772577/10000000000) := SR_step 31 hS31 hr32 (by norm_num)
  have hI32 : (18364945051/10000000000) ≤ SI 32 σ t ∧ SI 32 σ t ≤ (19551356819/10000000000) := SI_step 31 hI31 hi32 (by norm_num)
  have hL33 := logb33
  have hp33 : (1440459/8388608) ≤ (((33:ℕ)):ℝ)^(-σ) ∧ (((33:ℕ)):ℝ)^(-σ) ≤ (2920541/16777216) := rpow_mid 33 (by norm_num) rp94 rp95 h1 h2
  have hx33 : (4227625/1048576) ≤ t * Real.log (((33:ℕ)):ℝ) ∧ t * Real.log (((33:ℕ)):ℝ) ≤ (4244951/1048576) := imul_nn (4227625/1048576) (4244951/1048576) hT hL33 (by norm_num)
  have hd33 := dtrig _ (4137/1024) (8663/1048576) (by norm_num) hx33
  have hc33 : (-3146448989/5000000000) ≤ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ≤ (-1540853303/2500000000) := cos_encl2 _ (4137/1024) (isub (-3146448989/5000000000) (-1540853303/2500000000) (imul_py (-3114130937/5000000000) (-1557012329/2500000000) pt93.1 hd33.1 (by norm_num)) (imul_nx (-8079513/1250000000) (8079513/1250000000) pt93.2 hd33.2 (by norm_num)) (by norm_num))
  have hs33 : (-7875058281/10000000000) ≤ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ≤ (-242871233/312500000) := sin_encl2 _ (4137/1024) (iadd (-7875058281/10000000000) (-242871233/312500000) (imul_py (-782360237/1000000000) (-7823335367/10000000000) pt93.2 hd33.1 (by norm_num)) (imul_nx (-51455911/10000000000) (51455911/10000000000) pt93.1 hd33.2 (by norm_num)) (by norm_num))
  have hr33 : (-273863473/2500000000) ≤ rr 33 σ t ∧ rr 33 σ t ≤ (-529178621/5000000000) := imul_px (-273863473/2500000000) (-529178621/5000000000) hp33 hc33 (by norm_num)
  have hi33 : (-1370872891/10000000000) ≤ ii 33 σ t ∧ ii 33 σ t ≤ (-1334556783/10000000000) := imul_px (-1370872891/10000000000) (-1334556783/10000000000) hp33 hs33 (by norm_num)
  have hS33 : (-10643607537/2500000000) ≤ SR 33 σ t ∧ SR 33 σ t ≤ (-41397129819/10000000000) := SR_step 32 hS32 hr33 (by norm_num)
  have hI33 : (106212951/62500000) ≤ SI 33 σ t ∧ SI 33 σ t ≤ (4554200009/2500000000) := SI_step 32 hI32 hi33 (by norm_num)
  have hL34 := logb34
  have hp34 : (177369/1048576) ≤ (((34:ℕ)):ℝ)^(-σ) ∧ (((34:ℕ)):ℝ)^(-σ) ≤ (2877271/16777216) := rpow_mid 34 (by norm_num) rp97 rp98 h1 h2
  have hx34 : (1065965/262144) ≤ t * Real.log (((34:ℕ)):ℝ) ∧ t * Real.log (((34:ℕ)):ℝ) ≤ (1070355/262144) := imul_nn (1065965/262144) (1070355/262144) hT hL34 (by norm_num)
  have hd34 := dtrig _ (8345/2048) (2195/262144) (by norm_num) hx34
  have hc34 : (-6020622699/10000000000) ≤ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ≤ (-5885859397/10000000000) := cos_encl2 _ (8345/2048) (isub (-6020622699/10000000000) (-5885859397/10000000000) (imul_py (-2976672699/5000000000) (-2976568349/5000000000) pt96.1 hd34.1 (by norm_num)) (imul_nx (-67277301/10000000000) (67277301/10000000000) pt96.2 hd34.2 (by norm_num)) (by norm_num))
  have hs34 : (-8084628223/10000000000) ≤ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ≤ (-1996162183/2500000000) := sin_encl2 _ (8345/2048) (iadd (-8084628223/10000000000) (-1996162183/2500000000) (imul_py (-8034779311/10000000000) (-2008624411/2500000000) pt96.2 hd34.1 (by norm_num)) (imul_nx (-3115557/625000000) (3115557/625000000) pt96.1 hd34.2 (by norm_num)) (by norm_num))
  have hr34 : (-516264531/5000000000) ≤ rr 34 σ t ∧ rr 34 σ t ≤ (-497803209/5000000000) := imul_px (-516264531/5000000000) (-497803209/5000000000) hp34 hc34 (by norm_num)
  have hi34 : (-1386503359/10000000000) ≤ ii 34 σ t ∧ ii 34 σ t ≤ (-21103459/156250000) := imul_px (-1386503359/10000000000) (-21103459/156250000) hp34 hs34 (by norm_num)
  have hS34 : (-4360695921/1000000000) ≤ SR 34 σ t ∧ SR 34 σ t ≤ (-42392736237/10000000000) := SR_step 33 hS33 hr34 (by norm_num)
  have hI34 : (15607568801/10000000000) ≤ SI 34 σ t ∧ SI 34 σ t ≤ (843308933/500000000) := SI_step 33 hI33 hi34 (by norm_num)
  have hL35 := logb35
  have hp35 : (174797/1048576) ≤ (((35:ℕ)):ℝ)^(-σ) ∧ (((35:ℕ)):ℝ)^(-σ) ≤ (1417935/8388608) := rpow_mid 35 (by norm_num) rp100 rp101 h1 h2
  have hx35 : (2149263/524288) ≤ t * Real.log (((35:ℕ)):ℝ) ∧ t * Real.log (((35:ℕ)):ℝ) ≤ (2158193/524288) := imul_nn (2149263/524288) (2158193/524288) hT hL35 (by norm_num)
  have hd35 := dtrig _ (8413/2048) (4465/524288) (by norm_num) hx35
  have hc35 : (-1150681077/2000000000) ≤ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ≤ (-561305513/1000000000) := cos_encl2 _ (8413/2048) (isub (-1150681077/2000000000) (-561305513/1000000000) (imul_py (-1420833327/2500000000) (-5683127207/10000000000) pt99.1 hd35.1 (by norm_num)) (imul_nx (-70072077/10000000000) (70072077/10000000000) pt99.2 hd35.2 (by norm_num)) (by norm_num))
  have hs35 : (-2069096287/2500000000) ≤ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ≤ (-8179284693/10000000000) := sin_encl2 _ (8413/2048) (iadd (-2069096287/2500000000) (-8179284693/10000000000) (imul_py (-822798411/1000000000) (-8227685731/10000000000) pt99.2 hd35.1 (by norm_num)) (imul_nx (-24200519/5000000000) (24200519/5000000000) pt99.1 hd35.2 (by norm_num)) (by norm_num))
  have hr35 : (-243126001/2500000000) ≤ rr 35 σ t ∧ rr 35 σ t ≤ (-37427719/400000000) := imul_px (-243126001/2500000000) (-37427719/400000000) hp35 hc35 (by norm_num)
  have hi35 : (-1398965857/10000000000) ≤ ii 35 σ t ∧ ii 35 σ t ≤ (-170435241/1250000000) := imul_px (-1398965857/10000000000) (-170435241/1250000000) hp35 hs35 (by norm_num)
  have hS35 : (-22289731607/5000000000) ≤ SR 35 σ t ∧ SR 35 σ t ≤ (-10832107303/2500000000) := SR_step 34 hS34 hr35 (by norm_num)
  have hI35 : (222009421/156250000) ≤ SI 35 σ t ∧ SI 35 σ t ≤ (3875674183/2500000000) := SI_step 34 hI34 hi35 (by norm_num)
  have hL36 := logb36
  have hp36 : (2757331/16777216) ≤ (((36:ℕ)):ℝ)^(-σ) ∧ (((36:ℕ)):ℝ)^(-σ) ≤ (2796205/16777216) := rpow_mid 36 (by norm_num) rp103 rp104 h1 h2
  have hx36 : (4332933/1048576) ≤ t * Real.log (((36:ℕ)):ℝ) ∧ t * Real.log (((36:ℕ)):ℝ) ≤ (4350587/1048576) := imul_nn (4332933/1048576) (4350587/1048576) hT hL36 (by norm_num)
  have hd36 := dtrig _ (265/64) (8827/1048576) (by norm_num) hx36
  have hc36 : (-342622171/625000000) ≤ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ≤ (-133504491/250000000) := cos_encl2 _ (265/64) (isub (-342622171/625000000) (-133504491/250000000) (imul_py (-5411163053/10000000000) (-5410971323/10000000000) pt102.1 hd36.1 (by norm_num)) (imul_nx (-70791683/10000000000) (70791683/10000000000) pt102.2 hd36.2 (by norm_num)) (by norm_num))
  have hs36 : (-2113757319/2500000000) ≤ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ≤ (-8363628067/10000000000) := sin_encl2 _ (265/64) (iadd (-2113757319/2500000000) (-8363628067/10000000000) (imul_py (-1681895531/2000000000) (-1051147461/1250000000) pt102.2 hd36.1 (by norm_num)) (imul_nx (-45551621/10000000000) (45551621/10000000000) pt102.1 hd36.2 (by norm_num)) (by norm_num))
  have hr36 : (-456829943/5000000000) ≤ rr 36 σ t ∧ rr 36 σ t ≤ (-877657107/10000000000) := imul_px (-456829943/5000000000) (-877657107/10000000000) hp36 hc36 (by norm_num)
  have hi36 : (-704586361/5000000000) ≤ ii 36 σ t ∧ ii 36 σ t ≤ (-687280027/5000000000) := imul_px (-704586361/5000000000) (-687280027/5000000000) hp36 hs36 (by norm_num)
  have hS36 : (-454931231/100000000) ≤ SR 36 σ t ∧ SR 36 σ t ≤ (-44206086319/10000000000) := SR_step 35 hS35 hr36 (by norm_num)
  have hI36 : (6399715111/5000000000) ≤ SI 36 σ t ∧ SI 36 σ t ≤ (7064068339/5000000000) := SI_step 35 hI35 hi36 (by norm_num)
  have hL37 := logb37
  have hp37 : (679881/4194304) ≤ (((37:ℕ)):ℝ)^(-σ) ∧ (((37:ℕ)):ℝ)^(-σ) ≤ (172385/1048576) := rpow_mid 37 (by norm_num) rp106 rp107 h1 h2
  have hx37 : (2183051/524288) ≤ t * Real.log (((37:ℕ)):ℝ) ∧ t * Real.log (((37:ℕ)):ℝ) ≤ (2191989/524288) := imul_nn (2183051/524288) (2191989/524288) hT hL37 (by norm_num)
  have hd37 := dtrig _ (8545/2048) (4469/524288) (by norm_num) hx37
  have hc37 : (-1303672449/2500000000) ≤ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ≤ (-5068284093/10000000000) := cos_encl2 _ (8545/2048) (isub (-1303672449/2500000000) (-5068284093/10000000000) (imul_py (-5141580339/10000000000) (-102827871/200000000) pt105.1 hd37.1 (by norm_num)) (imul_nx (-73109457/10000000000) (73109457/10000000000) pt105.2 hd37.2 (by norm_num)) (by norm_num))
  have hs37 : (-8620781211/10000000000) ≤ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ≤ (-8532816563/10000000000) := sin_encl2 _ (8545/2048) (iadd (-8620781211/10000000000) (-8532816563/10000000000) (imul_py (-8576954683/10000000000) (-8576643091/10000000000) pt105.2 hd37.1 (by norm_num)) (imul_nx (-1369579/312500000) (1369579/312500000) pt105.1 hd37.2 (by norm_num)) (by norm_num))
  have hr37 : (-171458111/2000000000) ≤ rr 37 σ t ∧ rr 37 σ t ≤ (-410774953/5000000000) := imul_px (-171458111/2000000000) (-410774953/5000000000) hp37 hc37 (by norm_num)
  have hi37 : (-708624539/5000000000) ≤ ii 37 σ t ∧ ii 37 σ t ≤ (-1383137669/10000000000) := imul_px (-708624539/5000000000) (-1383137669/10000000000) hp37 hs37 (by norm_num)
  have hS37 : (-9270082731/2000000000) ≤ SR 37 σ t ∧ SR 37 σ t ≤ (-1801105449/400000000) := SR_step 36 hS36 hr37 (by norm_num)
  have hI37 : (1422772643/1250000000) ≤ SI 37 σ t ∧ SI 37 σ t ≤ (12744999009/10000000000) := SI_step 36 hI36 hi37 (by norm_num)
  have hL38 := logb38
  have hp38 : (1341611/8388608) ≤ (((38:ℕ)):ℝ)^(-σ) ∧ (((38:ℕ)):ℝ)^(-σ) ≤ (1360813/8388608) := rpow_mid 38 (by norm_num) rp109 rp110 h1 h2
  have hx38 : (1099587/262144) ≤ t * Real.log (((38:ℕ)):ℝ) ∧ t * Real.log (((38:ℕ)):ℝ) ≤ (1104061/262144) := imul_nn (1099587/262144) (1104061/262144) hT hL38 (by norm_num)
  have hd38 := dtrig _ (269/64) (2237/262144) (by norm_num) hx38
  have hc38 : (-4949853677/10000000000) ≤ Real.cos (t * Real.log (((38:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((38:ℕ)):ℝ)) ≤ (-1200165991/2500000000) := cos_encl2 _ (269/64) (isub (-4949853677/10000000000) (-1200165991/2500000000) (imul_py (-4875347577/10000000000) (-304698129/625000000) pt108.1 hd38.1 (by norm_num)) (imul_nx (-745061/100000000) (745061/100000000) pt108.2 hd38.2 (by norm_num)) (by norm_num))
  have hs38 : (-1096579933/1250000000) ≤ Real.sin (t * Real.log (((38:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((38:ℕ)):ℝ)) ≤ (-4344557111/5000000000) := sin_encl2 _ (269/64) (iadd (-1096579933/1250000000) (-4344557111/5000000000) (imul_py (-8731035793/10000000000) (-8730717893/10000000000) pt108.2 hd38.1 (by norm_num)) (imul_nx (-41603671/10000000000) (41603671/10000000000) pt108.1 hd38.2 (by norm_num)) (by norm_num))
  have hr38 : (-802972941/10000000000) ≤ rr 38 σ t ∧ rr 38 σ t ≤ (-767782161/10000000000) := imul_px (-802972941/10000000000) (-767782161/10000000000) hp38 hc38 (by norm_num)
  have hi38 : (-71155559/500000000) ≤ ii 38 σ t ∧ ii 38 σ t ≤ (-1389671709/10000000000) := imul_px (-71155559/500000000) (-1389671709/10000000000) hp38 hs38 (by norm_num)
  have hS38 : (-11788346649/2500000000) ≤ SR 38 σ t ∧ SR 38 σ t ≤ (-22897709193/5000000000) := SR_step 37 hS37 hr38 (by norm_num)
  have hI38 : (2489767491/2500000000) ≤ SI 38 σ t ∧ SI 38 σ t ≤ (113553273/100000000) := SI_step 37 hI37 hi38 (by norm_num)
  have hL39 := logb39
  have hp39 : (1324165/8388608) ≤ (((39:ℕ)):ℝ)^(-σ) ∧ (((39:ℕ)):ℝ)^(-σ) ≤ (2686507/16777216) := rpow_mid 39 (by norm_num) rp112 rp113 h1 h2
  have hx39 : (1107323/262144) ≤ t * Real.log (((39:ℕ)):ℝ) ∧ t * Real.log (((39:ℕ)):ℝ) ≤ (1111941/262144) := imul_nn (1107323/262144) (1111941/262144) hT hL39 (by norm_num)
  have hd39 := dtrig _ (8669/2048) (2309/262144) (by norm_num) hx39
  have hc39 : (-4691317233/10000000000) ≤ Real.cos (t * Real.log (((39:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((39:ℕ)):ℝ)) ≤ (-906968093/2000000000) := cos_encl2 _ (8669/2048) (isub (-4691317233/10000000000) (-906968093/2000000000) (imul_py (-2306584163/5000000000) (-1153247343/2500000000) pt111.1 hd39.1 (by norm_num)) (imul_nx (-78148907/10000000000) (78148907/10000000000) pt111.2 hd39.2 (by norm_num)) (by norm_num))
  have hs39 : (-8912988119/10000000000) ≤ Real.sin (t * Real.log (((39:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((39:ℕ)):ℝ)) ≤ (-2207844279/2500000000) := sin_encl2 _ (8669/2048) (iadd (-8912988119/10000000000) (-2207844279/2500000000) (imul_py (-1774470941/2000000000) (-887201053/1000000000) pt111.2 hd39.1 (by norm_num)) (imul_nx (-20316707/5000000000) (20316707/5000000000) pt111.1 hd39.2 (by norm_num)) (by norm_num))
  have hr39 : (-93901579/1250000000) ≤ rr 39 σ t ∧ rr 39 σ t ≤ (-715837123/10000000000) := imul_px (-93901579/1250000000) (-715837123/10000000000) hp39 hc39 (by norm_num)
  have hi39 : (-285444319/2000000000) ≤ ii 39 σ t ∧ ii 39 σ t ≤ (-139405733/1000000000) := imul_px (-285444319/2000000000) (-139405733/1000000000) hp39 hs39 (by norm_num)
  have hS39 : (-11976149807/2500000000) ≤ SR 39 σ t ∧ SR 39 σ t ≤ (-46511255509/10000000000) := SR_step 38 hS38 hr39 (by norm_num)
  have hI39 : (8531848369/10000000000) ≤ SI 39 σ t ∧ SI 39 σ t ≤ (996126997/1000000000) := SI_step 38 hI38 hi39 (by norm_num)
  have hL40 := logb40
  have hp40 : (1307379/8388608) ≤ (((40:ℕ)):ℝ)^(-σ) ∧ (((40:ℕ)):ℝ)^(-σ) ≤ (2652713/16777216) := rpow_mid 40 (by norm_num) rp115 rp116 h1 h2
  have hx40 : (4459995/1048576) ≤ t * Real.log (((40:ℕ)):ℝ) ∧ t * Real.log (((40:ℕ)):ℝ) ≤ (4478501/1048576) := imul_nn (4459995/1048576) (4478501/1048576) hT hL40 (by norm_num)
  have hd40 := dtrig _ (8729/2048) (9253/1048576) (by norm_num) hx40
  have hc40 : (-443074523/1000000000) ≤ Real.cos (t * Real.log (((40:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((40:ℕ)):ℝ)) ≤ (-4271672603/10000000000) := cos_encl2 _ (8729/2048) (isub (-443074523/1000000000) (-4271672603/10000000000) (imul_py (-34810349/80000000) (-271945263/625000000) pt114.1 hd40.1 (by norm_num)) (imul_nx (-15890321/2000000000) (15890321/2000000000) pt114.2 hd40.2 (by norm_num)) (by norm_num))
  have hs40 : (-9042076791/10000000000) ≤ Real.sin (t * Real.log (((40:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((40:ℕ)):ℝ)) ≤ (-8964931571/10000000000) := sin_encl2 _ (8729/2048) (iadd (-9042076791/10000000000) (-8964931571/10000000000) (imul_py (-9003679459/10000000000) (-9003328903/10000000000) pt114.2 hd40.1 (by norm_num)) (imul_nx (-9599333/2500000000) (9599333/2500000000) pt114.1 hd40.2 (by norm_num)) (by norm_num))
  have hr40 : (-700562923/10000000000) ≤ rr 40 σ t ∧ rr 40 σ t ≤ (-665747529/10000000000) := imul_px (-700562923/10000000000) (-665747529/10000000000) hp40 hc40 (by norm_num)
  have hi40 : (-57187163/400000000) ≤ ii 40 σ t ∧ ii 40 σ t ≤ (-69860001/500000000) := imul_px (-57187163/400000000) (-69860001/500000000) hp40 hs40 (by norm_num)
  have hS40 : (-48605162151/10000000000) ≤ SR 40 σ t ∧ SR 40 σ t ≤ (-23588501519/5000000000) := SR_step 39 hS39 hr40 (by norm_num)
  have hI40 : (3551084647/5000000000) ≤ SI 40 σ t ∧ SI 40 σ t ≤ (171281399/200000000) := SI_step 39 hI39 hi40 (by norm_num)
  have hL41 := logb41
  have hp41 : (322803/2097152) ≤ (((41:ℕ)):ℝ)^(-σ) ∧ (((41:ℕ)):ℝ)^(-σ) ≤ (2620163/16777216) := rpow_mid 41 (by norm_num) rp118 rp119 h1 h2
  have hx41 : (4490225/1048576) ≤ t * Real.log (((41:ℕ)):ℝ) ∧ t * Real.log (((41:ℕ)):ℝ) ≤ (4508687/1048576) := imul_nn (4490225/1048576) (4508687/1048576) hT hL41 (by norm_num)
  have hd41 := dtrig _ (2197/512) (9231/1048576) (by norm_num) hx41
  have hc41 : (-52130923/125000000) ≤ Real.cos (t * Real.log (((41:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((41:ℕ)):ℝ)) ≤ (-4009648943/10000000000) := cos_encl2 _ (2197/512) (isub (-52130923/125000000) (-4009648943/10000000000) (imul_py (-2045070319/5000000000) (-817996429/2000000000) pt117.1 hd41.1 (by norm_num)) (imul_nx (-40166601/5000000000) (40166601/5000000000) pt117.2 hd41.2 (by norm_num)) (by norm_num))
  have hs41 : (-4580643903/5000000000) ≤ Real.sin (t * Real.log (((41:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((41:ℕ)):ℝ)) ≤ (-9088920179/10000000000) := sin_encl2 _ (2197/512) (iadd (-4580643903/5000000000) (-9088920179/10000000000) (imul_py (-4562640397/5000000000) (-9124927191/10000000000) pt117.2 hd41.1 (by norm_num)) (imul_nx (-9001753/2500000000) (9001753/2500000000) pt117.1 hd41.2 (by norm_num)) (by norm_num))
  have hr41 : (-325659551/5000000000) ≤ rr 41 σ t ∧ rr 41 σ t ≤ (-617183069/10000000000) := imul_px (-325659551/5000000000) (-617183069/10000000000) hp41 hc41 (by norm_num)
  have hi41 : (-357688477/2500000000) ≤ ii 41 σ t ∧ ii 41 σ t ≤ (-1399007177/10000000000) := imul_px (-357688477/2500000000) (-1399007177/10000000000) hp41 hs41 (by norm_num)
  have hS41 : (-49256481253/10000000000) ≤ SR 41 σ t ∧ SR 41 σ t ≤ (-47794186107/10000000000) := SR_step 40 hS40 hr41 (by norm_num)
  have hI41 : (2835707693/5000000000) ≤ SI 41 σ t ∧ SI 41 σ t ≤ (7165062773/10000000000) := SI_step 40 hI40 hi41 (by norm_num)
  have hL42 := logb42
  have hp42 : (318907/2097152) ≤ (((42:ℕ)):ℝ)^(-σ) ∧ (((42:ℕ)):ℝ)^(-σ) ≤ (2588783/16777216) := rpow_mid 42 (by norm_num) rp121 rp122 h1 h2
  have hx42 : (2259681/524288) ≤ t * Real.log (((42:ℕ)):ℝ) ∧ t * Real.log (((42:ℕ)):ℝ) ≤ (2268959/524288) := imul_nn (2259681/524288) (2268959/524288) hT hL42 (by norm_num)
  have hd42 := dtrig _ (8845/2048) (4639/524288) (by norm_num) hx42
  have hc42 : (-3916332343/10000000000) ≤ Real.cos (t * Real.log (((42:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((42:ℕ)):ℝ)) ≤ (-3752746091/10000000000) := cos_encl2 _ (8845/2048) (isub (-3916332343/10000000000) (-3752746091/10000000000) (imul_py (-3834614271/10000000000) (-3834464163/10000000000) pt120.1 hd42.1 (by norm_num)) (imul_nx (-10214759/1250000000) (10214759/1250000000) pt120.2 hd42.2 (by norm_num)) (by norm_num))
  have hs42 : (-2317374581/2500000000) ≤ Real.sin (t * Real.log (((42:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((42:ℕ)):ℝ)) ≤ (-4600639/5000000) := sin_encl2 _ (8845/2048) (iadd (-2317374581/2500000000) (-4600639/5000000) (imul_py (-9235568927/10000000000) (-9235207397/10000000000) pt120.2 hd42.1 (by norm_num)) (imul_nx (-33929397/10000000000) (33929397/10000000000) pt120.1 hd42.2 (by norm_num)) (by norm_num))
  have hr42 : (-604303753/10000000000) ≤ rr 42 σ t ∧ rr 42 σ t ≤ (-285333871/5000000000) := imul_px (-604303753/10000000000) (-285333871/5000000000) hp42 hc42 (by norm_num)
  have hi42 : (-1430315953/10000000000) ≤ ii 42 σ t ∧ ii 42 σ t ≤ (-1399208051/10000000000) := imul_px (-1430315953/10000000000) (-1399208051/10000000000) hp42 hs42 (by norm_num)
  have hS42 : (-24930392503/5000000000) ≤ SR 42 σ t ∧ SR 42 σ t ≤ (-48364853849/10000000000) := SR_step 41 hS41 hr42 (by norm_num)
  have hI42 : (4241099433/10000000000) ≤ SI 42 σ t ∧ SI 42 σ t ≤ (2882927361/5000000000) := SI_step 41 hI41 hi42 (by norm_num)
  have hL43 := logb43
  have hp43 : (78787/524288) ≤ (((43:ℕ)):ℝ)^(-σ) ∧ (((43:ℕ)):ℝ)^(-σ) ≤ (319813/2097152) := rpow_mid 43 (by norm_num) rp124 rp125 h1 h2
  have hx43 : (2273907/524288) ≤ t * Real.log (((43:ℕ)):ℝ) ∧ t * Real.log (((43:ℕ)):ℝ) ≤ (2283405/524288) := imul_nn (2273907/524288) (2283405/524288) hT hL43 (by norm_num)
  have hd43 := dtrig _ (8901/2048) (4749/524288) (by norm_num) hx43
  have hc43 : (-229078209/625000000) ≤ Real.cos (t * Real.log (((43:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((43:ℕ)):ℝ)) ≤ (-218497261/625000000) := cos_encl2 _ (8901/2048) (isub (-229078209/625000000) (-218497261/625000000) (imul_py (-3580677207/10000000000) (-3580530313/10000000000) pt123.1 hd43.1 (by norm_num)) (imul_nx (-84574137/10000000000) (84574137/10000000000) pt123.2 hd43.2 (by norm_num)) (by norm_num))
  have hs43 : (-73198359/78125000) ≤ Real.sin (t * Real.log (((43:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((43:ℕ)):ℝ)) ≤ (-4652069687/5000000000) := sin_encl2 _ (8901/2048) (iadd (-73198359/78125000) (-4652069687/5000000000) (imul_py (-4668478091/5000000000) (-1167071643/1250000000) pt123.2 hd43.1 (by norm_num)) (imul_nx (-3243377/1000000000) (3243377/1000000000) pt123.1 hd43.2 (by norm_num)) (by norm_num))
  have hr43 : (-558946147/10000000000) ≤ rr 43 σ t ∧ rr 43 σ t ≤ (-105070457/2000000000) := imul_px (-558946147/10000000000) (-105070457/2000000000) hp43 hc43 (by norm_num)
  have hi43 : (-285763999/2000000000) ≤ ii 43 σ t ∧ ii 43 σ t ≤ (-279634563/2000000000) := imul_px (-285763999/2000000000) (-279634563/2000000000) hp43 hs43 (by norm_num)
  have hS43 : (-50419731153/10000000000) ≤ SR 43 σ t ∧ SR 43 σ t ≤ (-24445103067/5000000000) := SR_step 42 hS42 hr43 (by norm_num)
  have hI43 : (1406139719/5000000000) ≤ SI 43 σ t ∧ SI 43 σ t ≤ (4367681907/10000000000) := SI_step 42 hI42 hi43 (by norm_num)
  have hL44 := logb44
  have hp44 : (2492145/16777216) ≤ (((44:ℕ)):ℝ)^(-σ) ∧ (((44:ℕ)):ℝ)^(-σ) ≤ (2529263/16777216) := rpow_mid 44 (by norm_num) rp127 rp128 h1 h2
  have hx44 : (1143903/262144) ≤ t * Real.log (((44:ℕ)):ℝ) ∧ t * Real.log (((44:ℕ)):ℝ) ≤ (1148577/262144) := imul_nn (1143903/262144) (1148577/262144) hT hL44 (by norm_num)
  have hd44 := dtrig _ (8955/2048) (2337/262144) (by norm_num) hx44
  have hc44 : (-1708661481/5000000000) ≤ Real.cos (t * Real.log (((44:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((44:ℕ)):ℝ)) ≤ (-12996353/40000000) := cos_encl2 _ (8955/2048) (isub (-1708661481/5000000000) (-12996353/40000000) (imul_py (-833317959/2500000000) (-208321211/625000000) pt126.1 hd44.1 (by norm_num)) (imul_nx (-42025563/5000000000) (42025563/5000000000) pt126.2 hd44.2 (by norm_num)) (by norm_num))
  have hs44 : (-9457828103/10000000000) ≤ Real.sin (t * Real.log (((44:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((44:ℕ)):ℝ)) ≤ (-4699010779/5000000000) := sin_encl2 _ (8955/2048) (iadd (-9457828103/10000000000) (-4699010779/5000000000) (imul_py (-9428112159/10000000000) (-4713868751/5000000000) pt126.2 hd44.1 (by norm_num)) (imul_nx (-3714493/1250000000) (3714493/1250000000) pt126.1 hd44.2 (by norm_num)) (by norm_num))
  have hr44 : (-103036267/2000000000) ≤ rr 44 σ t ∧ rr 44 σ t ≤ (-30164417/625000000) := imul_px (-103036267/2000000000) (-30164417/625000000) hp44 hc44 (by norm_num)
  have hi44 : (-1425822657/10000000000) ≤ ii 44 σ t ∧ ii 44 σ t ≤ (-1396014239/10000000000) := imul_px (-1425822657/10000000000) (-1396014239/10000000000) hp44 hs44 (by norm_num)
  have hS44 : (-6366864061/1250000000) ≤ SR 44 σ t ∧ SR 44 σ t ≤ (-24686418403/5000000000) := SR_step 43 hS43 hr44 (by norm_num)
  have hI44 : (1386456781/10000000000) ≤ SI 44 σ t ∧ SI 44 σ t ≤ (742916917/2500000000) := SI_step 43 hI43 hi44 (by norm_num)
  have hL45 := logb45
  have hp45 : (2464083/16777216) ≤ (((45:ℕ)):ℝ)^(-σ) ∧ (((45:ℕ)):ℝ)^(-σ) ≤ (1250501/8388608) := rpow_mid 45 (by norm_num) rp130 rp131 h1 h2
  have hx45 : (575337/131072) ≤ t * Real.log (((45:ℕ)):ℝ) ∧ t * Real.log (((45:ℕ)):ℝ) ≤ (577687/131072) := imul_nn (575337/131072) (577687/131072) hT hL45 (by norm_num)
  have hd45 := dtrig _ (563/128) (1175/131072) (by norm_num) hx45
  have hc45 : (-793364327/2500000000) ≤ Real.cos (t * Real.log (((45:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((45:ℕ)):ℝ)) ≤ (-750701513/2500000000) := cos_encl2 _ (563/128) (isub (-793364327/2500000000) (-750701513/2500000000) (imul_py (-123527749/400000000) (-617613927/2000000000) pt129.1 hd45.1 (by norm_num)) (imul_nx (-85263583/10000000000) (85263583/10000000000) pt129.2 hd45.2 (by norm_num)) (by norm_num))
  have hs45 : (-9538891281/10000000000) ≤ Real.sin (t * Real.log (((45:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((45:ℕ)):ℝ)) ≤ (-9483140641/10000000000) := sin_encl2 _ (563/128) (iadd (-9538891281/10000000000) (-9483140641/10000000000) (imul_py (-9511207049/10000000000) (-9510824873/10000000000) pt129.2 hd45.1 (by norm_num)) (imul_nx (-3460529/1250000000) (3460529/1250000000) pt129.1 hd45.2 (by norm_num)) (by norm_num))
  have hr45 : (-2956697/62500000) ≤ rr 45 σ t ∧ rr 45 σ t ≤ (-220512251/5000000000) := imul_px (-2956697/62500000) (-220512251/5000000000) hp45 hc45 (by norm_num)
  have hi45 : (-710987633/5000000000) ≤ ii 45 σ t ∧ ii 45 σ t ≤ (-11142371/80000000) := imul_px (-710987633/5000000000) (-11142371/80000000) hp45 hs45 (by norm_num)
  have hS45 : (-6425998001/1250000000) ≤ SR 45 σ t ∧ SR 45 σ t ≤ (-12453465327/2500000000) := SR_step 44 hS44 hr45 (by norm_num)
  have hI45 : (-7103697/2000000000) ≤ SI 45 σ t ∧ SI 45 σ t ≤ (1578871293/10000000000) := SI_step 44 hI44 hi45 (by norm_num)
  have hL46 := logb46
  have hp46 : (2436943/16777216) ≤ (((46:ℕ)):ℝ)^(-σ) ∧ (((46:ℕ)):ℝ)^(-σ) ≤ (618417/4194304) := rpow_mid 46 (by norm_num) rp133 rp134 h1 h2
  have hx46 : (4629261/1048576) ≤ t * Real.log (((46:ℕ)):ℝ) ∧ t * Real.log (((46:ℕ)):ℝ) ≤ (4648179/1048576) := imul_nn (4629261/1048576) (4648179/1048576) hT hL46 (by norm_num)
  have hd46 := dtrig _ (2265/512) (9459/1048576) (by norm_num) hx46
  have hc46 : (-2932207129/10000000000) ≤ Real.cos (t * Real.log (((46:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((46:ℕ)):ℝ)) ≤ (-689783661/2500000000) := cos_encl2 _ (2265/512) (isub (-2932207129/10000000000) (-689783661/2500000000) (imul_py (-142286439/500000000) (-2845612993/10000000000) pt132.1 hd46.1 (by norm_num)) (imul_nx (-86478349/10000000000) (86478349/10000000000) pt132.2 hd46.2 (by norm_num)) (by norm_num))
  have hs46 : (-9612214863/10000000000) ≤ Real.sin (t * Real.log (((46:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((46:ℕ)):ℝ)) ≤ (-9560483277/10000000000) := sin_encl2 _ (2265/512) (iadd (-9612214863/10000000000) (-9560483277/10000000000) (imul_py (-9586544097/10000000000) (-9586154043/10000000000) pt132.2 hd46.1 (by norm_num)) (imul_nx (-12835383/5000000000) (12835383/5000000000) pt132.1 hd46.2 (by norm_num)) (by norm_num))
  have hr46 : (-13510337/312500000) ≤ rr 46 σ t ∧ rr 46 σ t ≤ (-10019323/250000000) := imul_px (-13510337/312500000) (-10019323/250000000) hp46 hc46 (by norm_num)
  have hi46 : (-1417245169/10000000000) ≤ ii 46 σ t ∧ ii 46 σ t ≤ (-694345021/5000000000) := imul_px (-1417245169/10000000000) (-694345021/5000000000) hp46 hs46 (by norm_num)
  have hS46 : (-6480039349/1250000000) ≤ SR 46 σ t ∧ SR 46 σ t ≤ (-12553658557/2500000000) := SR_step 45 hS45 hr46 (by norm_num)
  have hI46 : (-726381827/5000000000) ≤ SI 46 σ t ∧ SI 46 σ t ≤ (190181251/10000000000) := SI_step 45 hI45 hi46 (by norm_num)
  have hL47 := logb47
  have hp47 : (602669/4194304) ≤ (((47:ℕ)):ℝ)^(-σ) ∧ (((47:ℕ)):ℝ)^(-σ) ≤ (2447211/16777216) := rpow_mid 47 (by norm_num) rp136 rp137 h1 h2
  have hx47 : (1163841/262144) ≤ t * Real.log (((47:ℕ)):ℝ) ∧ t * Real.log (((47:ℕ)):ℝ) ≤ (1168575/262144) := imul_nn (1163841/262144) (1168575/262144) hT hL47 (by norm_num)
  have hd47 := dtrig _ (9111/2048) (2367/262144) (by norm_num) hx47
  have hc47 : (-2693317323/10000000000) ≤ Real.cos (t * Real.log (((47:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((47:ℕ)):ℝ)) ≤ (-157428993/625000000) := cos_encl2 _ (9111/2048) (isub (-2693317323/10000000000) (-157428993/625000000) (imul_py (-1303071863/5000000000) (-521207497/2000000000) pt135.1 hd47.1 (by norm_num)) (imul_nx (-87173597/10000000000) (87173597/10000000000) pt135.2 hd47.2 (by norm_num)) (by norm_num))
  have hs47 : (-2419490423/2500000000) ≤ Real.sin (t * Real.log (((47:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((47:ℕ)):ℝ)) ≤ (-4815252179/5000000000) := sin_encl2 _ (9111/2048) (iadd (-2419490423/2500000000) (-4815252179/5000000000) (imul_py (-9654429807/10000000000) (-9654036243/10000000000) pt135.2 hd47.1 (by norm_num)) (imul_nx (-4706377/2000000000) (4706377/2000000000) pt135.1 hd47.2 (by norm_num)) (by norm_num))
  have hr47 : (-78572223/2000000000) ≤ rr 47 σ t ∧ rr 47 σ t ≤ (-361929221/10000000000) := imul_px (-78572223/2000000000) (-361929221/10000000000) hp47 hc47 (by norm_num)
  have hi47 : (-70583863/500000000) ≤ ii 47 σ t ∧ ii 47 σ t ≤ (-691891483/5000000000) := imul_px (-70583863/500000000) (-691891483/5000000000) hp47 hs47 (by norm_num)
  have hS47 : (-52233175907/10000000000) ≤ SR 47 σ t ∧ SR 47 σ t ≤ (-50576563449/10000000000) := SR_step 46 hS46 hr47 (by norm_num)
  have hI47 : (-1432220457/5000000000) ≤ SI 47 σ t ∧ SI 47 σ t ≤ (-238720343/2000000000) := SI_step 46 hI46 hi47 (by norm_num)
  have hL48 := logb48
  have hp48 : (2385237/16777216) ≤ (((48:ℕ)):ℝ)^(-σ) ∧ (((48:ℕ)):ℝ)^(-σ) ≤ (2421585/16777216) := rpow_mid 48 (by norm_num) rp139 rp140 h1 h2
  have hx48 : (1170205/262144) ≤ t * Real.log (((48:ℕ)):ℝ) ∧ t * Real.log (((48:ℕ)):ℝ) ≤ (1175011/262144) := imul_nn (1170205/262144) (1175011/262144) hT hL48 (by norm_num)
  have hd48 := dtrig _ (9161/2048) (2403/262144) (by norm_num) hx48
  have hc48 : (-1229371441/5000000000) ≤ Real.cos (t * Real.log (((48:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((48:ℕ)):ℝ)) ≤ (-1140265413/5000000000) := cos_encl2 _ (9161/2048) (isub (-1229371441/5000000000) (-1140265413/5000000000) (imul_py (-473937327/2000000000) (-2369587073/10000000000) pt138.1 hd48.1 (by norm_num)) (imul_nx (-89056247/10000000000) (89056247/10000000000) pt138.2 hd48.2 (by norm_num)) (by norm_num))
  have hs48 : (-973689519/1000000000) ≤ Real.sin (t * Real.log (((48:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((48:ℕ)):ℝ)) ≤ (-4846521257/5000000000) := sin_encl2 _ (9161/2048) (iadd (-973689519/1000000000) (-4846521257/5000000000) (imul_py (-9715172941/10000000000) (-9714764763/10000000000) pt138.2 hd48.1 (by norm_num)) (imul_nx (-21722249/10000000000) (21722249/10000000000) pt138.1 hd48.2 (by norm_num)) (by norm_num))
  have hr48 : (-354889327/10000000000) ≤ rr 48 σ t ∧ rr 48 σ t ≤ (-324225813/10000000000) := imul_px (-354889327/10000000000) (-324225813/10000000000) hp48 hc48 (by norm_num)
  have hi48 : (-1405401191/10000000000) ≤ ii 48 σ t ∧ ii 48 σ t ≤ (-55122861/400000000) := imul_px (-1405401191/10000000000) (-55122861/400000000) hp48 hs48 (by norm_num)
  have hS48 : (-26294032617/5000000000) ≤ SR 48 σ t ∧ SR 48 σ t ≤ (-25450394631/5000000000) := SR_step 47 hS47 hr48 (by norm_num)
  have hI48 : (-853968421/2000000000) ≤ SI 48 σ t ∧ SI 48 σ t ≤ (-64291831/250000000) := SI_step 47 hI47 hi48 (by norm_num)
  have hL49 := logb49
  have hp49 : (1180291/8388608) ≤ (((49:ℕ)):ℝ)^(-σ) ∧ (((49:ℕ)):ℝ)^(-σ) ≤ (599187/4194304) := rpow_mid 49 (by norm_num) rp142 rp143 h1 h2
  have hx49 : (588219/131072) ≤ t * Real.log (((49:ℕ)):ℝ) ∧ t * Real.log (((49:ℕ)):ℝ) ≤ (590661/131072) := imul_nn (588219/131072) (590661/131072) hT hL49 (by norm_num)
  have hd49 := dtrig _ (4605/1024) (1221/131072) (by norm_num) hx49
  have hc49 : (-2227591293/10000000000) ≤ Real.cos (t * Real.log (((49:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((49:ℕ)):ℝ)) ≤ (-2045490971/10000000000) := cos_encl2 _ (4605/1024) (isub (-2227591293/10000000000) (-2045490971/10000000000) (imul_py (-427317497/2000000000) (-2136494779/10000000000) pt141.1 hd49.1 (by norm_num)) (imul_nx (-2843869/312500000) (2843869/312500000) pt141.2 hd49.2 (by norm_num)) (by norm_num))
  have hs49 : (-4894493469/5000000000) ≤ Real.sin (t * Real.log (((49:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((49:ℕ)):ℝ)) ≤ (-4874378171/5000000000) := sin_encl2 _ (4605/1024) (iadd (-4894493469/5000000000) (-4874378171/5000000000) (imul_py (-9769083577/10000000000) (-9768659703/10000000000) pt141.2 hd49.1 (by norm_num)) (imul_nx (-19903361/10000000000) (19903361/10000000000) pt141.1 hd49.2 (by norm_num)) (by norm_num))
  have hr49 : (-318227707/10000000000) ≤ rr 49 σ t ∧ rr 49 σ t ≤ (-287803957/10000000000) := imul_px (-318227707/10000000000) (-287803957/10000000000) hp49 hc49 (by norm_num)
  have hi49 : (-1398428373/10000000000) ≤ ii 49 σ t ∧ ii 49 σ t ≤ (-685833059/5000000000) := imul_px (-1398428373/10000000000) (-685833059/5000000000) hp49 hs49 (by norm_num)
  have hS49 : (-52906292941/10000000000) ≤ SR 49 σ t ∧ SR 49 σ t ≤ (-51188593219/10000000000) := SR_step 48 hS48 hr49 (by norm_num)
  have hI49 : (-2834135239/5000000000) ≤ SI 49 σ t ∧ SI 49 σ t ≤ (-1971669679/5000000000) := SI_step 48 hI48 hi49 (by norm_num)
  have hL50 := logb50
  have hp50 : (73021/524288) ≤ (((50:ℕ)):ℝ)^(-σ) ∧ (((50:ℕ)):ℝ)^(-σ) ≤ (2372659/16777216) := rpow_mid 50 (by norm_num) rp145 rp146 h1 h2
  have hx50 : (4729759/1048576) ≤ t * Real.log (((50:ℕ)):ℝ) ∧ t * Real.log (((50:ℕ)):ℝ) ≤ (4749409/1048576) := imul_nn (4729759/1048576) (4749409/1048576) hT hL50 (by norm_num)
  have hd50 := dtrig _ (9257/2048) (9825/1048576) (by norm_num) hx50
  have hc50 : (-62619433/312500000) ≤ Real.cos (t * Real.log (((50:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((50:ℕ)):ℝ)) ≤ (-909898827/5000000000) := cos_encl2 _ (9257/2048) (isub (-62619433/312500000) (-909898827/5000000000) (imul_py (-955925859/5000000000) (-119485487/625000000) pt144.1 hd50.1 (by norm_num)) (imul_nx (-45985069/5000000000) (45985069/5000000000) pt144.2 hd50.2 (by norm_num)) (by norm_num))
  have hs50 : (-9833453639/10000000000) ≤ Real.sin (t * Real.log (((50:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((50:ℕ)):ℝ)) ≤ (-4898597617/5000000000) := sin_encl2 _ (9257/2048) (iadd (-9833453639/10000000000) (-4898597617/5000000000) (imul_py (-4907769937/5000000000) (-9815108999/10000000000) pt144.2 hd50.1 (by norm_num)) (imul_nx (-3582753/2000000000) (3582753/2000000000) pt144.1 hd50.2 (by norm_num)) (by norm_num))
  have hr50 : (-283383487/10000000000) ≤ rr 50 σ t ∧ rr 50 σ t ≤ (-15840941/625000000) := imul_px (-283383487/10000000000) (-15840941/625000000) hp50 hc50 (by norm_num)
  have hi50 : (-695330867/5000000000) ≤ ii 50 σ t ∧ ii 50 σ t ≤ (-682259553/5000000000) := imul_px (-695330867/5000000000) (-682259553/5000000000) hp50 hs50 (by norm_num)
  have hS50 : (-13297419107/2500000000) ≤ SR 50 σ t ∧ SR 50 σ t ≤ (-2057681931/400000000) := SR_step 49 hS49 hr50 (by norm_num)
  have hI50 : (-1764733053/2500000000) ≤ SI 50 σ t ∧ SI 50 σ t ≤ (-165870577/312500000) := SI_step 49 hI49 hi50 (by norm_num)
  have hL51 := logb51
  have hp51 : (2313471/16777216) ≤ (((51:ℕ)):ℝ)^(-σ) ∧ (((51:ℕ)):ℝ)^(-σ) ≤ (2349283/16777216) := rpow_mid 51 (by norm_num) rp148 rp149 h1 h2
  have hx51 : (4753845/1048576) ≤ t * Real.log (((51:ℕ)):ℝ) ∧ t * Real.log (((51:ℕ)):ℝ) ≤ (4773451/1048576) := imul_nn (4753845/1048576) (4773451/1048576) hT hL51 (by norm_num)
  have hd51 := dtrig _ (1163/256) (9803/1048576) (by norm_num) hx51
  have hc51 : (-1778259273/10000000000) ≤ Real.cos (t * Real.log (((51:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((51:ℕ)):ℝ)) ≤ (-1593885213/10000000000) := cos_encl2 _ (1163/256) (isub (-1778259273/10000000000) (-1593885213/10000000000) (imul_py (-843054543/5000000000) (-8430177/50000000) pt147.1 hd51.1 (by norm_num)) (imul_nx (-92150187/10000000000) (92150187/10000000000) pt147.2 hd51.2 (by norm_num)) (by norm_num))
  have hs51 : (-1974518019/2000000000) ≤ Real.sin (t * Real.log (((51:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((51:ℕ)):ℝ)) ≤ (-1968126583/2000000000) := sin_encl2 _ (1163/256) (iadd (-1974518019/2000000000) (-1968126583/2000000000) (imul_py (-9856826881/10000000000) (-9856396129/10000000000) pt147.2 hd51.1 (by norm_num)) (imul_nx (-7881607/5000000000) (7881607/5000000000) pt147.1 hd51.2 (by norm_num)) (by norm_num))
  have hr51 : (-31125801/1250000000) ≤ rr 51 σ t ∧ rr 51 σ t ≤ (-219786597/10000000000) := imul_px (-31125801/1250000000) (-219786597/10000000000) hp51 hc51 (by norm_num)
  have hi51 : (-138244081/1000000000) ≤ ii 51 σ t ∧ ii 51 σ t ≤ (-1356960467/10000000000) := imul_px (-138244081/1000000000) (-1356960467/10000000000) hp51 hs51 (by norm_num)
  have hS51 : (-13359670709/2500000000) ≤ SR 51 σ t ∧ SR 51 σ t ≤ (-6457729359/1250000000) := SR_step 50 hS50 hr51 (by norm_num)
  have hI51 : (-4220686511/5000000000) ≤ SI 51 σ t ∧ SI 51 σ t ≤ (-6664818931/10000000000) := SI_step 50 hI50 hi51 (by norm_num)
  have hL52 := logb52
  have hp52 : (2290945/16777216) ≤ (((52:ℕ)):ℝ)^(-σ) ∧ (((52:ℕ)):ℝ)^(-σ) ≤ (290823/2097152) := rpow_mid 52 (by norm_num) rp151 rp152 h1 h2
  have hx52 : (4777375/1048576) ≤ t * Real.log (((52:ℕ)):ℝ) ∧ t * Real.log (((52:ℕ)):ℝ) ≤ (4797025/1048576) := imul_nn (4777375/1048576) (4797025/1048576) hT hL52 (by norm_num)
  have hd52 := dtrig _ (4675/1024) (9825/1048576) (by norm_num) hx52
  have hc52 : (-389249337/2500000000) ≤ Real.cos (t * Real.log (((52:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((52:ℕ)):ℝ)) ≤ (-685778017/5000000000) := cos_encl2 _ (4675/1024) (isub (-389249337/2500000000) (-685778017/5000000000) (imul_py (-1464308831/10000000000) (-1464244551/10000000000) pt150.1 hd52.1 (by norm_num)) (imul_nx (-92688517/10000000000) (92688517/10000000000) pt150.2 hd52.2 (by norm_num)) (by norm_num))
  have hs52 : (-9905929393/10000000000) ≤ Real.sin (t * Real.log (((52:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((52:ℕ)):ℝ)) ≤ (-9878054443/10000000000) := sin_encl2 _ (4675/1024) (iadd (-9905929393/10000000000) (-9878054443/10000000000) (imul_py (-4946104519/5000000000) (-4945887399/5000000000) pt150.2 hd52.1 (by norm_num)) (imul_nx (-2744071/2000000000) (2744071/2000000000) pt150.1 hd52.2 (by norm_num)) (by norm_num))
  have hr52 : (-215916939/10000000000) ≤ rr 52 σ t ∧ rr 52 σ t ≤ (-187287297/10000000000) := imul_px (-215916939/10000000000) (-187287297/10000000000) hp52 hc52 (by norm_num)
  have hi52 : (-343426717/2500000000) ≤ ii 52 σ t ∧ ii 52 σ t ≤ (-674428923/5000000000) := imul_px (-343426717/2500000000) (-674428923/5000000000) hp52 hs52 (by norm_num)
  have hS52 : (-2146183991/400000000) ≤ SR 52 σ t ∧ SR 52 σ t ≤ (-51849122169/10000000000) := SR_step 51 hS51 hr52 (by norm_num)
  have hI52 : (-981507989/1000000000) ≤ SI 52 σ t ∧ SI 52 σ t ≤ (-8013676777/10000000000) := SI_step 51 hI51 hi52 (by norm_num)
  have hL53 := logb53
  have hp53 : (567265/4194304) ≤ (((53:ℕ)):ℝ)^(-σ) ∧ (((53:ℕ)):ℝ)^(-σ) ≤ (1152265/8388608) := rpow_mid 53 (by norm_num) rp154 rp155 h1 h2
  have hx53 : (4800329/1048576) ≤ t * Real.log (((53:ℕ)):ℝ) ∧ t * Real.log (((53:ℕ)):ℝ) ≤ (4820151/1048576) := imul_nn (4800329/1048576) (4820151/1048576) hT hL53 (by norm_num)
  have hd53 := dtrig _ (9395/2048) (9911/1048576) (by norm_num) hx53
  have hc53 : (-20943689/156250000) ≤ Real.cos (t * Real.log (((53:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((53:ℕ)):ℝ)) ≤ (-144097213/1250000000) := cos_encl2 _ (9395/2048) (isub (-20943689/156250000) (-144097213/1250000000) (imul_py (-1246614743/10000000000) (-1246559057/10000000000) pt153.1 hd53.1 (by norm_num)) (imul_nx (-93781353/10000000000) (93781353/10000000000) pt153.2 hd53.2 (by norm_num)) (by norm_num))
  have hs53 : (-9933776169/10000000000) ≤ Real.sin (t * Real.log (((53:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((53:ℕ)):ℝ)) ≤ (-9909767291/10000000000) := sin_encl2 _ (9395/2048) (iadd (-9933776169/10000000000) (-9909767291/10000000000) (imul_py (-9921993333/10000000000) (-9921550127/10000000000) pt153.2 hd53.1 (by norm_num)) (imul_nx (-2945709/2500000000) (2945709/2500000000) pt153.1 hd53.2 (by norm_num)) (by norm_num))
  have hr53 : (-23014717/1250000000) ≤ rr 53 σ t ∧ rr 53 σ t ≤ (-155909167/10000000000) := imul_px (-23014717/1250000000) (-155909167/10000000000) hp53 hc53 (by norm_num)
  have hi53 : (-1364510369/10000000000) ≤ ii 53 σ t ∧ ii 53 σ t ≤ (-1340261493/10000000000) := imul_px (-1364510369/10000000000) (-1340261493/10000000000) hp53 hs53 (by norm_num)
  have hS53 : (-53838717511/10000000000) ≤ SR 53 σ t ∧ SR 53 σ t ≤ (-6500628917/1250000000) := SR_step 52 hS52 hr53 (by norm_num)
  have hI53 : (-11179590259/10000000000) ≤ SI 53 σ t ∧ SI 53 σ t ≤ (-935393827/1000000000) := SI_step 52 hI52 hi53 (by norm_num)
  have e1 := imul_nx (12899685507/5000000000) (6729839689/2500000000) hM hS53 (by norm_num)
  have e2 := imul_px (-12943869347/10000000000) (-10786260067/10000000000) hT hI53 (by norm_num)
  have e3 := icmul (-1219780001/1250000000) (-8263185851/10000000000) (((53:ℕ)):ℝ) (by positivity) hr53 (by norm_num)
  have hPR : (3097261659/10000000000) ≤ PRe 53 σ t ∧ PRe 53 σ t ≤ (3934956419/5000000000) := iadd (3097261659/10000000000) (3934956419/5000000000) (iadd (12855501667/10000000000) (16133098689/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-62335140119/10000000000) (-59968301759/10000000000) hT hS53 (by norm_num)
  have f2 := imul_nx (4640430313/10000000000) (558979513/1000000000) hM hI53 (by norm_num)
  have f3 := icmul (-72319049557/10000000000) (-71033859129/10000000000) (((53:ℕ)):ℝ) (by positivity) hi53 (by norm_num)
  have hPI : (77723097/250000000) ≤ PIm 53 σ t ∧ PIm 53 σ t ≤ (1542063497/2000000000) := isub (77723097/250000000) (1542063497/2000000000) (isub (-67924935249/10000000000) (-8076091509/1250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3097261659/10000000000)^2 ≤ PRe 53 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (77723097/250000000)^2 ≤ PIm 53 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 53 σ t (1/2) (129/256) (741/640) (1152265/8388608) (3097261659/10000000000) (77723097/250000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp53.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx1 (σ t : ℝ) (h1 : (129/256) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (369/320) ≤ t) (h4 : t ≤ (741/640)) : ZC σ t := by
  refine ⟨44, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (369/320) ≤ t ∧ t ≤ (741/640) := ⟨h3, h4⟩
  have hM : (-127/256) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1478901/2097152) := rpow_mid 2 (by norm_num) rp156 rp157 h1 h2
  have hx2 : (837841/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (841519/1048576) := imul_nn (837841/1048576) (841519/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (205/256) (1839/1048576) (by norm_num) hx2
  have hc2 : (1737214833/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (871756401/1250000000) := cos_encl2 _ (205/256) (isub (1737214833/2500000000) (871756401/1250000000) (imul_nn (1740362479/2500000000) (435091289/625000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-1573823/1250000000) (1573823/1250000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (179169541/250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (17978027/25000000) := sin_encl2 _ (205/256) (iadd (179169541/250000000) (17978027/25000000) (imul_nn (7178990699/10000000000) (7179001741/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-12209059/10000000000) (12209059/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4887048269/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2459032847/5000000000) := imul_nn (4887048269/10000000000) (2459032847/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (2520155189/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2535602771/5000000000) := imul_nn (2520155189/5000000000) (2535602771/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (14887048269/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7459032847/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2520155189/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2535602771/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9644853/16777216) := rpow_mid 3 (by norm_num) rp158 rp159 h1 h2
  have hx3 : (1328375/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1334025/1048576) := imul_nn (1328375/1048576) (1334025/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (325/256) (2825/1048576) (by norm_num) hx3
  have hc3 : (588309351/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2993013353/10000000000) := cos_encl2 _ (325/256) (isub (588309351/2000000000) (2993013353/10000000000) (imul_nn (2967274669/10000000000) (2967285439/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-12863957/5000000000) (12863957/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9541589779/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (597350809/625000000) := sin_encl2 _ (325/256) (iadd (9541589779/10000000000) (597350809/625000000) (imul_nn (298424501/312500000) (9549618691/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-7994253/10000000000) (7994253/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1683788449/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (860308821/5000000000) := imul_nn (1683788449/10000000000) (860308821/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (2730879363/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (686807721/1250000000) := imul_nn (2730879363/5000000000) (686807721/1250000000) hp3 hs3 (by norm_num)
  have hS3 : (8285418359/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (2079835417/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (656379319/625000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1056566731/1000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8343307/16777216) := rpow_mid 4 (by norm_num) rp160 rp161 h1 h2
  have hx4 : (838111/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (841761/524288) := imul_nn (838111/524288) (841761/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3281/2048) (1825/524288) (by norm_num) hx4
  have hc4 : (-21705361/625000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-55539931/2000000000) := cos_encl2 _ (3281/2048) (isub (-21705361/625000000) (-55539931/2000000000) (imul_py (-312493663/10000000000) (-39061471/1250000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-34792113/10000000000) (34792113/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4996983937/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2499050989/2500000000) := sin_encl2 _ (3281/2048) (iadd (4996983937/5000000000) (2499050989/2500000000) (imul_nn (9995055637/10000000000) (9995116193/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_nx (-1087763/10000000000) (1087763/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-34541033/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-27470821/2000000000) := imul_px (-34541033/2000000000) (-27470821/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (988631057/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (621388841/1250000000) := imul_nn (988631057/2000000000) (621388841/1250000000) hp4 hs4 (by norm_num)
  have hS4 : (16398131553/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (16501329231/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (15445224389/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7768389019/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7455979/16777216) := rpow_mid 5 (by norm_num) rp162 rp163 h1 h2
  have hx5 : (973017/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (977191/524288) := imul_nn (973017/524288) (977191/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3809/2048) (2087/524288) (by norm_num) hx5
  have hc5 : (-2888734967/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2812402759/10000000000) := cos_encl2 _ (3809/2048) (isub (-2888734967/10000000000) (-2812402759/10000000000) (imul_py (-712645039/2500000000) (-285055757/1000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-38154811/10000000000) (38154811/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9573679583/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9596449773/10000000000) := sin_encl2 _ (3809/2048) (iadd (9573679583/10000000000) (9596449773/10000000000) (imul_nn (9585026707/10000000000) (9585102649/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-2836781/2500000000) (2836781/2500000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-1283785537/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-621014437/5000000000) := imul_px (-1283785537/10000000000) (-621014437/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (1056995343/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2132383823/5000000000) := imul_nn (1056995343/2500000000) (2132383823/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (472323313/312500000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (15259300357/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (19673205761/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (4950386421/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6801501/16777216) := rpow_mid 6 (by norm_num) rp164 rp165 h1 h2
  have hx6 : (1083233/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1087647/524288) := imul_nn (1083233/524288) (1087647/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (265/128) (2207/524288) (by norm_num) hx6
  have hc6 : (-2413480303/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-950602929/2000000000) := cos_encl2 _ (265/128) (isub (-2413480303/5000000000) (-950602929/2000000000) (imul_py (-2395004423/5000000000) (-957993281/2000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-461897/125000000) (461897/125000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4378951387/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (2199576953/2500000000) := sin_encl2 _ (265/128) (iadd (4378951387/5000000000) (2199576953/2500000000) (imul_nn (1755613281/2000000000) (8778144181/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-20163631/10000000000) (20163631/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-244606863/1250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1913436447/10000000000) := imul_px (-244606863/1250000000) (-1913436447/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (3525697189/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (713368647/2000000000) := imul_nn (3525697189/10000000000) (713368647/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (1644686389/1250000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1334586391/1000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (463978059/200000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (23368388919/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (786647/2097152) := rpow_mid 7 (by norm_num) rp166 rp167 h1 h2
  have hx7 : (588219/262144) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (590661/262144) := imul_nn (588219/262144) (590661/262144) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4605/2048) (1221/262144) (by norm_num) hx7
  have hc7 : (-252264617/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-6233980429/10000000000) := cos_encl2 _ (4605/2048) (isub (-252264617/400000000) (-6233980429/10000000000) (imul_py (-195947873/312500000) (-3135131959/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-36283489/10000000000) (36283489/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (7760635269/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (781913099/1000000000) := sin_encl2 _ (4605/2048) (iadd (7760635269/10000000000) (781913099/1000000000) (imul_nn (7789840879/10000000000) (389496269/500000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-2920561/1000000000) (2920561/1000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-2365627339/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1160336457/5000000000) := imul_px (-2365627339/10000000000) (-1160336457/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (1444494113/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2932975739/10000000000) := imul_nn (1444494113/5000000000) (2932975739/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (10791863773/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2756297749/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3260986397/1250000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (13150682329/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2941829/8388608) := rpow_mid 8 (by norm_num) rp168 rp169 h1 h2
  have hx8 : (1257167/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1262385/524288) := imul_nn (1257167/524288) (1262385/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4921/2048) (2609/524288) (by norm_num) hx8
  have hc8 : (-3713272861/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1471887303/2000000000) := cos_encl2 _ (4921/2048) (isub (-3713272861/5000000000) (-1471887303/2000000000) (imul_py (-924129611/1250000000) (-7392945349/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-16754417/5000000000) (16754417/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (6696848383/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (6770511293/10000000000) := sin_encl2 _ (4921/2048) (iadd (6696848383/10000000000) (6770511293/10000000000) (imul_nn (134672763/200000000) (3366860763/5000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-36789767/10000000000) (36789767/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1302220081/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-6400059/25000000) := imul_px (-1302220081/5000000000) (-6400059/25000000) hp8 hc8 (by norm_num)
  have hi8 : (291192299/1250000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1187186627/5000000000) := imul_nn (291192299/1250000000) (1187186627/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (8187423611/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (2116291849/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (444022337/156250000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (3584467239/1250000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2772307/8388608) := rpow_mid 9 (by norm_num) rp170 rp171 h1 h2
  have hx9 : (1328375/524288) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1334025/524288) := imul_nn (1328375/524288) (1334025/524288) hT hL9 (by norm_num)
  have hd9 := dtrig _ (325/128) (2825/524288) (by norm_num) hx9
  have hc9 : (-8269580251/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4104193497/5000000000) := cos_encl2 _ (325/128) (isub (-8269580251/10000000000) (-4104193497/5000000000) (imul_py (-329561737/400000000) (-411946191/500000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-15268413/5000000000) (15268413/5000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (2811406259/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (2855841503/5000000000) := sin_encl2 _ (325/128) (iadd (2811406259/5000000000) (2855841503/5000000000) (imul_nn (2833603313/5000000000) (2833644449/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-11098527/2500000000) (11098527/2500000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-546594029/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-268956077/1000000000) := imul_px (-546594029/2000000000) (-268956077/1000000000) hp9 hc9 (by norm_num)
  have hi9 : (92118561/500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1887624119/10000000000) := imul_nn (92118561/500000000) (1887624119/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (2727226733/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2887803313/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (7564950197/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (30563362031/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5257919/16777216) := rpow_mid 10 (by norm_num) rp172 rp173 h1 h2
  have hx10 : (2784145/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2795631/1048576) := imul_nn (2784145/1048576) (2795631/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5449/2048) (5743/1048576) (by norm_num) hx10
  have hc10 : (-4445452241/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-1105012071/1250000000) := cos_encl2 _ (5449/2048) (isub (-4445452241/5000000000) (-1105012071/1250000000) (imul_py (-8865567011/10000000000) (-8865434039/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-25337471/10000000000) (25337471/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (2288786903/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2337377879/5000000000) := sin_encl2 _ (5449/2048) (iadd (2288786903/5000000000) (2337377879/5000000000) (imul_nn (578266261/1250000000) (1156549869/2500000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-24278141/5000000000) (24278141/5000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2786377407/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-1372822133/5000000000) := imul_px (-2786377407/10000000000) (-1372822133/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (1421747961/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1465051599/10000000000) := imul_nn (1421747961/10000000000) (1465051599/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2668076059/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (75749059/250000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (31681548749/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (3202841363/1000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5011363/16777216) := rpow_mid 11 (by norm_num) rp174 rp175 h1 h2
  have hx11 : (362375/131072) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (363897/131072) := imul_nn (362375/131072) (363897/131072) hT hL11 (by norm_num)
  have hd11 := dtrig _ (2837/1024) (761/131072) (by norm_num) hx11
  have hc11 : (-934039901/1000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-185962679/200000000) := cos_encl2 _ (2837/1024) (isub (-934039901/1000000000) (-185962679/200000000) (imul_py (-4659672509/5000000000) (-4659593971/5000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-2631749/1250000000) (2631749/1250000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (893024377/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (3680374291/10000000000) := sin_encl2 _ (2837/1024) (iadd (893024377/2500000000) (3680374291/10000000000) (imul_nn (3626205339/10000000000) (181313323/500000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-54107831/10000000000) (54107831/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-1394990981/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2751460703/10000000000) := imul_px (-1394990981/5000000000) (-2751460703/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (528519269/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (274832421/2500000000) := imul_nn (528519269/5000000000) (274832421/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (-121905903/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (278501657/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (32738587287/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (16563871657/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (149887/524288) := rpow_mid 12 (by norm_num) rp176 rp177 h1 h2
  have hx12 : (751077/262144) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (754203/262144) := imul_nn (751077/262144) (754203/262144) hT hL12 (by norm_num)
  have hd12 := dtrig _ (735/256) (1563/262144) (by norm_num) hx12
  have hc12 : (-9652309219/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9620273557/10000000000) := cos_encl2 _ (735/256) (isub (-9652309219/10000000000) (-9620273557/10000000000) (imul_py (-1204547129/1250000000) (-602262859/625000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-15932187/10000000000) (15932187/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (1307309581/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1364788993/5000000000) := sin_encl2 _ (735/256) (iadd (1307309581/5000000000) (1364788993/5000000000) (imul_nn (106882993/400000000) (2672122323/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-57455663/10000000000) (57455663/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2759467453/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2723738643/10000000000) := imul_px (-2759467453/10000000000) (-2723738643/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (370131847/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (780350219/10000000000) := imul_nn (370131847/5000000000) (780350219/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-720343339/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-1222618493/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (33478850981/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (33908093533/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (575847/2097152) := rpow_mid 13 (by norm_num) rp178 rp179 h1 h2
  have hx13 : (775345/262144) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (778575/262144) := imul_nn (775345/262144) (778575/262144) hT hL13 (by norm_num)
  have hd13 := dtrig _ (3035/1024) (1615/262144) (by norm_num) hx13
  have hc13 : (-2463343803/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-983140513/1000000000) := cos_encl2 _ (3035/1024) (isub (-2463343803/2500000000) (-983140513/1000000000) (imul_py (-2460620891/2500000000) (-4921148389/5000000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-85091/78125000) (85091/78125000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (1707242769/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (1828550209/10000000000) := sin_encl2 _ (3035/1024) (iadd (1707242769/10000000000) (1828550209/10000000000) (imul_nn (1767879713/10000000000) (353582653/2000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-3789809/625000000) (3789809/625000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2705591467/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2672643359/10000000000) := imul_px (-2705591467/10000000000) (-2672643359/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (464109757/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (502092911/10000000000) := imul_nn (464109757/10000000000) (502092911/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-5586964823/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1023576069/2000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (16971480369/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (8602546611/2500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1109479/4194304) := rpow_mid 14 (by norm_num) rp180 rp181 h1 h2
  have hx14 : (398865/131072) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (400495/131072) := imul_nn (398865/131072) (400495/131072) hT hL14 (by norm_num)
  have hd14 := dtrig _ (6245/2048) (815/131072) (by norm_num) hx14
  have hc14 : (-9963185231/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9951533621/10000000000) := cos_encl2 _ (6245/2048) (isub (-9963185231/10000000000) (-9951533621/10000000000) (imul_py (-9957455673/10000000000) (-9957263179/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_px (-2864779/5000000000) (2864779/5000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (17190413/200000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (983368519/10000000000) := sin_encl2 _ (6245/2048) (iadd (17190413/200000000) (983368519/10000000000) (imul_nn (921435677/10000000000) (230363373/2500000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-61915027/10000000000) (61915027/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-263546581/1000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-521076637/2000000000) := imul_px (-263546581/1000000000) (-521076637/2000000000) hp14 hc14 (by norm_num)
  have hi14 : (225028697/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (260121041/10000000000) := imul_nn (225028697/10000000000) (260121041/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-8222430633/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-772326353/1000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (6833597887/2000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (6934061497/2000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4241171/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4286279/16777216) := rpow_mid 15 (by norm_num) rp182 rp183 h1 h2
  have hx15 : (3274071/1048576) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (3287721/1048576) := imul_nn (3274071/1048576) (3287721/1048576) hT hL15 (by norm_num)
  have hd15 := dtrig _ (801/256) (6825/1048576) (by norm_num) hx15
  have hc15 : (-10000021001/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-2499539441/2500000000) := cos_encl2 _ (801/256) (isub (-10000021001/10000000000) (-2499539441/2500000000) (imul_py (-9999195287/10000000000) (-4999491739/5000000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-412857/5000000000) (412857/5000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (61774909/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (47985917/2500000000) := sin_encl2 _ (801/256) (iadd (61774909/10000000000) (47985917/2500000000) (imul_nn (15857243/1250000000) (126860633/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_nx (-13016607/2000000000) (13016607/2000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-1277413369/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-2527469203/10000000000) := imul_px (-1277413369/5000000000) (-2527469203/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (7808147/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (49038179/10000000000) := imul_nn (7808147/5000000000) (49038179/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (-10777257371/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-10250732733/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (34183605729/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (33905611/9765625) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (2052213/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2074563/8388608) := rpow_mid 16 (by norm_num) rp184 rp185 h1 h2
  have hx16 : (1676195/524288) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (1683037/524288) := imul_nn (1676195/524288) (1683037/524288) hT hL16 (by norm_num)
  have hd16 := dtrig _ (6561/2048) (3421/524288) (by norm_num) hx16
  have hc16 : (-199696353/200000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-9976516623/10000000000) := cos_encl2 _ (6561/2048) (isub (-199696353/200000000) (-9976516623/10000000000) (imul_py (-9980773373/10000000000) (-99805609/100000000) pt42.1 hd16.1 (by norm_num)) (imul_nx (-4044277/10000000000) (4044277/10000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-684933687/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-110934121/2000000000) := sin_encl2 _ (6561/2048) (iadd (-684933687/10000000000) (-110934121/2000000000) (imul_py (-77476093/1250000000) (-154948887/2500000000) pt42.2 hd16.1 (by norm_num)) (imul_nx (-65124943/10000000000) (65124943/10000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-246931711/1000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-2440683497/10000000000) := imul_px (-246931711/1000000000) (-2440683497/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (-8469451/500000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-135696199/10000000000) := imul_px (-8469451/500000000) (-135696199/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (-13246574481/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-1269141623/1000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (34014216709/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (6916729893/2000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3979993/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (2012145/8388608) := rpow_mid 17 (by norm_num) rp186 rp187 h1 h2
  have hx17 : (3425749/1048576) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (3440171/1048576) := imul_nn (3425749/1048576) (3440171/1048576) hT hL17 (by norm_num)
  have hd17 := dtrig _ (6705/2048) (7211/1048576) (by norm_num) hx17
  have hc17 : (-4960820681/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-618953693/625000000) := cos_encl2 _ (6705/2048) (isub (-4960820681/5000000000) (-618953693/625000000) (imul_py (-9912567423/10000000000) (-9912333027/10000000000) pt45.1 hd17.1 (by norm_num)) (imul_nx (-9073939/10000000000) (9073939/10000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-346910117/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-625636447/5000000000) := sin_encl2 _ (6705/2048) (iadd (-346910117/2500000000) (-625636447/5000000000) (imul_py (-659736141/5000000000) (-32986027/250000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-34084093/5000000000) (34084093/5000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-2379868157/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-2349311223/10000000000) := imul_px (-2379868157/10000000000) (-2349311223/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (-332848291/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-296834549/10000000000) := imul_px (-332848291/10000000000) (-296834549/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (-7813221319/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-15040727453/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (16840684209/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (8571703729/2500000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3866131/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1955017/8388608) := rpow_mid 18 (by norm_num) rp188 rp189 h1 h2
  have hx18 : (3494861/1048576) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (3509299/1048576) := imul_nn (3494861/1048576) (3509299/1048576) hT hL18 (by norm_num)
  have hd18 := dtrig _ (855/256) (7219/1048576) (by norm_num) hx18
  have hc18 : (-4908842419/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-1223791683/1250000000) := cos_encl2 _ (855/256) (isub (-4908842419/5000000000) (-1223791683/1250000000) (imul_py (-2451031331/2500000000) (-4901946489/5000000000) pt48.1 hd18.1 (by norm_num)) (imul_nx (-6779757/5000000000) (6779757/5000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-407409419/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-951002973/5000000000) := sin_encl2 _ (855/256) (iadd (-407409419/2000000000) (-951002973/5000000000) (imul_py (-1969549859/10000000000) (-984751591/5000000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-16874309/2500000000) (16874309/2500000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-11440361/50000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-90243129/400000000) := imul_px (-11440361/50000000) (-90243129/400000000) hp18 hc18 (by norm_num)
  have hi18 : (-47474643/1000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-219148521/5000000000) := imul_px (-47474643/1000000000) (-219148521/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (-8957257419/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-8648402839/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (8301655497/2500000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (16924258937/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1880713/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (237809/1048576) := rpow_mid 19 (by norm_num) rp190 rp191 h1 h2
  have hx19 : (890059/262144) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (893749/262144) := imul_nn (890059/262144) (893749/262144) hT hL19 (by norm_num)
  have hd19 := dtrig _ (871/256) (1845/262144) (by norm_num) hx19
  have hc19 : (-9680110843/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4821791059/5000000000) := cos_encl2 _ (871/256) (isub (-9680110843/10000000000) (-4821791059/5000000000) (imul_py (-9661966133/10000000000) (-2415431707/2500000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-1814471/1000000000) (1814471/1000000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-2646065357/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2509997417/10000000000) := sin_encl2 _ (871/256) (iadd (-2646065357/10000000000) (-2509997417/10000000000) (imul_py (-1289031657/5000000000) (-128899973/500000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-68002043/10000000000) (68002043/10000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-2195374947/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-432415253/2000000000) := imul_px (-2195374947/10000000000) (-432415253/2000000000) hp19 hc19 (by norm_num)
  have hi19 : (-600107343/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-140684389/2500000000) := imul_px (-600107343/10000000000) (-140684389/2500000000) hp19 hs19 (by norm_num)
  have hS19 : (-4021977957/2000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-19458881943/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (6521302929/2000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (16642890159/5000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (916179/4194304) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1853929/8388608) := rpow_mid 20 (by norm_num) rp192 rp193 h1 h2
  have hx20 : (1811077/524288) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (1818491/524288) := imul_nn (1811077/524288) (1818491/524288) hT hL20 (by norm_num)
  have hd20 := dtrig _ (7089/2048) (3707/524288) (by norm_num) hx20
  have hc20 : (-9515109333/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-9470411327/10000000000) := cos_encl2 _ (7089/2048) (isub (-9515109333/10000000000) (-9470411327/10000000000) (imul_py (-4746439487/5000000000) (-4746320843/5000000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-22230359/10000000000) (22230359/10000000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-1605600673/5000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-1538441583/5000000000) := sin_encl2 _ (7089/2048) (iadd (-1605600673/5000000000) (-1538441583/5000000000) (imul_py (-196505097/625000000) (-39300037/125000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-33559897/5000000000) (33559897/5000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-2102892057/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-2068660731/10000000000) := imul_px (-2102892057/10000000000) (-2068660731/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-709693349/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-67209619/1000000000) := imul_px (-709693349/10000000000) (-67209619/1000000000) hp20 hs20 (by norm_num)
  have hS20 : (-11106390921/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-10763771337/5000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (1993551331/625000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1019177629/312500000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3575033/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3617809/16777216) := rpow_mid 21 (by norm_num) rp194 rp195 h1 h2
  have hx21 : (3681251/1048576) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (3696669/1048576) := imul_nn (3681251/1048576) (3696669/1048576) hT hL21 (by norm_num)
  have hd21 := dtrig _ (7205/2048) (7709/1048576) (by norm_num) hx21
  have hc21 : (-1865339371/2000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-185447763/200000000) := cos_encl2 _ (7205/2048) (isub (-1865339371/2000000000) (-185447763/200000000) (imul_py (-1859933633/2000000000) (-232485421/250000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-2702869/1000000000) (2702869/1000000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-3744804691/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-901991333/2500000000) := sin_encl2 _ (7205/2048) (iadd (-3744804691/10000000000) (-901991333/2500000000) (imul_py (-367643469/1000000000) (-3676335333/10000000000) pt57.2 hd21.1 (by norm_num)) (imul_nx (-68370001/10000000000) (68370001/10000000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-251399039/1250000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-39516799/200000000) := imul_px (-251399039/1250000000) (-39516799/200000000) hp21 hc21 (by norm_num)
  have hi21 : (-807523019/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-38440809/500000000) := imul_px (-807523019/10000000000) (-38440809/500000000) hp21 hs21 (by norm_num)
  have hS21 : (-12111987077/5000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-734480707/312500000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (31089298277/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (7961216987/2500000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3491569/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (883497/4194304) := rpow_mid 22 (by norm_num) rp196 rp197 h1 h2
  have hx22 : (934375/262144) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (938265/262144) := imul_nn (934375/262144) (938265/262144) hT hL22 (by norm_num)
  have hd22 := dtrig _ (7315/2048) (1945/262144) (by norm_num) hx22
  have hc22 : (-9119829967/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-1811538941/2000000000) := cos_encl2 _ (7315/2048) (isub (-9119829967/10000000000) (-1811538941/2000000000) (imul_py (-9088887423/10000000000) (-9088637249/10000000000) pt60.1 hd22.1 (by norm_num)) (imul_nx (-1933909/625000000) (1933909/625000000) pt60.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-1059455627/2500000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-1025709037/2500000000) := sin_encl2 _ (7315/2048) (iadd (-1059455627/2500000000) (-1025709037/2500000000) (imul_py (-1042596681/2500000000) (-1042567983/2500000000) pt60.2 hd22.1 (by norm_num)) (imul_nx (-8429473/1250000000) (8429473/1250000000) pt60.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-1921020131/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-1885030629/10000000000) := imul_px (-1921020131/10000000000) (-1885030629/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-89266383/1000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-426928267/5000000000) := imul_px (-89266383/1000000000) (-426928267/5000000000) hp22 hs22 (by norm_num)
  have hS22 : (-5228998857/2000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-25388413253/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (30196634447/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (15495505707/5000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (853409/4194304) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (863927/4194304) := rpow_mid 23 (by norm_num) rp198 rp199 h1 h2
  have hx23 : (236953/65536) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (237927/65536) := imul_nn (236953/65536) (237927/65536) hT hL23 (by norm_num)
  have hd23 := dtrig _ (1855/512) (487/65536) (by norm_num) hx23
  have hc23 : (-4448817663/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-4414284539/5000000000) := cos_encl2 _ (1855/512) (isub (-4448817663/5000000000) (-4414284539/5000000000) (imul_py (-110790307/125000000) (-2215744961/2500000000) pt63.1 hd23.1 (by norm_num)) (imul_nx (-17205383/5000000000) (17205383/5000000000) pt63.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-469654863/1000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-4564694993/10000000000) := sin_encl2 _ (1855/512) (iadd (-469654863/1000000000) (-4564694993/10000000000) (imul_py (-4630685739/10000000000) (-1157639471/2500000000) pt63.2 hd23.1 (by norm_num)) (imul_nx (-65862891/10000000000) (65862891/10000000000) pt63.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-1832701539/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-1796336247/10000000000) := imul_px (-1832701539/10000000000) (-1796336247/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-193475493/2000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-464385961/5000000000) := imul_px (-193475493/2000000000) (-464385961/5000000000) hp23 hs23 (by norm_num)
  have hS23 : (-1748605989/625000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-54369499/20000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (14614628491/5000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (7515559873/2500000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3340651/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (1691193/8388608) := rpow_mid 24 (by norm_num) rp200 rp201 h1 h2
  have hx24 : (3842709/1048576) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (3858795/1048576) := imul_nn (3842709/1048576) (3858795/1048576) hT hL24 (by norm_num)
  have hd24 := dtrig _ (7521/2048) (8043/1048576) (by norm_num) hx24
  have hc24 : (-2165749949/2500000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (-8585091229/10000000000) := cos_encl2 _ (7521/2048) (isub (-2165749949/2500000000) (-8585091229/10000000000) (imul_py (-2156043091/2500000000) (-8623918661/10000000000) pt66.1 hd24.1 (by norm_num)) (imul_nx (-4853429/1250000000) (4853429/1250000000) pt66.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24 : (-1025626363/2000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (-2497840577/5000000000) := sin_encl2 _ (7521/2048) (iadd (-1025626363/2000000000) (-2497840577/5000000000) (imul_py (-5061980941/10000000000) (-1265458007/2500000000) pt66.2 hd24.1 (by norm_num)) (imul_nx (-33075437/5000000000) (33075437/5000000000) pt66.1 hd24.2 (by norm_num)) (by norm_num))
  have hr24 : (-174651201/1000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (-1709448909/10000000000) := imul_px (-174651201/1000000000) (-1709448909/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (-1033861713/10000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (-994731619/10000000000) := imul_px (-1033861713/10000000000) (-994731619/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (-14862103917/5000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (-28894198409/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (28195395269/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (29067507873/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (204507/1048576) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (3313519/16777216) := rpow_mid 25 (by norm_num) rp202 rp203 h1 h2
  have hx25 : (3891917/1048576) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (3907891/1048576) := imul_nn (3891917/1048576) (3907891/1048576) hT hL25 (by norm_num)
  have hd25 := dtrig _ (7617/2048) (7987/1048576) (by norm_num) hx25
  have hc25 : (-336763947/400000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (-2083917489/2500000000) := cos_encl2 _ (7617/2048) (isub (-336763947/400000000) (-2083917489/2500000000) (imul_py (-8377505829/10000000000) (-4188631401/5000000000) pt69.1 hd25.1 (by norm_num)) (imul_nx (-20796423/5000000000) (20796423/5000000000) pt69.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25 : (-1381085547/2500000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (-539656091/1000000000) := sin_encl2 _ (7617/2048) (iadd (-1381085547/2500000000) (-539656091/1000000000) (imul_py (-5460530753/10000000000) (-1092074469/2000000000) pt69.2 hd25.1 (by norm_num)) (imul_nx (-12762287/2000000000) (12762287/2000000000) pt69.1 hd25.2 (by norm_num)) (by norm_num))
  have hr25 : (-1662781443/10000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (-162573133/1000000000) := imul_px (-1662781443/10000000000) (-162573133/1000000000) hp25 hc25 (by norm_num)
  have hi25 : (-545531893/5000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (-52625393/500000000) := imul_px (-545531893/5000000000) (-52625393/500000000) hp25 hs25 (by norm_num)
  have hS25 : (-31386989277/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (-30519929739/10000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (27104331483/10000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (28015000013/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (3207587/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (3248675/16777216) := rpow_mid 26 (by norm_num) rp204 rp205 h1 h2
  have hx26 : (984873/262144) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (988887/262144) := imul_nn (984873/262144) (988887/262144) hT hL26 (by norm_num)
  have hd26 := dtrig _ (3855/1024) (2007/262144) (by norm_num) hx26
  have hc26 : (-8165666237/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-4038039293/5000000000) := cos_encl2 _ (3855/1024) (isub (-8165666237/10000000000) (-4038039293/5000000000) (imul_py (-8120991417/10000000000) (-4060376703/5000000000) pt72.1 hd26.1 (by norm_num)) (imul_nx (-2233741/500000000) (2233741/500000000) pt72.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26 : (-1474342477/2500000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (-1154569737/2000000000) := sin_encl2 _ (3855/1024) (iadd (-1474342477/2500000000) (-1154569737/2000000000) (imul_py (-2917597403/5000000000) (-5835023787/10000000000) pt72.2 hd26.1 (by norm_num)) (imul_nx (-31087551/5000000000) (31087551/5000000000) pt72.1 hd26.2 (by norm_num)) (by norm_num))
  have hr26 : (-1581167923/10000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-193005239/1250000000) := imul_px (-1581167923/10000000000) (-193005239/1250000000) hp26 hc26 (by norm_num)
  have hi26 : (-71371489/625000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (-137961763/1250000000) := imul_px (-71371489/625000000) (-137961763/1250000000) hp26 hs26 (by norm_num)
  have hS26 : (-82420393/25000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (-32063971651/10000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (25962387659/10000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (26911305909/10000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (3146699/16777216) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (3187477/16777216) := rpow_mid 27 (by norm_num) rp206 rp207 h1 h2
  have hx27 : (1992425/524288) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (2000663/524288) := imul_nn (1992425/524288) (2000663/524288) hT hL27 (by norm_num)
  have hd27 := dtrig _ (7799/2048) (4119/524288) (by norm_num) hx27
  have hc27 : (-7908395801/10000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-7811009407/10000000000) := cos_encl2 _ (7799/2048) (isub (-7908395801/10000000000) (-7811009407/10000000000) (imul_py (-7859823887/10000000000) (-7859581321/10000000000) pt75.1 hd27.1 (by norm_num)) (imul_nx (-24285957/5000000000) (24285957/5000000000) pt75.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27 : (-780529817/1250000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (-6120548381/10000000000) := sin_encl2 _ (7799/2048) (iadd (-780529817/1250000000) (-6120548381/10000000000) (imul_py (-6182488859/10000000000) (-3091149029/5000000000) pt75.2 hd27.1 (by norm_num)) (imul_nx (-61749677/10000000000) (61749677/10000000000) pt75.1 hd27.2 (by norm_num)) (by norm_num))
  have hr27 : (-1502503737/10000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-732508167/5000000000) := imul_px (-1502503737/10000000000) (-732508167/5000000000) hp27 hc27 (by norm_num)
  have hi27 : (-1186333103/10000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (-573978527/5000000000) := imul_px (-1186333103/10000000000) (-573978527/5000000000) hp27 hs27 (by norm_num)
  have hS27 : (-34470660937/10000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (-6705797597/2000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (6194013639/2500000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (5152669771/2000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (3089119/16777216) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (782399/4194304) := rpow_mid 28 (by norm_num) rp208 rp209 h1 h2
  have hx28 : (2014381/524288) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (2022739/524288) := imul_nn (2014381/524288) (2022739/524288) hT hL28 (by norm_num)
  have hd28 := dtrig _ (7885/2048) (4179/524288) (by norm_num) hx28
  have hc28 : (-119456581/156250000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-7541247957/10000000000) := cos_encl2 _ (7885/2048) (isub (-119456581/156250000) (-7541247957/10000000000) (imul_py (-379667759/500000000) (-7593113961/10000000000) pt78.1 hd28.1 (by norm_num)) (imul_nx (-12966501/2500000000) (12966501/2500000000) pt78.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28 : (-1641879533/2500000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (-6446261041/10000000000) := sin_encl2 _ (7885/2048) (iadd (-1641879533/2500000000) (-6446261041/10000000000) (imul_py (-6506992941/10000000000) (-813348279/1250000000) pt78.2 hd28.1 (by norm_num)) (imul_nx (-60525191/10000000000) (60525191/10000000000) pt78.1 hd28.2 (by norm_num)) (by norm_num))
  have hr28 : (-142612777/1000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-1388538619/10000000000) := imul_px (-142612777/1000000000) (-1388538619/10000000000) hp28 hc28 (by norm_num)
  have hi28 : (-245018941/2000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (-1186923233/10000000000) := imul_px (-245018941/2000000000) (-1186923233/10000000000) hp28 hs28 (by norm_num)
  have hS28 : (-35896788707/10000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (-8729381651/2500000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (23550959851/10000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (12288212811/5000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (3034559/16777216) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (3074743/16777216) := rpow_mid 29 (by norm_num) rp210 rp211 h1 h2
  have hx29 : (4071151/1048576) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (4088081/1048576) := imul_nn (4071151/1048576) (4088081/1048576) hT hL29 (by norm_num)
  have hd29 := dtrig _ (249/64) (8465/1048576) (by norm_num) hx29
  have hc29 : (-3689225839/5000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-7268272011/10000000000) := cos_encl2 _ (249/64) (isub (-3689225839/5000000000) (-7268272011/10000000000) (imul_py (-1464696233/2000000000) (-1830810631/2500000000) pt81.1 hd29.1 (by norm_num)) (imul_nx (-54970513/10000000000) (54970513/10000000000) pt81.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29 : (-1373685117/2000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (-6749960923/10000000000) := sin_encl2 _ (249/64) (iadd (-1373685117/2000000000) (-6749960923/10000000000) (imul_py (-6809304197/10000000000) (-6809082311/10000000000) pt81.2 hd29.1 (by norm_num)) (imul_nx (-14780347/2500000000) (14780347/2500000000) pt81.1 hd29.2 (by norm_num)) (by norm_num))
  have hr29 : (-676120599/5000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-1314640059/10000000000) := imul_px (-676120599/5000000000) (-1314640059/10000000000) hp29 hc29 (by norm_num)
  have hi29 : (-314692311/2500000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (-1220891157/10000000000) := imul_px (-314692311/2500000000) (-1220891157/10000000000) hp29 hs29 (by norm_num)
  have hS29 : (-7449805981/2000000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (-36232166663/10000000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (22292190607/10000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (4671106893/2000000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (745691/4194304) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (1511331/8388608) := rpow_mid 30 (by norm_num) rp212 rp213 h1 h2
  have hx30 : (4112521/1048576) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (4129655/1048576) := imul_nn (4112521/1048576) (4129655/1048576) hT hL30 (by norm_num)
  have hd30 := dtrig _ (8049/2048) (8567/1048576) (by norm_num) hx30
  have hc30 : (-1776616531/2500000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-6990320403/10000000000) := cos_encl2 _ (8049/2048) (isub (-1776616531/2500000000) (-6990320403/10000000000) (imul_py (-881063861/1250000000) (-7048275639/10000000000) pt84.1 hd30.1 (by norm_num)) (imul_nx (-14488809/2500000000) (14488809/2500000000) pt84.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30 : (-1787785061/2500000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-351786451/500000000) := sin_encl2 _ (8049/2048) (iadd (-1787785061/2500000000) (-351786451/500000000) (imul_py (-443347063/625000000) (-221666133/312500000) pt84.2 hd30.1 (by norm_num)) (imul_nx (-14396809/2500000000) (14396809/2500000000) pt84.1 hd30.2 (by norm_num)) (by norm_num))
  have hr30 : (-1280334301/10000000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-621392609/5000000000) := imul_px (-1280334301/10000000000) (-621392609/5000000000) hp30 hc30 (by norm_num)
  have hi30 : (-1288383/10000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-1250858261/10000000000) := imul_px (-1288383/10000000) (-1250858261/10000000000) hp30 hs30 (by norm_num)
  have hS30 : (-19264682103/5000000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-37474951881/10000000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (21003807607/10000000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (5526169051/2500000000) := SI_step 29 hI29 hi30 (by norm_num)
  have hL31 := logb31
  have hp31 : (2933509/16777216) ≤ (((31:ℕ)):ℝ)^(-σ) ∧ (((31:ℕ)):ℝ)^(-σ) ≤ (2973129/16777216) := rpow_mid 31 (by norm_num) rp214 rp215 h1 h2
  have hx31 : (518997/131072) ≤ t * Real.log (((31:ℕ)):ℝ) ∧ t * Real.log (((31:ℕ)):ℝ) ≤ (521131/131072) := imul_nn (518997/131072) (521131/131072) hT hL31 (by norm_num)
  have hd31 := dtrig _ (4063/1024) (1067/131072) (by norm_num) hx31
  have hc31 : (-6836753021/10000000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ≤ (-6716805441/10000000000) := cos_encl2 _ (4063/1024) (isub (-6836753021/10000000000) (-6716805441/10000000000) (imul_py (-3388445753/5000000000) (-1694166739/2500000000) pt87.1 hd31.1 (by norm_num)) (imul_nx (-11972303/2000000000) (11972303/2000000000) pt87.2 hd31.2 (by norm_num)) (by norm_num))
  have hs31 : (-7408652711/10000000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ≤ (-3649036809/5000000000) := sin_encl2 _ (4063/1024) (iadd (-7408652711/10000000000) (-3649036809/5000000000) (imul_py (-114898203/156250000) (-7353241337/10000000000) pt87.2 hd31.1 (by norm_num)) (imul_nx (-55167719/10000000000) (55167719/10000000000) pt87.1 hd31.2 (by norm_num)) (by norm_num))
  have hr31 : (-605778357/5000000000) ≤ rr 31 σ t ∧ rr 31 σ t ≤ (-293609637/2500000000) := imul_px (-605778357/5000000000) (-293609637/2500000000) hp31 hc31 (by norm_num)
  have hi31 : (-328226093/2500000000) ≤ ii 31 σ t ∧ ii 31 σ t ≤ (-319018433/2500000000) := imul_px (-328226093/2500000000) (-319018433/2500000000) hp31 hs31 (by norm_num)
  have hS31 : (-993523023/250000000) ≤ SR 31 σ t ∧ SR 31 σ t ≤ (-38649390429/10000000000) := SR_step 30 hS30 hr31 (by norm_num)
  have hI31 : (3938180647/2000000000) ≤ SI 31 σ t ∧ SI 31 σ t ≤ (2603575309/1250000000) := SI_step 30 hI30 hi31 (by norm_num)
  have hL32 := logb32
  have hp32 : (2886593/16777216) ≤ (((32:ℕ)):ℝ)^(-σ) ∧ (((32:ℕ)):ℝ)^(-σ) ≤ (1462971/8388608) := rpow_mid 32 (by norm_num) rp216 rp217 h1 h2
  have hx32 : (523779/131072) ≤ t * Real.log (((32:ℕ)):ℝ) ∧ t * Real.log (((32:ℕ)):ℝ) ≤ (525949/131072) := imul_nn (523779/131072) (525949/131072) hT hL32 (by norm_num)
  have hd32 := dtrig _ (8201/2048) (1085/131072) (by norm_num) hx32
  have hc32 : (-3282999877/5000000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ≤ (-3220003997/5000000000) := cos_encl2 _ (8201/2048) (isub (-3282999877/5000000000) (-3220003997/5000000000) (imul_py (-6503115279/10000000000) (-6502892469/10000000000) pt90.1 hd32.1 (by norm_num)) (imul_nx (-2515379/400000000) (2515379/400000000) pt90.2 hd32.2 (by norm_num)) (by norm_num))
  have hs32 : (-7650508451/10000000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ≤ (-1885645997/2500000000) := sin_encl2 _ (8201/2048) (iadd (-7650508451/10000000000) (-1885645997/2500000000) (imul_py (-3798338179/5000000000) (-7596416081/10000000000) pt90.2 hd32.1 (by norm_num)) (imul_nx (-53832093/10000000000) (53832093/10000000000) pt90.1 hd32.2 (by norm_num)) (by norm_num))
  have hr32 : (-8946161/78125000) ≤ rr 32 σ t ∧ rr 32 σ t ≤ (-1108031391/10000000000) := imul_px (-8946161/78125000) (-1108031391/10000000000) hp32 hc32 (by norm_num)
  have hi32 : (-333561659/2500000000) ≤ ii 32 σ t ∧ ii 32 σ t ≤ (-324433597/2500000000) := imul_px (-333561659/2500000000) (-324433597/2500000000) hp32 hs32 (by norm_num)
  have hS32 : (-5110753691/1250000000) ≤ SR 32 σ t ∧ SR 32 σ t ≤ (-1987871091/500000000) := SR_step 31 hS31 hr32 (by norm_num)
  have hI32 : (18356656599/10000000000) ≤ SI 32 σ t ∧ SI 32 σ t ≤ (4882717021/2500000000) := SI_step 31 hI31 hi32 (by norm_num)
  have hL33 := logb33
  have hp33 : (2841837/16777216) ≤ (((33:ℕ)):ℝ)^(-σ) ∧ (((33:ℕ)):ℝ)^(-σ) ≤ (2880923/16777216) := rpow_mid 33 (by norm_num) rp218 rp219 h1 h2
  have hx33 : (4227625/1048576) ≤ t * Real.log (((33:ℕ)):ℝ) ∧ t * Real.log (((33:ℕ)):ℝ) ≤ (4244951/1048576) := imul_nn (4227625/1048576) (4244951/1048576) hT hL33 (by norm_num)
  have hd33 := dtrig _ (4137/1024) (8663/1048576) (by norm_num) hx33
  have hc33 : (-3146448989/5000000000) ≤ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ≤ (-1540853303/2500000000) := cos_encl2 _ (4137/1024) (isub (-3146448989/5000000000) (-1540853303/2500000000) (imul_py (-3114130937/5000000000) (-1557012329/2500000000) pt93.1 hd33.1 (by norm_num)) (imul_nx (-8079513/1250000000) (8079513/1250000000) pt93.2 hd33.2 (by norm_num)) (by norm_num))
  have hs33 : (-7875058281/10000000000) ≤ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ≤ (-242871233/312500000) := sin_encl2 _ (4137/1024) (iadd (-7875058281/10000000000) (-242871233/312500000) (imul_py (-782360237/1000000000) (-7823335367/10000000000) pt93.2 hd33.1 (by norm_num)) (imul_nx (-51455911/10000000000) (51455911/10000000000) pt93.1 hd33.2 (by norm_num)) (by norm_num))
  have hr33 : (-1080593737/10000000000) ≤ rr 33 σ t ∧ rr 33 σ t ≤ (-1044000131/10000000000) := imul_px (-1080593737/10000000000) (-1044000131/10000000000) hp33 hc33 (by norm_num)
  have hi33 : (-338069149/2500000000) ≤ ii 33 σ t ∧ ii 33 σ t ≤ (-41139153/312500000) := imul_px (-338069149/2500000000) (-41139153/312500000) hp33 hs33 (by norm_num)
  have hS33 : (-8393324653/2000000000) ≤ SR 33 σ t ∧ SR 33 σ t ≤ (-40801421951/10000000000) := SR_step 32 hS32 hr33 (by norm_num)
  have hI33 : (17004380003/10000000000) ≤ SI 33 σ t ∧ SI 33 σ t ≤ (4553603797/2500000000) := SI_step 32 hI32 hi33 (by norm_num)
  have hL34 := logb34
  have hp34 : (349885/2097152) ≤ (((34:ℕ)):ℝ)^(-σ) ∧ (((34:ℕ)):ℝ)^(-σ) ≤ (2837909/16777216) := rpow_mid 34 (by norm_num) rp220 rp221 h1 h2
  have hx34 : (1065965/262144) ≤ t * Real.log (((34:ℕ)):ℝ) ∧ t * Real.log (((34:ℕ)):ℝ) ≤ (1070355/262144) := imul_nn (1065965/262144) (1070355/262144) hT hL34 (by norm_num)
  have hd34 := dtrig _ (8345/2048) (2195/262144) (by norm_num) hx34
  have hc34 : (-6020622699/10000000000) ≤ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ≤ (-5885859397/10000000000) := cos_encl2 _ (8345/2048) (isub (-6020622699/10000000000) (-5885859397/10000000000) (imul_py (-2976672699/5000000000) (-2976568349/5000000000) pt96.1 hd34.1 (by norm_num)) (imul_nx (-67277301/10000000000) (67277301/10000000000) pt96.2 hd34.2 (by norm_num)) (by norm_num))
  have hs34 : (-8084628223/10000000000) ≤ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ≤ (-1996162183/2500000000) := sin_encl2 _ (8345/2048) (iadd (-8084628223/10000000000) (-1996162183/2500000000) (imul_py (-8034779311/10000000000) (-2008624411/2500000000) pt96.2 hd34.1 (by norm_num)) (imul_nx (-3115557/625000000) (3115557/625000000) pt96.1 hd34.2 (by norm_num)) (by norm_num))
  have hr34 : (-101840373/1000000000) ≤ rr 34 σ t ∧ rr 34 σ t ≤ (-196397201/2000000000) := imul_px (-101840373/1000000000) (-196397201/2000000000) hp34 hc34 (by norm_num)
  have hi34 : (-170941943/1250000000) ≤ ii 34 σ t ∧ ii 34 σ t ≤ (-53285767/400000000) := imul_px (-170941943/1250000000) (-53285767/400000000) hp34 hs34 (by norm_num)
  have hS34 : (-8597005399/2000000000) ≤ SR 34 σ t ∧ SR 34 σ t ≤ (-10445851989/2500000000) := SR_step 33 hS33 hr34 (by norm_num)
  have hI34 : (15636844459/10000000000) ≤ SI 34 σ t ∧ SI 34 σ t ≤ (16882271013/10000000000) := SI_step 33 hI33 hi34 (by norm_num)
  have hL35 := logb35
  have hp35 : (2758179/16777216) ≤ (((35:ℕ)):ℝ)^(-σ) ∧ (((35:ℕ)):ℝ)^(-σ) ≤ (2796757/16777216) := rpow_mid 35 (by norm_num) rp222 rp223 h1 h2
  have hx35 : (2149263/524288) ≤ t * Real.log (((35:ℕ)):ℝ) ∧ t * Real.log (((35:ℕ)):ℝ) ≤ (2158193/524288) := imul_nn (2149263/524288) (2158193/524288) hT hL35 (by norm_num)
  have hd35 := dtrig _ (8413/2048) (4465/524288) (by norm_num) hx35
  have hc35 : (-1150681077/2000000000) ≤ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ≤ (-561305513/1000000000) := cos_encl2 _ (8413/2048) (isub (-1150681077/2000000000) (-561305513/1000000000) (imul_py (-1420833327/2500000000) (-5683127207/10000000000) pt99.1 hd35.1 (by norm_num)) (imul_nx (-70072077/10000000000) (70072077/10000000000) pt99.2 hd35.2 (by norm_num)) (by norm_num))
  have hs35 : (-2069096287/2500000000) ≤ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ≤ (-8179284693/10000000000) := sin_encl2 _ (8413/2048) (iadd (-2069096287/2500000000) (-8179284693/10000000000) (imul_py (-822798411/1000000000) (-8227685731/10000000000) pt99.2 hd35.1 (by norm_num)) (imul_nx (-24200519/5000000000) (24200519/5000000000) pt99.1 hd35.2 (by norm_num)) (by norm_num))
  have hr35 : (-191818199/2000000000) ≤ rr 35 σ t ∧ rr 35 σ t ≤ (-115348479/1250000000) := imul_px (-191818199/2000000000) (-115348479/1250000000) hp35 hc35 (by norm_num)
  have hi35 : (-172458873/1250000000) ≤ ii 35 σ t ∧ ii 35 σ t ≤ (-1344676689/10000000000) := imul_px (-172458873/1250000000) (-1344676689/10000000000) hp35 hs35 (by norm_num)
  have hS35 : (-4394411799/1000000000) ≤ SR 35 σ t ∧ SR 35 σ t ≤ (-10676548947/2500000000) := SR_step 34 hS34 hr35 (by norm_num)
  have hI35 : (570286939/400000000) ≤ SI 35 σ t ∧ SI 35 σ t ≤ (3884398581/2500000000) := SI_step 34 hI34 hi35 (by norm_num)
  have hL36 := logb36
  have hp36 : (2719003/16777216) ≤ (((36:ℕ)):ℝ)^(-σ) ∧ (((36:ℕ)):ℝ)^(-σ) ≤ (344667/2097152) := rpow_mid 36 (by norm_num) rp224 rp225 h1 h2
  have hx36 : (4332933/1048576) ≤ t * Real.log (((36:ℕ)):ℝ) ∧ t * Real.log (((36:ℕ)):ℝ) ≤ (4350587/1048576) := imul_nn (4332933/1048576) (4350587/1048576) hT hL36 (by norm_num)
  have hd36 := dtrig _ (265/64) (8827/1048576) (by norm_num) hx36
  have hc36 : (-342622171/625000000) ≤ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ≤ (-133504491/250000000) := cos_encl2 _ (265/64) (isub (-342622171/625000000) (-133504491/250000000) (imul_py (-5411163053/10000000000) (-5410971323/10000000000) pt102.1 hd36.1 (by norm_num)) (imul_nx (-70791683/10000000000) (70791683/10000000000) pt102.2 hd36.2 (by norm_num)) (by norm_num))
  have hs36 : (-2113757319/2500000000) ≤ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ≤ (-8363628067/10000000000) := sin_encl2 _ (265/64) (iadd (-2113757319/2500000000) (-8363628067/10000000000) (imul_py (-1681895531/2000000000) (-1051147461/1250000000) pt102.2 hd36.1 (by norm_num)) (imul_nx (-45551621/10000000000) (45551621/10000000000) pt102.1 hd36.2 (by norm_num)) (by norm_num))
  have hr36 : (-900959441/10000000000) ≤ rr 36 σ t ∧ rr 36 σ t ≤ (-865457323/10000000000) := imul_px (-900959441/10000000000) (-865457323/10000000000) hp36 hc36 (by norm_num)
  have hi36 : (-1389584339/10000000000) ≤ ii 36 σ t ∧ ii 36 σ t ≤ (-1355453121/10000000000) := imul_px (-1389584339/10000000000) (-1355453121/10000000000) hp36 hs36 (by norm_num)
  have hS36 : (-44845077431/10000000000) ≤ SR 36 σ t ∧ SR 36 σ t ≤ (-43571653111/10000000000) := SR_step 35 hS35 hr36 (by norm_num)
  have hI36 : (804224321/625000000) ≤ SI 36 σ t ∧ SI 36 σ t ≤ (14182141203/10000000000) := SI_step 35 hI35 hi36 (by norm_num)
  have hL37 := logb37
  have hp37 : (1340717/8388608) ≤ (((37:ℕ)):ℝ)^(-σ) ∧ (((37:ℕ)):ℝ)^(-σ) ≤ (2719529/16777216) := rpow_mid 37 (by norm_num) rp226 rp227 h1 h2
  have hx37 : (2183051/524288) ≤ t * Real.log (((37:ℕ)):ℝ) ∧ t * Real.log (((37:ℕ)):ℝ) ≤ (2191989/524288) := imul_nn (2183051/524288) (2191989/524288) hT hL37 (by norm_num)
  have hd37 := dtrig _ (8545/2048) (4469/524288) (by norm_num) hx37
  have hc37 : (-1303672449/2500000000) ≤ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ≤ (-5068284093/10000000000) := cos_encl2 _ (8545/2048) (isub (-1303672449/2500000000) (-5068284093/10000000000) (imul_py (-5141580339/10000000000) (-102827871/200000000) pt105.1 hd37.1 (by norm_num)) (imul_nx (-73109457/10000000000) (73109457/10000000000) pt105.2 hd37.2 (by norm_num)) (by norm_num))
  have hs37 : (-8620781211/10000000000) ≤ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ≤ (-8532816563/10000000000) := sin_encl2 _ (8545/2048) (iadd (-8620781211/10000000000) (-8532816563/10000000000) (imul_py (-8576954683/10000000000) (-8576643091/10000000000) pt105.2 hd37.1 (by norm_num)) (imul_nx (-1369579/312500000) (1369579/312500000) pt105.1 hd37.2 (by norm_num)) (by norm_num))
  have hr37 : (-422641639/5000000000) ≤ rr 37 σ t ∧ rr 37 σ t ≤ (-810043173/10000000000) := imul_px (-422641639/5000000000) (-810043173/10000000000) hp37 hc37 (by norm_num)
  have hi37 : (-1397398979/10000000000) ≤ ii 37 σ t ∧ ii 37 σ t ≤ (-681882633/5000000000) := imul_px (-1397398979/10000000000) (-681882633/5000000000) hp37 hs37 (by norm_num)
  have hS37 : (-45690360709/10000000000) ≤ SR 37 σ t ∧ SR 37 σ t ≤ (-11095424071/2500000000) := SR_step 36 hS36 hr37 (by norm_num)
  have hI37 : (11470190157/10000000000) ≤ SI 37 σ t ∧ SI 37 σ t ≤ (12818375937/10000000000) := SI_step 36 hI36 hi37 (by norm_num)
  have hL38 := logb38
  have hp38 : (2645365/16777216) ≤ (((38:ℕ)):ℝ)^(-σ) ∧ (((38:ℕ)):ℝ)^(-σ) ≤ (2683227/16777216) := rpow_mid 38 (by norm_num) rp228 rp229 h1 h2
  have hx38 : (1099587/262144) ≤ t * Real.log (((38:ℕ)):ℝ) ∧ t * Real.log (((38:ℕ)):ℝ) ≤ (1104061/262144) := imul_nn (1099587/262144) (1104061/262144) hT hL38 (by norm_num)
  have hd38 := dtrig _ (269/64) (2237/262144) (by norm_num) hx38
  have hc38 : (-4949853677/10000000000) ≤ Real.cos (t * Real.log (((38:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((38:ℕ)):ℝ)) ≤ (-1200165991/2500000000) := cos_encl2 _ (269/64) (isub (-4949853677/10000000000) (-1200165991/2500000000) (imul_py (-4875347577/10000000000) (-304698129/625000000) pt108.1 hd38.1 (by norm_num)) (imul_nx (-745061/100000000) (745061/100000000) pt108.2 hd38.2 (by norm_num)) (by norm_num))
  have hs38 : (-1096579933/1250000000) ≤ Real.sin (t * Real.log (((38:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((38:ℕ)):ℝ)) ≤ (-4344557111/5000000000) := sin_encl2 _ (269/64) (iadd (-1096579933/1250000000) (-4344557111/5000000000) (imul_py (-8731035793/10000000000) (-8730717893/10000000000) pt108.2 hd38.1 (by norm_num)) (imul_nx (-41603671/10000000000) (41603671/10000000000) pt108.1 hd38.2 (by norm_num)) (by norm_num))
  have hr38 : (-9895549/125000000) ≤ rr 38 σ t ∧ rr 38 σ t ≤ (-94618711/1250000000) := imul_px (-9895549/125000000) (-94618711/1250000000) hp38 hc38 (by norm_num)
  have hi38 : (-56121309/400000000) ≤ ii 38 σ t ∧ ii 38 σ t ≤ (-1370065131/10000000000) := imul_px (-56121309/400000000) (-1370065131/10000000000) hp38 hs38 (by norm_num)
  have hS38 : (-46482004629/10000000000) ≤ SR 38 σ t ∧ SR 38 σ t ≤ (-11284661493/2500000000) := SR_step 37 hS37 hr38 (by norm_num)
  have hI38 : (1258394679/1250000000) ≤ SI 38 σ t ∧ SI 38 σ t ≤ (5724155403/5000000000) := SI_step 37 hI37 hi38 (by norm_num)
  have hL39 := logb39
  have hp39 : (652675/4194304) ≤ (((39:ℕ)):ℝ)^(-σ) ∧ (((39:ℕ)):ℝ)^(-σ) ≤ (2648335/16777216) := rpow_mid 39 (by norm_num) rp230 rp231 h1 h2
  have hx39 : (1107323/262144) ≤ t * Real.log (((39:ℕ)):ℝ) ∧ t * Real.log (((39:ℕ)):ℝ) ≤ (1111941/262144) := imul_nn (1107323/262144) (1111941/262144) hT hL39 (by norm_num)
  have hd39 := dtrig _ (8669/2048) (2309/262144) (by norm_num) hx39
  have hc39 : (-4691317233/10000000000) ≤ Real.cos (t * Real.log (((39:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((39:ℕ)):ℝ)) ≤ (-906968093/2000000000) := cos_encl2 _ (8669/2048) (isub (-4691317233/10000000000) (-906968093/2000000000) (imul_py (-2306584163/5000000000) (-1153247343/2500000000) pt111.1 hd39.1 (by norm_num)) (imul_nx (-78148907/10000000000) (78148907/10000000000) pt111.2 hd39.2 (by norm_num)) (by norm_num))
  have hs39 : (-8912988119/10000000000) ≤ Real.sin (t * Real.log (((39:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((39:ℕ)):ℝ)) ≤ (-2207844279/2500000000) := sin_encl2 _ (8669/2048) (iadd (-8912988119/10000000000) (-2207844279/2500000000) (imul_py (-1774470941/2000000000) (-887201053/1000000000) pt111.2 hd39.1 (by norm_num)) (imul_nx (-20316707/5000000000) (20316707/5000000000) pt111.1 hd39.2 (by norm_num)) (by norm_num))
  have hr39 : (-370269407/5000000000) ≤ rr 39 σ t ∧ rr 39 σ t ≤ (-352832913/5000000000) := imul_px (-370269407/5000000000) (-352832913/5000000000) hp39 hc39 (by norm_num)
  have hi39 : (-1406942511/10000000000) ≤ ii 39 σ t ∧ ii 39 σ t ≤ (-687124617/5000000000) := imul_px (-1406942511/10000000000) (-687124617/5000000000) hp39 hs39 (by norm_num)
  have hS39 : (-47222543443/10000000000) ≤ SR 39 σ t ∧ SR 39 σ t ≤ (-22922155899/5000000000) := SR_step 38 hS38 hr39 (by norm_num)
  have hI39 : (8660214921/10000000000) ≤ SI 39 σ t ∧ SI 39 σ t ≤ (2518515393/2500000000) := SI_step 38 hI38 hi39 (by norm_num)
  have hL40 := logb40
  have hp40 : (1288675/8388608) ≤ (((40:ℕ)):ℝ)^(-σ) ∧ (((40:ℕ)):ℝ)^(-σ) ≤ (2614763/16777216) := rpow_mid 40 (by norm_num) rp232 rp233 h1 h2
  have hx40 : (4459995/1048576) ≤ t * Real.log (((40:ℕ)):ℝ) ∧ t * Real.log (((40:ℕ)):ℝ) ≤ (4478501/1048576) := imul_nn (4459995/1048576) (4478501/1048576) hT hL40 (by norm_num)
  have hd40 := dtrig _ (8729/2048) (9253/1048576) (by norm_num) hx40
  have hc40 : (-443074523/1000000000) ≤ Real.cos (t * Real.log (((40:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((40:ℕ)):ℝ)) ≤ (-4271672603/10000000000) := cos_encl2 _ (8729/2048) (isub (-443074523/1000000000) (-4271672603/10000000000) (imul_py (-34810349/80000000) (-271945263/625000000) pt114.1 hd40.1 (by norm_num)) (imul_nx (-15890321/2000000000) (15890321/2000000000) pt114.2 hd40.2 (by norm_num)) (by norm_num))
  have hs40 : (-9042076791/10000000000) ≤ Real.sin (t * Real.log (((40:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((40:ℕ)):ℝ)) ≤ (-8964931571/10000000000) := sin_encl2 _ (8729/2048) (iadd (-9042076791/10000000000) (-8964931571/10000000000) (imul_py (-9003679459/10000000000) (-9003328903/10000000000) pt114.2 hd40.1 (by norm_num)) (imul_nx (-9599333/2500000000) (9599333/2500000000) pt114.1 hd40.2 (by norm_num)) (by norm_num))
  have hr40 : (-345270297/5000000000) ≤ rr 40 σ t ∧ rr 40 σ t ≤ (-656223021/10000000000) := imul_px (-345270297/5000000000) (-656223021/10000000000) hp40 hc40 (by norm_num)
  have hi40 : (-1409225931/10000000000) ≤ ii 40 σ t ∧ ii 40 σ t ≤ (-1377210997/10000000000) := imul_px (-1409225931/10000000000) (-1377210997/10000000000) hp40 hs40 (by norm_num)
  have hS40 : (-47913084037/10000000000) ≤ SR 40 σ t ∧ SR 40 σ t ≤ (-46500534819/10000000000) := SR_step 39 hS39 hr40 (by norm_num)
  have hI40 : (725098899/1000000000) ≤ SI 40 σ t ∧ SI 40 σ t ≤ (347874023/400000000) := SI_step 39 hI39 hi40 (by norm_num)
  have hL41 := logb41
  have hp41 : (1272617/8388608) ≤ (((41:ℕ)):ℝ)^(-σ) ∧ (((41:ℕ)):ℝ)^(-σ) ≤ (2582429/16777216) := rpow_mid 41 (by norm_num) rp234 rp235 h1 h2
  have hx41 : (4490225/1048576) ≤ t * Real.log (((41:ℕ)):ℝ) ∧ t * Real.log (((41:ℕ)):ℝ) ≤ (4508687/1048576) := imul_nn (4490225/1048576) (4508687/1048576) hT hL41 (by norm_num)
  have hd41 := dtrig _ (2197/512) (9231/1048576) (by norm_num) hx41
  have hc41 : (-52130923/125000000) ≤ Real.cos (t * Real.log (((41:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((41:ℕ)):ℝ)) ≤ (-4009648943/10000000000) := cos_encl2 _ (2197/512) (isub (-52130923/125000000) (-4009648943/10000000000) (imul_py (-2045070319/5000000000) (-817996429/2000000000) pt117.1 hd41.1 (by norm_num)) (imul_nx (-40166601/5000000000) (40166601/5000000000) pt117.2 hd41.2 (by norm_num)) (by norm_num))
  have hs41 : (-4580643903/5000000000) ≤ Real.sin (t * Real.log (((41:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((41:ℕ)):ℝ)) ≤ (-9088920179/10000000000) := sin_encl2 _ (2197/512) (iadd (-4580643903/5000000000) (-9088920179/10000000000) (imul_py (-4562640397/5000000000) (-9124927191/10000000000) pt117.2 hd41.1 (by norm_num)) (imul_nx (-9001753/2500000000) (9001753/2500000000) pt117.1 hd41.2 (by norm_num)) (by norm_num))
  have hr41 : (-641939199/10000000000) ≤ rr 41 σ t ∧ rr 41 σ t ≤ (-608294893/10000000000) := imul_px (-641939199/10000000000) (-608294893/10000000000) hp41 hc41 (by norm_num)
  have hi41 : (-1410149057/10000000000) ≤ ii 41 σ t ∧ ii 41 σ t ≤ (-1378859797/10000000000) := imul_px (-1410149057/10000000000) (-1378859797/10000000000) hp41 hs41 (by norm_num)
  have hS41 : (-12138755809/2500000000) ≤ SR 41 σ t ∧ SR 41 σ t ≤ (-2944301857/625000000) := SR_step 40 hS40 hr41 (by norm_num)
  have hI41 : (5840839933/10000000000) ≤ SI 41 σ t ∧ SI 41 σ t ≤ (3658995389/5000000000) := SI_step 40 hI40 hi41 (by norm_num)
  have hL42 := logb42
  have hp42 : (2514277/16777216) ≤ (((42:ℕ)):ℝ)^(-σ) ∧ (((42:ℕ)):ℝ)^(-σ) ≤ (2551261/16777216) := rpow_mid 42 (by norm_num) rp236 rp237 h1 h2
  have hx42 : (2259681/524288) ≤ t * Real.log (((42:ℕ)):ℝ) ∧ t * Real.log (((42:ℕ)):ℝ) ≤ (2268959/524288) := imul_nn (2259681/524288) (2268959/524288) hT hL42 (by norm_num)
  have hd42 := dtrig _ (8845/2048) (4639/524288) (by norm_num) hx42
  have hc42 : (-3916332343/10000000000) ≤ Real.cos (t * Real.log (((42:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((42:ℕ)):ℝ)) ≤ (-3752746091/10000000000) := cos_encl2 _ (8845/2048) (isub (-3916332343/10000000000) (-3752746091/10000000000) (imul_py (-3834614271/10000000000) (-3834464163/10000000000) pt120.1 hd42.1 (by norm_num)) (imul_nx (-10214759/1250000000) (10214759/1250000000) pt120.2 hd42.2 (by norm_num)) (by norm_num))
  have hs42 : (-2317374581/2500000000) ≤ Real.sin (t * Real.log (((42:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((42:ℕ)):ℝ)) ≤ (-4600639/5000000) := sin_encl2 _ (8845/2048) (iadd (-2317374581/2500000000) (-4600639/5000000) (imul_py (-9235568927/10000000000) (-9235207397/10000000000) pt120.2 hd42.1 (by norm_num)) (imul_nx (-33929397/10000000000) (33929397/10000000000) pt120.1 hd42.2 (by norm_num)) (by norm_num))
  have hr42 : (-595544933/10000000000) ≤ rr 42 σ t ∧ rr 42 σ t ≤ (-562396239/10000000000) := imul_px (-595544933/10000000000) (-562396239/10000000000) hp42 hc42 (by norm_num)
  have hi42 : (-704792427/5000000000) ≤ ii 42 σ t ∧ ii 42 σ t ≤ (-43091479/312500000) := imul_px (-704792427/5000000000) (-43091479/312500000) hp42 hs42 (by norm_num)
  have hS42 : (-49150568169/10000000000) ≤ SR 42 σ t ∧ SR 42 σ t ≤ (-47671225951/10000000000) := SR_step 41 hS41 hr42 (by norm_num)
  have hI42 : (4431255079/10000000000) ≤ SI 42 σ t ∧ SI 42 σ t ≤ (118781269/200000000) := SI_step 41 hI41 hi42 (by norm_num)
  have hL43 := logb43
  have hp43 : (2484413/16777216) ≤ (((43:ℕ)):ℝ)^(-σ) ∧ (((43:ℕ)):ℝ)^(-σ) ≤ (2521189/16777216) := rpow_mid 43 (by norm_num) rp238 rp239 h1 h2
  have hx43 : (2273907/524288) ≤ t * Real.log (((43:ℕ)):ℝ) ∧ t * Real.log (((43:ℕ)):ℝ) ≤ (2283405/524288) := imul_nn (2273907/524288) (2283405/524288) hT hL43 (by norm_num)
  have hd43 := dtrig _ (8901/2048) (4749/524288) (by norm_num) hx43
  have hc43 : (-229078209/625000000) ≤ Real.cos (t * Real.log (((43:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((43:ℕ)):ℝ)) ≤ (-218497261/625000000) := cos_encl2 _ (8901/2048) (isub (-229078209/625000000) (-218497261/625000000) (imul_py (-3580677207/10000000000) (-3580530313/10000000000) pt123.1 hd43.1 (by norm_num)) (imul_nx (-84574137/10000000000) (84574137/10000000000) pt123.2 hd43.2 (by norm_num)) (by norm_num))
  have hs43 : (-73198359/78125000) ≤ Real.sin (t * Real.log (((43:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((43:ℕ)):ℝ)) ≤ (-4652069687/5000000000) := sin_encl2 _ (8901/2048) (iadd (-73198359/78125000) (-4652069687/5000000000) (imul_py (-4668478091/5000000000) (-1167071643/1250000000) pt123.2 hd43.1 (by norm_num)) (imul_nx (-3243377/1000000000) (3243377/1000000000) pt123.1 hd43.2 (by norm_num)) (by norm_num))
  have hr43 : (-68849261/1250000000) ≤ rr 43 σ t ∧ rr 43 σ t ≤ (-12942253/250000000) := imul_px (-68849261/1250000000) (-12942253/250000000) hp43 hc43 (by norm_num)
  have hi43 : (-1407981091/10000000000) ≤ ii 43 σ t ∧ ii 43 σ t ≤ (-344445181/2500000000) := imul_px (-1407981091/10000000000) (-344445181/2500000000) hp43 hs43 (by norm_num)
  have hS43 : (-49701362257/10000000000) ≤ SR 43 σ t ∧ SR 43 σ t ≤ (-48188916071/10000000000) := SR_step 42 hS42 hr43 (by norm_num)
  have hI43 : (755818497/2500000000) ≤ SI 43 σ t ∧ SI 43 σ t ≤ (2280641363/5000000000) := SI_step 42 hI42 hi43 (by norm_num)
  have hL44 := logb44
  have hp44 : (2455577/16777216) ≤ (((44:ℕ)):ℝ)^(-σ) ∧ (((44:ℕ)):ℝ)^(-σ) ≤ (1246075/8388608) := rpow_mid 44 (by norm_num) rp240 rp241 h1 h2
  have hx44 : (1143903/262144) ≤ t * Real.log (((44:ℕ)):ℝ) ∧ t * Real.log (((44:ℕ)):ℝ) ≤ (1148577/262144) := imul_nn (1143903/262144) (1148577/262144) hT hL44 (by norm_num)
  have hd44 := dtrig _ (8955/2048) (2337/262144) (by norm_num) hx44
  have hc44 : (-1708661481/5000000000) ≤ Real.cos (t * Real.log (((44:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((44:ℕ)):ℝ)) ≤ (-12996353/40000000) := cos_encl2 _ (8955/2048) (isub (-1708661481/5000000000) (-12996353/40000000) (imul_py (-833317959/2500000000) (-208321211/625000000) pt126.1 hd44.1 (by norm_num)) (imul_nx (-42025563/5000000000) (42025563/5000000000) pt126.2 hd44.2 (by norm_num)) (by norm_num))
  have hs44 : (-9457828103/10000000000) ≤ Real.sin (t * Real.log (((44:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((44:ℕ)):ℝ)) ≤ (-4699010779/5000000000) := sin_encl2 _ (8955/2048) (iadd (-9457828103/10000000000) (-4699010779/5000000000) (imul_py (-9428112159/10000000000) (-4713868751/5000000000) pt126.2 hd44.1 (by norm_num)) (imul_nx (-3714493/1250000000) (3714493/1250000000) pt126.1 hd44.2 (by norm_num)) (by norm_num))
  have hr44 : (-10152437/200000000) ≤ rr 44 σ t ∧ rr 44 σ t ≤ (-95109777/2000000000) := imul_px (-10152437/200000000) (-95109777/2000000000) hp44 hc44 (by norm_num)
  have hi44 : (-1404900927/10000000000) ≤ ii 44 σ t ∧ ii 44 σ t ≤ (-687765049/5000000000) := imul_px (-1404900927/10000000000) (-687765049/5000000000) hp44 hs44 (by norm_num)
  have hS44 : (-50208984107/10000000000) ≤ SR 44 σ t ∧ SR 44 σ t ≤ (-12166116239/2500000000) := SR_step 43 hS43 hr44 (by norm_num)
  have hI44 : (1618373061/10000000000) ≤ SI 44 σ t ∧ SI 44 σ t ≤ (796438157/2500000000) := SI_step 43 hI43 hi44 (by norm_num)
  have e1 := imul_nx (4790408269/2000000000) (2490836321/1000000000) hM hS44 (by norm_num)
  have e2 := imul_nn (373237287/2000000000) (737700843/2000000000) hT hI44 (by norm_num)
  have e3 := icmul (-111676807/50000000) (-1046207547/500000000) (((44:ℕ)):ℝ) (by positivity) hr44 (by norm_num)
  have hPR : (174143319/500000000) ≤ PRe 44 σ t ∧ PRe 44 σ t ≤ (1534543297/2000000000) := iadd (174143319/500000000) (1534543297/2000000000) (iadd (1290911389/500000000) (1143874697/400000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-14533147353/2500000000) (-3507263197/625000000) hT hS44 (by norm_num)
  have f2 := imul_py (-49388499/312500000) (-79654299/1000000000) hM hI44 (by norm_num)
  have f3 := icmul (-15453910197/2500000000) (-7565415539/1250000000) (((44:ℕ)):ℝ) (by positivity) hi44 (by norm_num)
  have hPI : (318727789/1000000000) ≤ PIm 44 σ t ∧ PIm 44 σ t ≤ (1819965401/2500000000) := isub (318727789/1000000000) (1819965401/2500000000) (isub (-28668023211/5000000000) (-3408486199/625000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (174143319/500000000)^2 ≤ PRe 44 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (318727789/1000000000)^2 ≤ PIm 44 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 44 σ t (129/256) (65/128) (741/640) (1246075/8388608) (174143319/500000000) (318727789/1000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp44.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx2 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (129/256)) (h3 : (741/640) ≤ t) (h4 : t ≤ (93/80)) : ZC σ t := by
  refine ⟨52, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (741/640) ≤ t ∧ t ≤ (93/80) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-127/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11831203/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (420759/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (422505/524288) := imul_nn (420759/524288) (422505/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1647/2048) (873/524288) (by norm_num) hx2
  have hc2 : (692487937/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (347443791/500000000) := cos_encl2 _ (1647/2048) (isub (692487937/1000000000) (347443791/500000000) (imul_nn (3468436393/5000000000) (1734220601/2500000000) pt242.1 hd2.1 (by norm_num)) (imul_px (-1499177/1250000000) (1499177/1250000000) pt242.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3595596559/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (288572181/400000000) := sin_encl2 _ (1647/2048) (iadd (3595596559/5000000000) (288572181/400000000) (imul_nn (1800685957/2500000000) (1440550763/2000000000) pt242.2 hd2.1 (by norm_num)) (imul_px (-1155071/1000000000) (1155071/1000000000) pt242.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2441693949/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4913598373/10000000000) := imul_nn (2441693949/5000000000) (4913598373/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (316949433/625000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2550642427/5000000000) := imul_nn (316949433/625000000) (2550642427/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (7441693949/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14913598373/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (316949433/625000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2550642427/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (602803/1048576) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1333465/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1339175/1048576) := imul_nn (1333465/1048576) (1339175/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1305/1024) (2855/1048576) (by norm_num) hx3
  have hc3 : (2894570157/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (736665381/2500000000) := cos_encl2 _ (1305/1024) (isub (2894570157/10000000000) (736665381/2500000000) (imul_nn (2920610427/10000000000) (1460310627/5000000000) pt243.1 hd3.1 (by norm_num)) (imul_px (-2604027/1000000000) (2604027/1000000000) pt243.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4778002973/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (598246599/625000000) := sin_encl2 _ (1305/1024) (iadd (4778002973/5000000000) (598246599/625000000) (imul_nn (9563958039/10000000000) (9563993491/10000000000) pt243.2 hd3.1 (by norm_num)) (imul_px (-7952093/10000000000) (7952093/10000000000) pt243.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1664023947/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1701256321/10000000000) := imul_nn (1664023947/10000000000) (1701256321/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (5493535091/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1381591743/2500000000) := imul_nn (5493535091/10000000000) (1381591743/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (3309482369/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8307427347/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (10564726019/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (5313825913/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (4171651/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (420759/262144) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (422505/262144) := imul_nn (420759/262144) (422505/262144) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1647/1024) (873/262144) (by norm_num) hx4
  have hc4 : (-40921127/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-6853033/200000000) := cos_encl2 _ (1647/1024) (isub (-40921127/1000000000) (-6853033/200000000) (imul_py (-375932503/10000000000) (-375930417/10000000000) pt244.1 hd4.1 (by norm_num)) (imul_px (-33278767/10000000000) (33278767/10000000000) pt244.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (2497905971/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4997091591/5000000000) := sin_encl2 _ (1647/1024) (iadd (2497905971/2500000000) (4997091591/5000000000) (imul_nn (4996437913/5000000000) (249823281/250000000) pt244.2 hd4.1 (by norm_num)) (imul_nx (-625971/5000000000) (625971/5000000000) pt244.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-51151421/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-665627/39062500) := imul_px (-51151421/2500000000) (-665627/39062500) hp4 hc4 (by norm_num)
  have hi4 : (7763797/15625000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4997092783/10000000000) := imul_nn (7763797/15625000) (4997092783/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (16342806161/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (8222227091/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (15533556099/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (15624744609/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3727987/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (15265/8192) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (15327/8192) := imul_nn (15265/8192) (15327/8192) hT hL5 (by norm_num)
  have hd5 := dtrig _ (239/128) (31/8192) (by norm_num) hx5
  have hc5 : (-2956898231/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2884493773/10000000000) := cos_encl2 _ (239/128) (isub (-2956898231/10000000000) (-2884493773/10000000000) (imul_py (-2920706459/10000000000) (-584137109/2000000000) pt245.1 hd5.1 (by norm_num)) (imul_px (-9047943/2500000000) (9047943/2500000000) pt245.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (597052907/625000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (191500399/200000000) := sin_encl2 _ (239/128) (iadd (597052907/625000000) (191500399/200000000) (imul_nn (9563898991/10000000000) (9563967471/10000000000) pt245.2 hd5.1 (by norm_num)) (imul_nx (-11052479/10000000000) (11052479/10000000000) pt245.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-1322365603/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-320474961/2500000000) := imul_px (-1322365603/10000000000) (-320474961/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (424538703/1000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (107052019/250000000) := imul_nn (424538703/1000000000) (107052019/250000000) hp5 hs5 (by norm_num)
  have hS5 : (7510220279/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (7581277169/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (19778943129/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19906825369/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (850187/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (2175067/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2184101/1048576) := imul_nn (2175067/1048576) (2184101/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4257/2048) (4517/1048576) (by norm_num) hx6
  have hc6 : (-980069977/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-120625547/250000000) := cos_encl2 _ (4257/2048) (isub (-980069977/2000000000) (-120625547/250000000) (imul_py (-2431354221/5000000000) (-4862663323/10000000000) pt246.1 hd6.1 (by norm_num)) (imul_px (-37641443/10000000000) (37641443/10000000000) pt246.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (871705301/1000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4379514361/5000000000) := sin_encl2 _ (4257/2048) (iadd (871705301/1000000000) (4379514361/5000000000) (imul_nn (1092250041/1250000000) (2184520351/2500000000) pt246.2 hd6.1 (by norm_num)) (imul_nx (-10473659/5000000000) (10473659/5000000000) pt246.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-2000560121/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1956067503/10000000000) := imul_px (-2000560121/10000000000) (-1956067503/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (1766949927/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3575859677/10000000000) := imul_nn (1766949927/5000000000) (3575859677/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (13019880437/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2641297367/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (23312842983/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (11741342523/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6293171/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (1180973/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1186003/524288) := imul_nn (1180973/524288) (1186003/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4623/2048) (2515/524288) (by norm_num) hx7
  have hc7 : (-6375657341/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1260275951/2000000000) := cos_encl2 _ (4623/2048) (isub (-6375657341/10000000000) (-1260275951/2000000000) (imul_py (-6338555013/10000000000) (-6338482083/10000000000) pt247.1 hd7.1 (by norm_num)) (imul_px (-4637791/1250000000) (4637791/1250000000) pt247.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (7704019951/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (776492081/1000000000) := sin_encl2 _ (4623/2048) (iadd (7704019951/10000000000) (776492081/1000000000) (imul_nn (1546885177/2000000000) (1933628719/2500000000) pt247.2 hd7.1 (by norm_num)) (imul_nx (-15202967/5000000000) (15202967/5000000000) pt247.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1204886439/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-2363661547/10000000000) := imul_px (-1204886439/5000000000) (-2363661547/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2889795001/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2934865311/10000000000) := imul_nn (2889795001/10000000000) (2934865311/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (10610107559/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1355353161/1250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (818832437/312500000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (26417550357/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5883653/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (2524555/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2535029/1048576) := imul_nn (2524555/1048576) (2535029/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4941/2048) (5237/1048576) (by norm_num) hx8
  have hc8 : (-936463873/1250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7425080627/10000000000) := cos_encl2 _ (4941/2048) (isub (-936463873/1250000000) (-7425080627/10000000000) (imul_py (-7458442317/10000000000) (-3729174647/5000000000) pt248.1 hd8.1 (by norm_num)) (imul_px (-33268667/10000000000) (33268667/10000000000) pt248.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (6623870493/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (6698454349/10000000000) := sin_encl2 _ (4941/2048) (iadd (6623870493/10000000000) (6698454349/10000000000) (imul_nn (6661120881/10000000000) (6661203961/10000000000) pt248.2 hd8.1 (by norm_num)) (imul_nx (-9312597/2500000000) (9312597/2500000000) pt248.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2648720891/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2603924149/10000000000) := imul_px (-2648720891/10000000000) (-2603924149/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (1161472663/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (473652441/2000000000) := imul_nn (1161472663/5000000000) (473652441/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (1990346667/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (8238901139/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2852558331/1000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (14392906281/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5544609/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (1333775/524288) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1339377/524288) := imul_nn (1333775/524288) (1339377/524288) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5221/2048) (2801/524288) (by norm_num) hx9
  have hc9 : (-1040818199/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8266778249/10000000000) := cos_encl2 _ (5221/2048) (isub (-1040818199/1250000000) (-8266778249/10000000000) (imul_py (-8296721123/10000000000) (-4148301359/5000000000) pt249.1 hd9.1 (by norm_num)) (imul_px (-29824469/10000000000) (29824469/10000000000) pt249.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (5538105299/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (5626835161/10000000000) := sin_encl2 _ (5221/2048) (iadd (5538105299/10000000000) (5626835161/10000000000) (imul_nn (1116486079/2000000000) (1116502013/2000000000) pt249.2 hd9.1 (by norm_num)) (imul_nx (-5540637/1250000000) (5540637/1250000000) pt249.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2775516521/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2732041661/10000000000) := imul_px (-2775516521/10000000000) (-2732041661/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (1830257683/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (375122523/2000000000) := imul_nn (1830257683/10000000000) (375122523/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (5185870147/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2753429739/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (30355840993/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (30661425177/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2628957/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (2795463/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2806841/1048576) := imul_nn (2795463/1048576) (2806841/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5471/2048) (5689/1048576) (by norm_num) hx10
  have hc10 : (-4469665569/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8890037741/10000000000) := cos_encl2 _ (5471/2048) (isub (-4469665569/5000000000) (-8890037741/10000000000) (imul_py (-8914750043/10000000000) (-2228654709/2500000000) pt250.1 hd10.1 (by norm_num)) (imul_px (-4916219/2000000000) (4916219/2000000000) pt250.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (896453113/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (572383171/1250000000) := sin_encl2 _ (5471/2048) (iadd (896453113/2000000000) (572383171/1250000000) (imul_nn (36245057/80000000) (566337351/1250000000) pt250.2 hd10.1 (by norm_num)) (imul_nx (-302291/62500000) (302291/62500000) pt250.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2826866029/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2786103123/10000000000) := imul_px (-2826866029/10000000000) (-2786103123/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (140472453/1000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (289605657/2000000000) := imul_nn (140472453/1000000000) (289605657/2000000000) hp10 hs10 (by norm_num)
  have hS10 : (1179502059/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (544151271/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (31760565523/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (16054726731/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2505679/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (1455383/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1461481/524288) := imul_nn (1455383/524288) (1461481/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5697/2048) (3049/524288) (by norm_num) hx11
  have hc11 : (-37519839/40000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-9338844273/10000000000) := cos_encl2 _ (5697/2048) (isub (-37519839/40000000) (-9338844273/10000000000) (imul_py (-9359481147/10000000000) (-2339830719/2500000000) pt251.1 hd11.1 (by norm_num)) (imul_px (-20478603/10000000000) (20478603/10000000000) pt251.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (433361213/1250000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (357580949/1000000000) := sin_encl2 _ (5697/2048) (iadd (433361213/1250000000) (357580949/1000000000) (imul_nn (3521319823/10000000000) (3521379371/10000000000) pt251.2 hd11.1 (by norm_num)) (imul_nx (-54430119/10000000000) (54430119/10000000000) pt251.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-141408271/500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2789514777/10000000000) := imul_px (-141408271/500000000) (-2789514777/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (517780347/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (269536891/2500000000) := imul_nn (517780347/5000000000) (269536891/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (-234580651/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (-34379211/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (32796126217/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (16593800513/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4796379/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (1508335/524288) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1514513/524288) := imul_nn (1508335/524288) (1514513/524288) hT hL12 (by norm_num)
  have hd12 := dtrig _ (369/128) (3089/524288) (by norm_num) hx12
  have hc12 : (-1936421157/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-301618237/312500000) := cos_encl2 _ (369/128) (isub (-1936421157/2000000000) (-301618237/312500000) (imul_py (-9667028579/10000000000) (-966686079/1000000000) pt252.1 hd12.1 (by norm_num)) (imul_px (-7538603/5000000000) (7538603/5000000000) pt252.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (62550363/250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (523194267/2000000000) := sin_encl2 _ (369/128) (iadd (62550363/250000000) (523194267/2000000000) (imul_nn (2558970719/10000000000) (79969223/312500000) pt252.2 hd12.1 (by norm_num)) (imul_nx (-56956199/10000000000) (56956199/10000000000) pt252.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-349373109/1250000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-21557143/78125000) := imul_px (-349373109/1250000000) (-21557143/78125000) hp12 hc12 (by norm_num)
  have hi12 : (71529209/1000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (188791583/2500000000) := imul_nn (71529209/1000000000) (188791583/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (-1632073087/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-1414036363/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (33511418307/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (16971383679/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4606771/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (778415/262144) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (781649/262144) := imul_nn (778415/262144) (781649/262144) hT hL13 (by norm_num)
  have hd13 := dtrig _ (3047/1024) (1617/262144) (by norm_num) hx13
  have hc13 : (-1974543587/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9852144437/10000000000) := cos_encl2 _ (3047/1024) (isub (-1974543587/2000000000) (-9852144437/10000000000) (imul_py (-9862525001/10000000000) (-9862337371/10000000000) pt253.1 hd13.1 (by norm_num)) (imul_px (-5096467/5000000000) (5096467/5000000000) pt253.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (397896453/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (214161071/1250000000) := sin_encl2 _ (3047/1024) (iadd (397896453/2500000000) (214161071/1250000000) (imul_nn (1652421471/10000000000) (1652452909/10000000000) pt253.2 hd13.1 (by norm_num)) (imul_nx (-60835659/10000000000) (60835659/10000000000) pt253.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2738200757/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2705250577/10000000000) := imul_px (-2738200757/10000000000) (-2705250577/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (437025509/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (29698813/625000000) := imul_nn (437025509/10000000000) (29698813/625000000) hp13 hs13 (by norm_num)
  have hS13 : (-6002346931/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-5533323303/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (4243555477/1250000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (17208974183/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4437911/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14 : (3203549/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3216931/1048576) := imul_nn (3203549/1048576) (3216931/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (3135/1024) (6691/1048576) (by norm_num) hx14
  have hc14 : (-4986532757/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9962655001/10000000000) := cos_encl2 _ (3135/1024) (isub (-4986532757/5000000000) (-9962655001/10000000000) (imul_py (-4983980863/5000000000) (-9967758789/10000000000) pt254.1 hd14.1 (by norm_num)) (imul_px (-1275947/2500000000) (1275947/2500000000) pt254.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (23006709/312500000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (863442797/10000000000) := sin_encl2 _ (3135/1024) (iadd (23006709/312500000) (863442797/10000000000) (imul_nn (3999103/50000000) (159967377/2000000000) pt254.2 hd14.1 (by norm_num)) (imul_nx (-7950739/1250000000) (7950739/1250000000) pt254.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-166588457/625000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-2635322583/10000000000) := imul_px (-166588457/625000000) (-2635322583/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (194743589/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (230764919/10000000000) := imul_nn (194743589/10000000000) (230764919/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-8667762243/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-4084322943/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (6828637481/2000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (6929742657/2000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (2143137/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4331861/16777216) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15 : (3287385/1048576) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (3301031/1048576) := imul_nn (3287385/1048576) (3301031/1048576) hT hL15 (by norm_num)
  have hd15 := dtrig _ (3217/1024) (6823/1048576) (by norm_num) hx15
  have hc15 : (-500000029/500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-4999893859/5000000000) := cos_encl2 _ (3217/1024) (isub (-500000029/500000000) (-4999893859/5000000000) (imul_py (-1) (-4999894149/5000000000) pt255.1 hd15.1 (by norm_num)) (imul_nx (-29/500000000) (29/500000000) pt255.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (-65158289/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (4061257/625000000) := sin_encl2 _ (3217/1024) (iadd (-65158289/10000000000) (4061257/625000000) (imul_py (-8909/1000000000) (-89087/10000000000) pt255.2 hd15.1 (by norm_num)) (imul_nx (-65069199/10000000000) (65069199/10000000000) pt255.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-2581990511/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-2554764157/10000000000) := imul_px (-2581990511/10000000000) (-2554764157/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-32859/19531250) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (16777803/10000000000) := imul_px (-32859/19531250) (16777803/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (-5624876377/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-10723410043/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (34126363597/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (2166593193/625000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4149121/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2097153/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16 : (3366073/1048576) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3380039/1048576) := imul_nn (3366073/1048576) (3380039/1048576) hT hL16 (by norm_num)
  have hd16 := dtrig _ (1647/512) (6983/1048576) (by norm_num) hx16
  have hc16 : (-9976738463/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-9966510319/10000000000) := cos_encl2 _ (1647/512) (isub (-9976738463/10000000000) (-9966510319/10000000000) (imul_py (-9971734951/10000000000) (-9971513831/10000000000) pt256.1 hd16.1 (by norm_num)) (imul_nx (-625439/1250000000) (625439/1250000000) pt256.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-408870189/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-342455011/5000000000) := sin_encl2 _ (1647/512) (iadd (-408870189/5000000000) (-342455011/5000000000) (imul_py (-751333531/10000000000) (-751316869/10000000000) pt256.2 hd16.1 (by norm_num)) (imul_nx (-66406847/10000000000) (66406847/10000000000) pt256.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-1247092903/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-616196651/2500000000) := imul_px (-1247092903/5000000000) (-616196651/2500000000) hp16 hc16 (by norm_num)
  have hi16 : (-25554399/1250000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-84691481/5000000000) := imul_px (-25554399/1250000000) (-84691481/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (-2684363/1953125) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-13188196647/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (6784385681/2000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (17248054063/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (4024285/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (4069075/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17 : (3439675/1048576) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (3453893/1048576) := imul_nn (3439675/1048576) (3453893/1048576) hT hL17 (by norm_num)
  have hd17 := dtrig _ (1683/512) (7109/1048576) (by norm_num) hx17
  have hc17 : (-990414189/1000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-2471063237/2500000000) := cos_encl2 _ (1683/512) (isub (-990414189/1000000000) (-2471063237/2500000000) (imul_py (-1978862223/2000000000) (-9894083723/10000000000) pt257.1 hd17.1 (by norm_num)) (imul_nx (-393231/400000000) (393231/400000000) pt257.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-303423453/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-276584719/2000000000) := sin_encl2 _ (1683/512) (iadd (-303423453/2000000000) (-276584719/2000000000) (imul_py (-1450037093/10000000000) (-1450003767/10000000000) pt257.2 hd17.1 (by norm_num)) (imul_nx (-16770043/2500000000) (16770043/2500000000) pt257.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-2402108679/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-2370896987/10000000000) := imul_px (-2402108679/10000000000) (-2370896987/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (-91988801/2500000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-165858229/5000000000) := imul_px (-91988801/2500000000) (-165858229/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (-16146047239/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-7779546817/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (33553973201/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (8541097917/2500000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3910029/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1977215/8388608) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18 : (877267/262144) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (880941/262144) := imul_nn (877267/262144) (880941/262144) hT hL18 (by norm_num)
  have hd18 := dtrig _ (1717/512) (1837/262144) (by norm_num) hx18
  have hc18 : (-2447755561/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9761302601/10000000000) := cos_encl2 _ (1717/512) (isub (-2447755561/2500000000) (-9761302601/10000000000) (imul_py (-9776282443/10000000000) (-4888021201/5000000000) pt258.1 hd18.1 (by norm_num)) (imul_nx (-14739801/10000000000) (14739801/10000000000) pt258.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-1085955327/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-81393699/400000000) := sin_encl2 _ (1717/512) (iadd (-1085955327/5000000000) (-81393699/400000000) (imul_py (-525850597/2500000000) (-2103350741/10000000000) pt258.2 hd18.1 (by norm_num)) (imul_nx (-34254133/5000000000) (34254133/5000000000) pt258.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-2307767397/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-2274929061/10000000000) := imul_px (-2307767397/10000000000) (-2274929061/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (-7998821/156250000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-474232023/10000000000) := imul_px (-7998821/156250000) (-474232023/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (-4613453659/2500000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-3566804539/2000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (33042048657/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (6738031929/2000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3804939/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (15035/65536) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19 : (3574709/1048576) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (3589195/1048576) := imul_nn (3574709/1048576) (3589195/1048576) hT hL19 (by norm_num)
  have hd19 := dtrig _ (1749/512) (7243/1048576) (by norm_num) hx19
  have hc19 : (-9644535919/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9606868997/10000000000) := cos_encl2 _ (1749/512) (isub (-9644535919/10000000000) (-9606868997/10000000000) (imul_py (-4812908639/5000000000) (-4812793819/5000000000) pt259.1 hd19.1 (by norm_num)) (imul_nx (-18718641/10000000000) (18718641/10000000000) pt259.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-694101357/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2643360821/10000000000) := sin_encl2 _ (1749/512) (iadd (-694101357/2500000000) (-2643360821/10000000000) (imul_py (-54198309/200000000) (-2709850799/10000000000) pt259.2 hd19.1 (by norm_num)) (imul_nx (-33244989/5000000000) (33244989/5000000000) pt259.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-1106304913/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-2178761393/10000000000) := imul_px (-1106304913/5000000000) (-2178761393/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-636951533/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-299746593/5000000000) := imul_px (-636951533/10000000000) (-299746593/5000000000) hp19 hs19 (by norm_num)
  have hS19 : (-10333212231/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-2501598011/1250000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (8101274281/2500000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (33090666459/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3707853/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1875751/8388608) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20 : (3636981/1048576) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (3651851/1048576) := imul_nn (3636981/1048576) (3651851/1048576) hT hL20 (by norm_num)
  have hd20 := dtrig _ (3559/1024) (7435/1048576) (by norm_num) hx20
  have hc20 : (-9470652261/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-4711963207/5000000000) := cos_encl2 _ (3559/1024) (isub (-9470652261/10000000000) (-4711963207/5000000000) (imul_py (-9447408083/10000000000) (-295224081/312500000) pt260.1 hd20.1 (by norm_num)) (imul_nx (-11622089/5000000000) (11622089/5000000000) pt260.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-3345169999/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-16055563/50000000) := sin_encl2 _ (3559/1024) (iadd (-3345169999/10000000000) (-16055563/50000000) (imul_py (-409772813/1250000000) (-655620019/2000000000) pt260.2 hd20.1 (by norm_num)) (imul_nx (-13397499/2000000000) (13397499/2000000000) pt260.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-2117703611/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-520684329/2500000000) := imul_px (-2117703611/10000000000) (-520684329/2500000000) hp20 hc20 (by norm_num)
  have hi20 : (-748003241/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-354836389/5000000000) := imul_px (-748003241/10000000000) (-354836389/5000000000) hp20 hs20 (by norm_num)
  have hS20 : (-22784128073/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-5523880351/2500000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (31657093883/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (32380993681/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (904451/4194304) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3661091/16777216) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21 : (3696215/1048576) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (3711401/1048576) := imul_nn (3696215/1048576) (3711401/1048576) hT hL21 (by norm_num)
  have hd21 := dtrig _ (3617/1024) (7593/1048576) (by norm_num) hx21
  have hc21 : (-4637125767/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9218863423/10000000000) := cos_encl2 _ (3617/1024) (isub (-4637125767/5000000000) (-9218863423/10000000000) (imul_py (-9246678693/10000000000) (-1155804533/1250000000) pt261.1 hd21.1 (by norm_num)) (imul_nx (-27572841/10000000000) (27572841/10000000000) pt261.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-968675993/2500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-935172283/2500000000) := sin_encl2 _ (3617/1024) (iadd (-968675993/2500000000) (-935172283/2500000000) (imul_py (-951936617/2500000000) (-951911659/2500000000) pt261.2 hd21.1 (by norm_num)) (imul_nx (-1046211/156250000) (1046211/156250000) pt261.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-1011904443/5000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-993968277/5000000000) := imul_px (-1011904443/5000000000) (-993968277/5000000000) hp21 hc21 (by norm_num)
  have hi21 : (-422765131/5000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-12603663/156250000) := imul_px (-422765131/5000000000) (-12603663/156250000) hp21 hs21 (by norm_num)
  have hS21 : (-24807936959/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-12041728979/5000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (30811563621/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (31574359249/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3533983/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3576917/16777216) := rpow_mid 22 (by norm_num) rp61 rp62 h1 h2
  have hx22 : (3752369/1048576) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (3767887/1048576) := imul_nn (3752369/1048576) (3767887/1048576) hT hL22 (by norm_num)
  have hd22 := dtrig _ (459/128) (7759/1048576) (by norm_num) hx22
  have hc22 : (-4530366549/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-281152171/312500000) := cos_encl2 _ (459/128) (isub (-4530366549/5000000000) (-281152171/312500000) (imul_py (-9028924877/10000000000) (-9028677693/10000000000) pt262.1 hd22.1 (by norm_num)) (imul_nx (-31808221/10000000000) (31808221/10000000000) pt262.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-4365474457/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-2115868323/5000000000) := sin_encl2 _ (459/128) (iadd (-4365474457/10000000000) (-2115868323/5000000000) (imul_py (-2149332197/5000000000) (-4298546709/10000000000) pt262.2 hd22.1 (by norm_num)) (imul_nx (-66810063/10000000000) (66810063/10000000000) pt262.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-965878077/5000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-236889599/1250000000) := imul_px (-965878077/5000000000) (-236889599/1250000000) hp22 hc22 (by norm_num)
  have hi22 : (-46536147/500000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-891380629/10000000000) := imul_px (-46536147/500000000) (-891380629/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-26739693113/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-103914299/40000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (29880840681/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (1534148931/500000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3455703/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1749147/8388608) := rpow_mid 23 (by norm_num) rp64 rp65 h1 h2
  have hx23 : (951665/262144) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (955535/262144) := imul_nn (951665/262144) (955535/262144) hT hL23 (by norm_num)
  have hd23 := dtrig _ (3725/1024) (1935/262144) (by norm_num) hx23
  have hc23 : (-4414789773/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-8759068411/10000000000) := cos_encl2 _ (3725/1024) (isub (-4414789773/5000000000) (-8759068411/10000000000) (imul_py (-2198610943/2500000000) (-1758840837/2000000000) pt263.1 hd23.1 (by norm_num)) (imul_nx (-17567887/5000000000) (17567887/5000000000) pt263.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-482493233/1000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-2347485673/5000000000) := sin_encl2 _ (3725/1024) (iadd (-482493233/1000000000) (-2347485673/5000000000) (imul_py (-4760016677/10000000000) (-4759886999/10000000000) pt263.2 hd23.1 (by norm_num)) (imul_nx (-64915653/10000000000) (64915653/10000000000) pt263.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-1841095993/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-360831487/2000000000) := imul_px (-1841095993/10000000000) (-360831487/2000000000) hp23 hc23 (by norm_num)
  have hi23 : (-125758587/1250000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-483525591/5000000000) := imul_px (-125758587/1250000000) (-483525591/5000000000) hp23 hs23 (by norm_num)
  have hS23 : (-14290394553/5000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-5556546437/2000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (5774954397/2000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (14857963719/5000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3382381/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (3424637/16777216) := rpow_mid 24 (by norm_num) rp67 rp68 h1 h2
  have hx24 : (120571/32768) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (121061/32768) := imul_nn (120571/32768) (121061/32768) hT hL24 (by norm_num)
  have hd24 := dtrig _ (7551/2048) (245/32768) (by norm_num) hx24
  have hc24 : (-8587887557/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (-8510072779/10000000000) := cos_encl2 _ (7551/2048) (isub (-8587887557/10000000000) (-8510072779/10000000000) (imul_py (-66789841/78125000) (-534303793/625000000) pt264.1 hd24.1 (by norm_num)) (imul_nx (-38787909/10000000000) (38787909/10000000000) pt264.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24 : (-5251683957/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (-5123699019/10000000000) := sin_encl2 _ (7551/2048) (iadd (-5251683957/10000000000) (-5123699019/10000000000) (imul_py (-5187763991/10000000000) (-1037523797/2000000000) pt264.2 hd24.1 (by norm_num)) (imul_nx (-31959983/5000000000) (31959983/5000000000) pt264.1 hd24.2 (by norm_num)) (by norm_num))
  have hr24 : (-350599259/2000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (-1715678481/10000000000) := imul_px (-350599259/2000000000) (-1715678481/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (-267999041/2500000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (-1032966507/10000000000) := imul_px (-267999041/2500000000) (-1032966507/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (-30333785401/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (-14749205333/5000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (27802775821/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (28682960931/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (1656757/8388608) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (1677723/8388608) := rpow_mid 25 (by norm_num) rp70 rp71 h1 h2
  have hx25 : (15265/4096) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (15327/4096) := imul_nn (15265/4096) (15327/4096) hT hL25 (by norm_num)
  have hd25 := dtrig _ (239/64) (31/4096) (by norm_num) hx25
  have hc25 : (-4168088487/5000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (-8251375001/10000000000) := cos_encl2 _ (239/64) (isub (-4168088487/5000000000) (-8251375001/10000000000) (imul_py (-8293894757/10000000000) (-4146828609/5000000000) pt265.1 hd25.1 (by norm_num)) (imul_nx (-42282217/10000000000) (42282217/10000000000) pt265.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25 : (-564947949/1000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (-5523777131/10000000000) := sin_encl2 _ (239/64) (iadd (-564947949/1000000000) (-5523777131/10000000000) (imul_py (-5586708313/10000000000) (-1396637077/2500000000) pt265.2 hd25.1 (by norm_num)) (imul_nx (-62771177/10000000000) (62771177/10000000000) pt265.1 hd25.2 (by norm_num)) (by norm_num))
  have hr25 : (-1667236787/10000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (-1629653369/10000000000) := imul_px (-1667236787/10000000000) (-1629653369/10000000000) hp25 hc25 (by norm_num)
  have hi25 : (-1129896841/10000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (-54547527/500000000) := imul_px (-1129896841/10000000000) (-54547527/500000000) hp25 hs25 (by norm_num)
  have hS25 : (-8000255547/2500000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (-6225612807/2000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (1333643949/500000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (27592010391/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (1624335/8388608) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (3290285/16777216) := rpow_mid 26 (by norm_num) rp73 rp74 h1 h2
  have hx26 : (3955263/1048576) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (3971521/1048576) := imul_nn (3955263/1048576) (3971521/1048576) hT hL26 (by norm_num)
  have hd26 := dtrig _ (7741/2048) (8129/1048576) (by norm_num) hx26
  have hc26 : (-1009740423/1250000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-7985312787/10000000000) := cos_encl2 _ (7741/2048) (isub (-1009740423/1250000000) (-7985312787/10000000000) (imul_py (-8031738763/10000000000) (-125492147/156250000) pt266.1 hd26.1 (by norm_num)) (imul_nx (-46184621/10000000000) (46184621/10000000000) pt266.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26 : (-376232013/625000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (-5895002383/10000000000) := sin_encl2 _ (7741/2048) (iadd (-376232013/625000000) (-5895002383/10000000000) (imul_py (-5957446807/10000000000) (-744658473/1250000000) pt266.2 hd26.1 (by norm_num)) (imul_nx (-62265401/10000000000) (62265401/10000000000) pt266.1 hd26.2 (by norm_num)) (by norm_num))
  have hr26 : (-1584212193/10000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-7731213/50000000) := imul_px (-1584212193/10000000000) (-7731213/50000000) hp26 hc26 (by norm_num)
  have hi26 : (-1180563497/10000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (-285370907/2500000000) := imul_px (-1180563497/10000000000) (-285370907/2500000000) hp26 hs26 (by norm_num)
  have hS26 : (-33585234381/10000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (-6534861327/2000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (25492315483/10000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (26450526763/10000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (199217/1048576) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (3228779/16777216) := rpow_mid 27 (by norm_num) rp76 rp77 h1 h2
  have hx27 : (4001325/1048576) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (4017619/1048576) := imul_nn (4001325/1048576) (4017619/1048576) hT hL27 (by norm_num)
  have hd27 := dtrig _ (7831/2048) (8147/1048576) (by norm_num) hx27
  have hc27 : (-3905625323/5000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-241032783/312500000) := cos_encl2 _ (7831/2048) (isub (-3905625323/5000000000) (-241032783/312500000) (imul_py (-7762266997/10000000000) (-1552406541/2000000000) pt267.1 hd27.1 (by norm_num)) (imul_nx (-48983649/10000000000) (48983649/10000000000) pt267.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27 : (-3182424259/5000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (-6244039043/10000000000) := sin_encl2 _ (7831/2048) (iadd (-3182424259/5000000000) (-6244039043/10000000000) (imul_py (-6304538927/10000000000) (-3152174317/5000000000) pt267.2 hd27.1 (by norm_num)) (imul_nx (-60309591/10000000000) (60309591/10000000000) pt267.1 hd27.2 (by norm_num)) (by norm_num))
  have hr27 : (-375819237/2500000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-293077563/2000000000) := imul_px (-375819237/2500000000) (-293077563/2000000000) hp27 hc27 (by norm_num)
  have hi27 : (-306229133/2500000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (-59314667/500000000) := imul_px (-306229133/2500000000) (-59314667/500000000) hp27 hs27 (by norm_num)
  have hS27 : (-35088511329/10000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (-682793889/200000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (24267398951/10000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (25264233423/10000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (3129591/16777216) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (1585299/8388608) := rpow_mid 28 (by norm_num) rp79 rp80 h1 h2
  have hx28 : (126411/32768) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (126933/32768) := imul_nn (126411/32768) (126933/32768) hT hL28 (by norm_num)
  have hd28 := dtrig _ (7917/2048) (261/32768) (by norm_num) hx28
  have hc28 : (-94294101/125000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-1859438899/2500000000) := cos_encl2 _ (7917/2048) (isub (-94294101/125000000) (-1859438899/2500000000) (imul_py (-7490760647/10000000000) (-7490523029/10000000000) pt268.1 hd28.1 (by norm_num)) (imul_nx (-52767433/10000000000) (52767433/10000000000) pt268.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28 : (-83556307/125000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (-1641241319/2500000000) := sin_encl2 _ (7917/2048) (iadd (-83556307/125000000) (-1641241319/2500000000) (imul_py (-6624839993/10000000000) (-6624629843/10000000000) pt268.2 hd28.1 (by norm_num)) (imul_nx (-59664567/10000000000) (59664567/10000000000) pt268.1 hd28.2 (by norm_num)) (by norm_num))
  have hr28 : (-356398449/2500000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-693712621/5000000000) := imul_px (-356398449/2500000000) (-693712621/5000000000) hp28 hc28 (by norm_num)
  have hi28 : (-631626749/5000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (-612308271/5000000000) := imul_px (-631626749/5000000000) (-612308271/5000000000) hp28 hs28 (by norm_num)
  have hS28 : (-292112841/80000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (-8881779923/2500000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (23004145453/10000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (24039616881/10000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (1537369/8388608) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (3115453/16777216) := rpow_mid 29 (by norm_num) rp82 rp83 h1 h2
  have hx29 : (255505/65536) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (256559/65536) := imul_nn (255505/65536) (256559/65536) hT hL29 (by norm_num)
  have hd29 := dtrig _ (8001/2048) (527/65536) (by norm_num) hx29
  have hc29 : (-1453702593/2000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-286275351/400000000) := cos_encl2 _ (8001/2048) (isub (-1453702593/2000000000) (-286275351/400000000) (imul_py (-7212814973/10000000000) (-7212581767/10000000000) pt269.1 hd29.1 (by norm_num)) (imul_nx (-6962249/1250000000) (6962249/1250000000) pt269.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29 : (-1396884289/2000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (-6868195499/10000000000) := sin_encl2 _ (8001/2048) (iadd (-1396884289/2000000000) (-6868195499/10000000000) (imul_py (-1385284089/2000000000) (-6926196499/10000000000) pt269.2 hd29.1 (by norm_num)) (imul_nx (-58001/10000000) (58001/10000000) pt269.1 hd29.2 (by norm_num)) (by norm_num))
  have hr29 : (-1349729927/10000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-40988517/312500000) := imul_px (-1349729927/10000000000) (-40988517/312500000) hp29 hc29 (by norm_num)
  have hi29 : (-1296975419/10000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (-314681257/2500000000) := imul_px (-1296975419/10000000000) (-314681257/2500000000) hp29 hs29 (by norm_num)
  have hS29 : (-9465958763/2500000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (-9209688059/2500000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (10853585017/5000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (22780891853/10000000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (3022657/16777216) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (3063089/16777216) := rpow_mid 30 (by norm_num) rp85 rp86 h1 h2
  have hx30 : (4128987/1048576) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (4145957/1048576) := imul_nn (4128987/1048576) (4145957/1048576) hT hL30 (by norm_num)
  have hd30 := dtrig _ (8081/2048) (8485/1048576) (by norm_num) hx30
  have hc30 : (-6995102891/10000000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-6878306469/10000000000) := cos_encl2 _ (8081/2048) (isub (-6995102891/10000000000) (-6878306469/10000000000) (imul_py (-1387363647/2000000000) (-55492729/80000000) pt270.1 hd30.1 (by norm_num)) (imul_nx (-3642791/625000000) (3642791/625000000) pt270.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30 : (-7258947839/10000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-1786611893/2500000000) := sin_encl2 _ (8081/2048) (iadd (-7258947839/10000000000) (-1786611893/2500000000) (imul_py (-1440563123/2000000000) (-1800644949/2500000000) pt270.2 hd30.1 (by norm_num)) (imul_nx (-438533/78125000) (438533/78125000) pt270.1 hd30.2 (by norm_num)) (by norm_num))
  have hr30 : (-319281559/2500000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-247845187/2000000000) := imul_px (-319281559/2500000000) (-247845187/2000000000) hp30 hc30 (by norm_num)
  have hi30 : (-1325297551/10000000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-257507083/2000000000) := imul_px (-1325297551/10000000000) (-257507083/2000000000) hp30 hs30 (by norm_num)
  have hS30 : (-4892620161/1250000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-38077978171/10000000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (20381872483/10000000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (10746678219/5000000000) := SI_step 29 hI29 hi30 (by norm_num)
  have hL31 := logb31
  have hp31 : (743281/4194304) ≤ (((31:ℕ)):ℝ)^(-σ) ∧ (((31:ℕ)):ℝ)^(-σ) ≤ (3013279/16777216) := rpow_mid 31 (by norm_num) rp88 rp89 h1 h2
  have hx31 : (4168889/1048576) ≤ t * Real.log (((31:ℕ)):ℝ) ∧ t * Real.log (((31:ℕ)):ℝ) ≤ (4185927/1048576) := imul_nn (4168889/1048576) (4185927/1048576) hT hL31 (by norm_num)
  have hd31 := dtrig _ (8159/2048) (8519/1048576) (by norm_num) hx31
  have hc31 : (-3359074889/5000000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ≤ (-6596686729/10000000000) := cos_encl2 _ (8159/2048) (isub (-3359074889/5000000000) (-6596686729/10000000000) (imul_py (-416095507/625000000) (-1331461679/2000000000) pt271.1 hd31.1 (by norm_num)) (imul_nx (-30310833/5000000000) (30310833/5000000000) pt271.2 hd31.2 (by norm_num)) (by norm_num))
  have hs31 : (-1878952931/2500000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ≤ (-7407389269/10000000000) := sin_encl2 _ (8159/2048) (iadd (-1878952931/2500000000) (-7407389269/10000000000) (imul_py (-59693789/80000000) (-932684671/1250000000) pt271.2 hd31.1 (by norm_num)) (imul_nx (-54088099/10000000000) (54088099/10000000000) pt271.1 hd31.2 (by norm_num)) (by norm_num))
  have hr31 : (-1206616143/10000000000) ≤ rr 31 σ t ∧ rr 31 σ t ≤ (-1169012047/10000000000) := imul_px (-1206616143/10000000000) (-1169012047/10000000000) hp31 hc31 (by norm_num)
  have hi31 : (-269976111/2000000000) ≤ ii 31 σ t ∧ ii 31 σ t ≤ (-656339133/5000000000) := imul_px (-269976111/2000000000) (-656339133/5000000000) hp31 hs31 (by norm_num)
  have hS31 : (-40347577431/10000000000) ≤ SR 31 σ t ∧ SR 31 σ t ≤ (-19623495109/5000000000) := SR_step 30 hS30 hr31 (by norm_num)
  have hI31 : (2378998991/1250000000) ≤ SI 31 σ t ∧ SI 31 σ t ≤ (5045169543/2500000000) := SI_step 30 hI30 hi31 (by norm_num)
  have hL32 := logb32
  have hp32 : (2925937/16777216) ≤ (((32:ℕ)):ℝ)^(-σ) ∧ (((32:ℕ)):ℝ)^(-σ) ≤ (2965823/16777216) := rpow_mid 32 (by norm_num) rp91 rp92 h1 h2
  have hx32 : (4207591/1048576) ≤ t * Real.log (((32:ℕ)):ℝ) ∧ t * Real.log (((32:ℕ)):ℝ) ≤ (4225049/1048576) := imul_nn (4207591/1048576) (4225049/1048576) hT hL32 (by norm_num)
  have hd32 := dtrig _ (8235/2048) (8729/1048576) (by norm_num) hx32
  have hc32 : (-6440237681/10000000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ≤ (-6311757841/10000000000) := cos_encl2 _ (8235/2048) (isub (-6440237681/10000000000) (-6311757841/10000000000) (imul_py (-6376108227/10000000000) (-1275177459/2000000000) pt272.1 hd32.1 (by norm_num)) (imul_nx (-32064727/5000000000) (32064727/5000000000) pt272.2 hd32.2 (by norm_num)) (by norm_num))
  have hs32 : (-969583141/1250000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ≤ (-1912560201/2500000000) := sin_encl2 _ (8235/2048) (iadd (-969583141/1250000000) (-1912560201/2500000000) (imul_py (-770358643/1000000000) (-3851659751/5000000000) pt272.2 hd32.1 (by norm_num)) (imul_nx (-26539349/5000000000) (26539349/5000000000) pt272.1 hd32.2 (by norm_num)) (by norm_num))
  have hr32 : (-1138484779/10000000000) ≤ rr 32 σ t ∧ rr 32 σ t ≤ (-275191751/2500000000) := imul_px (-1138484779/10000000000) (-275191751/2500000000) hp32 hc32 (by norm_num)
  have hi32 : (-274239729/2000000000) ≤ ii 32 σ t ∧ ii 32 σ t ≤ (-1334197677/10000000000) := imul_px (-274239729/2000000000) (-1334197677/10000000000) hp32 hs32 (by norm_num)
  have hS32 : (-4148606221/1000000000) ≤ SR 32 σ t ∧ SR 32 σ t ≤ (-20173878611/5000000000) := SR_step 31 hS31 hr32 (by norm_num)
  have hI32 : (17660793283/10000000000) ≤ SI 32 σ t ∧ SI 32 σ t ≤ (3769296099/2000000000) := SI_step 31 hI31 hi32 (by norm_num)
  have hL33 := logb33
  have hp33 : (1440459/8388608) ≤ (((33:ℕ)):ℝ)^(-σ) ∧ (((33:ℕ)):ℝ)^(-σ) ≤ (2920541/16777216) := rpow_mid 33 (by norm_num) rp94 rp95 h1 h2
  have hx33 : (2122475/524288) ≤ t * Real.log (((33:ℕ)):ℝ) ∧ t * Real.log (((33:ℕ)):ℝ) ≤ (2131221/524288) := imul_nn (2122475/524288) (2131221/524288) hT hL33 (by norm_num)
  have hd33 := dtrig _ (2077/512) (4373/524288) (by norm_num) hx33
  have hc33 : (-6163634327/10000000000) ≤ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ≤ (-3015602329/5000000000) := cos_encl2 _ (2077/512) (isub (-6163634327/10000000000) (-3015602329/5000000000) (imul_py (-762190693/1250000000) (-6097313441/10000000000) pt273.1 hd33.1 (by norm_num)) (imul_nx (-66108783/10000000000) (66108783/10000000000) pt273.2 hd33.2 (by norm_num)) (by norm_num))
  have hs33 : (-7976776843/10000000000) ≤ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ≤ (-246087007/312500000) := sin_encl2 _ (2077/512) (iadd (-7976776843/10000000000) (-246087007/312500000) (imul_py (-1585183677/2000000000) (-3962821341/5000000000) pt273.2 hd33.1 (by norm_num)) (imul_nx (-25429229/5000000000) (25429229/5000000000) pt273.1 hd33.2 (by norm_num)) (by norm_num))
  have hr33 : (-1072951959/10000000000) ≤ rr 33 σ t ∧ rr 33 σ t ≤ (-517827453/5000000000) := imul_px (-1072951959/10000000000) (-517827453/5000000000) hp33 hc33 (by norm_num)
  have hi33 : (-277715967/2000000000) ≤ ii 33 σ t ∧ ii 33 σ t ≤ (-338056797/2500000000) := imul_px (-277715967/2000000000) (-338056797/2500000000) hp33 hs33 (by norm_num)
  have hS33 : (-42559014169/10000000000) ≤ SR 33 σ t ∧ SR 33 σ t ≤ (-1293231629/312500000) := SR_step 32 hS32 hr33 (by norm_num)
  have hI33 : (2034026681/1250000000) ≤ SI 33 σ t ∧ SI 33 σ t ≤ (17494253307/10000000000) := SI_step 32 hI32 hi33 (by norm_num)
  have hL34 := logb34
  have hp34 : (177369/1048576) ≤ (((34:ℕ)):ℝ)^(-σ) ∧ (((34:ℕ)):ℝ)^(-σ) ≤ (2877271/16777216) := rpow_mid 34 (by norm_num) rp97 rp98 h1 h2
  have hx34 : (4281193/1048576) ≤ t * Real.log (((34:ℕ)):ℝ) ∧ t * Real.log (((34:ℕ)):ℝ) ≤ (4298903/1048576) := imul_nn (4281193/1048576) (4298903/1048576) hT hL34 (by norm_num)
  have hd34 := dtrig _ (8379/2048) (8855/1048576) (by norm_num) hx34
  have hc34 : (-588781849/1000000000) ≤ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ≤ (-1437564127/2500000000) := cos_encl2 _ (8379/2048) (isub (-588781849/1000000000) (-1437564127/2500000000) (imul_py (-5819141247/10000000000) (-5818933751/10000000000) pt274.1 hd34.1 (by norm_num)) (imul_nx (-68677243/10000000000) (68677243/10000000000) pt274.2 hd34.2 (by norm_num)) (by norm_num))
  have hs34 : (-1636328759/2000000000) ≤ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ≤ (-1616614201/2000000000) := sin_encl2 _ (8379/2048) (iadd (-1636328759/2000000000) (-1616614201/2000000000) (imul_py (-1016562799/1250000000) (-1016526551/1250000000) pt274.2 hd34.1 (by norm_num)) (imul_nx (-49141403/10000000000) (49141403/10000000000) pt274.1 hd34.2 (by norm_num)) (by norm_num))
  have hr34 : (-1009753311/10000000000) ≤ rr 34 σ t ∧ rr 34 σ t ≤ (-486334441/5000000000) := imul_px (-1009753311/10000000000) (-486334441/5000000000) hp34 hc34 (by norm_num)
  have hi34 : (-280628281/2000000000) ≤ ii 34 σ t ∧ ii 34 σ t ≤ (-683634863/5000000000) := imul_px (-280628281/2000000000) (-683634863/5000000000) hp34 hs34 (by norm_num)
  have hS34 : (-1089219187/250000000) ≤ SR 34 σ t ∧ SR 34 σ t ≤ (-4235608101/1000000000) := SR_step 33 hS33 hr34 (by norm_num)
  have hI34 : (14869072043/10000000000) ≤ SI 34 σ t ∧ SI 34 σ t ≤ (16126983581/10000000000) := SI_step 33 hI33 hi34 (by norm_num)
  have hL35 := logb35
  have hp35 : (174797/1048576) ≤ (((35:ℕ)):ℝ)^(-σ) ∧ (((35:ℕ)):ℝ)^(-σ) ≤ (1417935/8388608) := rpow_mid 35 (by norm_num) rp100 rp101 h1 h2
  have hx35 : (4316385/1048576) ≤ t * Real.log (((35:ℕ)):ℝ) ∧ t * Real.log (((35:ℕ)):ℝ) ≤ (4334367/1048576) := imul_nn (4316385/1048576) (4334367/1048576) hT hL35 (by norm_num)
  have hd35 := dtrig _ (33/8) (8991/1048576) (by norm_num) hx35
  have hc35 : (-701658559/1250000000) ≤ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ≤ (-5470318331/10000000000) := cos_encl2 _ (33/8) (isub (-701658559/1250000000) (-5470318331/10000000000) (imul_py (-1108379053/2000000000) (-2770845769/5000000000) pt275.1 hd35.1 (by norm_num)) (imul_nx (-71373207/10000000000) (71373207/10000000000) pt275.2 hd35.2 (by norm_num)) (by norm_num))
  have hs35 : (-8371424049/10000000000) ≤ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ≤ (-8276080247/10000000000) := sin_encl2 _ (33/8) (iadd (-8371424049/10000000000) (-8276080247/10000000000) (imul_py (-4161952573/5000000000) (-166471983/200000000) pt275.2 hd35.1 (by norm_num)) (imul_nx (-47518903/10000000000) (47518903/10000000000) pt275.1 hd35.2 (by norm_num)) (by norm_num))
  have hr35 : (-474408259/5000000000) ≤ rr 35 σ t ∧ rr 35 σ t ≤ (-182379767/2000000000) := imul_px (-474408259/5000000000) (-182379767/2000000000) hp35 hc35 (by norm_num)
  have hi35 : (-70751519/500000000) ≤ ii 35 σ t ∧ ii 35 σ t ≤ (-137961769/1000000000) := imul_px (-70751519/500000000) (-137961769/1000000000) hp35 hs35 (by norm_num)
  have hS35 : (-22258791999/5000000000) ≤ SR 35 σ t ∧ SR 35 σ t ≤ (-8653595969/2000000000) := SR_step 34 hS34 hr35 (by norm_num)
  have hI35 : (13454041663/10000000000) ≤ SI 35 σ t ∧ SI 35 σ t ≤ (14747365891/10000000000) := SI_step 34 hI34 hi35 (by norm_num)
  have hL36 := logb36
  have hp36 : (2757331/16777216) ≤ (((36:ℕ)):ℝ)^(-σ) ∧ (((36:ℕ)):ℝ)^(-σ) ≤ (2796205/16777216) := rpow_mid 36 (by norm_num) rp103 rp104 h1 h2
  have hx36 : (4350135/1048576) ≤ t * Real.log (((36:ℕ)):ℝ) ∧ t * Real.log (((36:ℕ)):ℝ) ≤ (4368201/1048576) := imul_nn (4350135/1048576) (4368201/1048576) hT hL36 (by norm_num)
  have hd36 := dtrig _ (4257/1024) (9033/1048576) (by norm_num) hx36
  have hc36 : (-1336005241/2500000000) ≤ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ≤ (-2598705053/5000000000) := cos_encl2 _ (4257/1024) (isub (-1336005241/2500000000) (-2598705053/5000000000) (imul_py (-5270813323/10000000000) (-5270617747/10000000000) pt276.1 hd36.1 (by norm_num)) (imul_nx (-73207641/10000000000) (73207641/10000000000) pt276.2 hd36.2 (by norm_num)) (by norm_num))
  have hs36 : (-4271777037/5000000000) ≤ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ≤ (-8452427481/10000000000) := sin_encl2 _ (4257/1024) (iadd (-4271777037/5000000000) (-8452427481/10000000000) (imul_py (-8498148441/10000000000) (-4248916557/5000000000) pt276.2 hd36.1 (by norm_num)) (imul_nx (-45405633/10000000000) (45405633/10000000000) pt276.1 hd36.2 (by norm_num)) (by norm_num))
  have hr36 : (-111333863/1250000000) ≤ rr 36 σ t ∧ rr 36 σ t ≤ (-213548243/2500000000) := imul_px (-111333863/1250000000) (-213548243/2500000000) hp36 hc36 (by norm_num)
  have hi36 : (-355981717/2500000000) ≤ ii 36 σ t ∧ ii 36 σ t ≤ (-694577107/5000000000) := imul_px (-355981717/2500000000) (-694577107/5000000000) hp36 hs36 (by norm_num)
  have hS36 : (-22704127451/5000000000) ≤ SR 36 σ t ∧ SR 36 σ t ≤ (-44122172817/10000000000) := SR_step 35 hS35 hr36 (by norm_num)
  have hI36 : (2406022959/2000000000) ≤ SI 36 σ t ∧ SI 36 σ t ≤ (13358211677/10000000000) := SI_step 35 hI35 hi36 (by norm_num)
  have hL37 := logb37
  have hp37 : (679881/4194304) ≤ (((37:ℕ)):ℝ)^(-σ) ∧ (((37:ℕ)):ℝ)^(-σ) ≤ (172385/1048576) := rpow_mid 37 (by norm_num) rp106 rp107 h1 h2
  have hx37 : (2191925/524288) ≤ t * Real.log (((37:ℕ)):ℝ) ∧ t * Real.log (((37:ℕ)):ℝ) ≤ (2201035/524288) := imul_nn (2191925/524288) (2201035/524288) hT hL37 (by norm_num)
  have hd37 := dtrig _ (2145/512) (4555/524288) (by norm_num) hx37
  have hc37 : (-126738167/250000000) ≤ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ≤ (-4918800523/10000000000) := cos_encl2 _ (2145/512) (isub (-126738167/250000000) (-4918800523/10000000000) (imul_py (-998851569/2000000000) (-2497034679/5000000000) pt277.1 hd37.1 (by norm_num)) (imul_nx (-15053767/2000000000) (15053767/2000000000) pt277.2 hd37.2 (by norm_num)) (by norm_num))
  have hs37 : (-4353478357/5000000000) ≤ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ≤ (-861984979/1000000000) := sin_encl2 _ (2145/512) (iadd (-4353478357/5000000000) (-861984979/1000000000) (imul_py (-541472921/625000000) (-1082904971/1250000000) pt277.2 hd37.1 (by norm_num)) (imul_nx (-21694989/5000000000) (21694989/5000000000) pt277.1 hd37.2 (by norm_num)) (by norm_num))
  have hr37 : (-833425863/10000000000) ≤ rr 37 σ t ∧ rr 37 σ t ≤ (-398659589/5000000000) := imul_px (-833425863/10000000000) (-398659589/5000000000) hp37 hc37 (by norm_num)
  have hi37 : (-715708129/5000000000) ≤ ii 37 σ t ∧ ii 37 σ t ≤ (-1397245429/10000000000) := imul_px (-715708129/5000000000) (-1397245429/10000000000) hp37 hs37 (by norm_num)
  have hS37 : (-9248336153/2000000000) ≤ SR 37 σ t ∧ SR 37 σ t ≤ (-8983898399/2000000000) := SR_step 36 hS36 hr37 (by norm_num)
  have hI37 : (10598698537/10000000000) ≤ SI 37 σ t ∧ SI 37 σ t ≤ (1495120781/1250000000) := SI_step 36 hI36 hi37 (by norm_num)
  have hL38 := logb38
  have hp38 : (1341611/8388608) ≤ (((38:ℕ)):ℝ)^(-σ) ∧ (((38:ℕ)):ℝ)^(-σ) ≤ (1360813/8388608) := rpow_mid 38 (by norm_num) rp109 rp110 h1 h2
  have hx38 : (4416227/1048576) ≤ t * Real.log (((38:ℕ)):ℝ) ∧ t * Real.log (((38:ℕ)):ℝ) ≤ (4434205/1048576) := imul_nn (4416227/1048576) (4434205/1048576) hT hL38 (by norm_num)
  have hd38 := dtrig _ (8643/2048) (8989/1048576) (by norm_num) hx38
  have hc38 : (-4800981649/10000000000) ≤ Real.cos (t * Real.log (((38:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((38:ℕ)):ℝ)) ≤ (-290606653/625000000) := cos_encl2 _ (8643/2048) (isub (-4800981649/10000000000) (-290606653/625000000) (imul_py (-2362715433/5000000000) (-4725257231/10000000000) pt278.1 hd38.1 (by norm_num)) (imul_nx (-75550783/10000000000) (75550783/10000000000) pt278.2 hd38.2 (by norm_num)) (by norm_num))
  have hs38 : (-4426792409/5000000000) ≤ Real.sin (t * Real.log (((38:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((38:ℕ)):ℝ)) ≤ (-877224273/1000000000) := sin_encl2 _ (8643/2048) (iadd (-4426792409/5000000000) (-877224273/1000000000) (imul_py (-8813075691/10000000000) (-8812751857/10000000000) pt278.2 hd38.1 (by norm_num)) (imul_nx (-40509127/10000000000) (40509127/10000000000) pt278.1 hd38.2 (by norm_num)) (by norm_num))
  have hr38 : (-77882269/1000000000) ≤ rr 38 σ t ∧ rr 38 σ t ≤ (-743639149/10000000000) := imul_px (-77882269/1000000000) (-743639149/10000000000) hp38 hc38 (by norm_num)
  have hi38 : (-1436242261/10000000000) ≤ ii 38 σ t ∧ ii 38 σ t ≤ (-1402966659/10000000000) := imul_px (-1436242261/10000000000) (-1402966659/10000000000) hp38 hs38 (by norm_num)
  have hS38 : (-9404100691/2000000000) ≤ SR 38 σ t ∧ SR 38 σ t ≤ (-5707891393/1250000000) := SR_step 37 hS37 hr38 (by norm_num)
  have hI38 : (2290614069/2500000000) ≤ SI 38 σ t ∧ SI 38 σ t ≤ (10557999589/10000000000) := SI_step 37 hI37 hi38 (by norm_num)
  have hL39 := logb39
  have hp39 : (1324165/8388608) ≤ (((39:ℕ)):ℝ)^(-σ) ∧ (((39:ℕ)):ℝ)^(-σ) ≤ (2686507/16777216) := rpow_mid 39 (by norm_num) rp112 rp113 h1 h2
  have hx39 : (4447763/1048576) ≤ t * Real.log (((39:ℕ)):ℝ) ∧ t * Real.log (((39:ℕ)):ℝ) ≤ (4466157/1048576) := imul_nn (4447763/1048576) (4466157/1048576) hT hL39 (by norm_num)
  have hd39 := dtrig _ (8705/2048) (9197/1048576) (by norm_num) hx39
  have hc39 : (-2267511201/5000000000) ≤ Real.cos (t * Real.log (((39:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((39:ℕ)):ℝ)) ≤ (-17100839/39062500) := cos_encl2 _ (8705/2048) (isub (-2267511201/5000000000) (-17100839/39062500) (imul_py (-4456504303/10000000000) (-4456332883/10000000000) pt279.1 hd39.1 (by norm_num)) (imul_nx (-78518099/10000000000) (78518099/10000000000) pt279.2 hd39.2 (by norm_num)) (by norm_num))
  have hs39 : (-8991158421/10000000000) ≤ Real.sin (t * Real.log (((39:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((39:ℕ)):ℝ)) ≤ (-8912638593/10000000000) := sin_encl2 _ (8705/2048) (iadd (-8991158421/10000000000) (-8912638593/10000000000) (imul_py (-8952070677/10000000000) (-8951726337/10000000000) pt279.2 hd39.1 (by norm_num)) (imul_nx (-305373/78125000) (305373/78125000) pt279.1 hd39.2 (by norm_num)) (by norm_num))
  have hr39 : (-726185407/10000000000) ≤ rr 39 σ t ∧ rr 39 σ t ≤ (-138210037/2000000000) := imul_px (-726185407/10000000000) (-138210037/2000000000) hp39 hc39 (by norm_num)
  have hi39 : (-179967359/1250000000) ≤ ii 39 σ t ∧ ii 39 σ t ≤ (-35172117/250000000) := imul_px (-179967359/1250000000) (-35172117/250000000) hp39 hs39 (by norm_num)
  have hS39 : (-23873344431/5000000000) ≤ SR 39 σ t ∧ SR 39 σ t ≤ (-46354181329/10000000000) := SR_step 38 hS38 hr39 (by norm_num)
  have hI39 : (1930679351/2500000000) ≤ SI 39 σ t ∧ SI 39 σ t ≤ (9151114909/10000000000) := SI_step 38 hI38 hi39 (by norm_num)
  have hL40 := logb40
  have hp40 : (1307379/8388608) ≤ (((40:ℕ)):ℝ)^(-σ) ∧ (((40:ℕ)):ℝ)^(-σ) ≤ (2652713/16777216) := rpow_mid 40 (by norm_num) rp115 rp116 h1 h2
  have hx40 : (1119625/262144) ≤ t * Real.log (((40:ℕ)):ℝ) ∧ t * Real.log (((40:ℕ)):ℝ) ≤ (1124215/262144) := imul_nn (1119625/262144) (1124215/262144) hT hL40 (by norm_num)
  have hd40 := dtrig _ (8765/2048) (2295/262144) (by norm_num) hx40
  have hc40 : (-4271843937/10000000000) ≤ Real.cos (t * Real.log (((40:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((40:ℕ)):ℝ)) ≤ (-4112718871/10000000000) := cos_encl2 _ (8765/2048) (isub (-4271843937/10000000000) (-4112718871/10000000000) (imul_py (-524045217/1250000000) (-262012567/625000000) pt280.1 hd40.1 (by norm_num)) (imul_nx (-79482201/10000000000) (79482201/10000000000) pt280.2 hd40.2 (by norm_num)) (by norm_num))
  have hs40 : (-911547511/1000000000) ≤ Real.sin (t * Real.log (((40:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((40:ℕ)):ℝ)) ≤ (-1130215149/1250000000) := sin_encl2 _ (8765/2048) (iadd (-911547511/1000000000) (-1130215149/1250000000) (imul_py (-9078772113/10000000000) (-9078424189/10000000000) pt280.2 hd40.1 (by norm_num)) (imul_nx (-36702997/10000000000) (36702997/10000000000) pt280.1 hd40.2 (by norm_num)) (by norm_num))
  have hr40 : (-675438401/10000000000) ≤ rr 40 σ t ∧ rr 40 σ t ≤ (-640974317/10000000000) := imul_px (-675438401/10000000000) (-640974317/10000000000) hp40 hc40 (by norm_num)
  have hi40 : (-720642189/5000000000) ≤ ii 40 σ t ∧ ii 40 σ t ≤ (-281833563/2000000000) := imul_px (-720642189/5000000000) (-281833563/2000000000) hp40 hs40 (by norm_num)
  have hS40 : (-48422127263/10000000000) ≤ SR 40 σ t ∧ SR 40 σ t ≤ (-23497577823/5000000000) := SR_step 39 hS39 hr40 (by norm_num)
  have hI40 : (3140716513/5000000000) ≤ SI 40 σ t ∧ SI 40 σ t ≤ (3870973547/5000000000) := SI_step 39 hI39 hi40 (by norm_num)
  have hL41 := logb41
  have hp41 : (322803/2097152) ≤ (((41:ℕ)):ℝ)^(-σ) ∧ (((41:ℕ)):ℝ)^(-σ) ≤ (2620163/16777216) := rpow_mid 41 (by norm_num) rp118 rp119 h1 h2
  have hx41 : (1127005/262144) ≤ t * Real.log (((41:ℕ)):ℝ) ∧ t * Real.log (((41:ℕ)):ℝ) ≤ (1131683/262144) := imul_nn (1127005/262144) (1131683/262144) hT hL41 (by norm_num)
  have hd41 := dtrig _ (8823/2048) (2339/262144) (by norm_num) hx41
  have hc41 : (-4015634119/10000000000) ≤ Real.cos (t * Real.log (((41:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((41:ℕ)):ℝ)) ≤ (-1925705981/5000000000) := cos_encl2 _ (8823/2048) (isub (-4015634119/10000000000) (-1925705981/5000000000) (imul_py (-983400333/2500000000) (-3933444749/10000000000) pt281.1 hd41.1 (by norm_num)) (imul_nx (-82032787/10000000000) (82032787/10000000000) pt281.2 hd41.2 (by norm_num)) (by norm_num))
  have hs41 : (-2307235643/2500000000) ≤ Real.sin (t * Real.log (((41:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((41:ℕ)):ℝ)) ≤ (-9158380877/10000000000) := sin_encl2 _ (8823/2048) (iadd (-2307235643/2500000000) (-9158380877/10000000000) (imul_py (-9193844711/10000000000) (-4596739369/5000000000) pt281.2 hd41.1 (by norm_num)) (imul_nx (-35097861/10000000000) (35097861/10000000000) pt281.1 hd41.2 (by norm_num)) (by norm_num))
  have hr41 : (-627137181/10000000000) ≤ rr 41 σ t ∧ rr 41 σ t ≤ (-296413263/5000000000) := imul_px (-627137181/10000000000) (-296413263/5000000000) hp41 hc41 (by norm_num)
  have hi41 : (-288263963/2000000000) ≤ ii 41 σ t ∧ ii 41 σ t ≤ (-704849439/5000000000) := imul_px (-288263963/2000000000) (-704849439/5000000000) hp41 hs41 (by norm_num)
  have hS41 : (-12262316111/2500000000) ≤ SR 41 σ t ∧ SR 41 σ t ≤ (-11896995543/2500000000) := SR_step 40 hS40 hr41 (by norm_num)
  have hI41 : (4840113211/10000000000) ≤ SI 41 σ t ∧ SI 41 σ t ≤ (791531027/1250000000) := SI_step 40 hI40 hi41 (by norm_num)
  have hL42 := logb42
  have hp42 : (318907/2097152) ≤ (((42:ℕ)):ℝ)^(-σ) ∧ (((42:ℕ)):ℝ)^(-σ) ≤ (2588783/16777216) := rpow_mid 42 (by norm_num) rp121 rp122 h1 h2
  have hx42 : (2268867/524288) ≤ t * Real.log (((42:ℕ)):ℝ) ∧ t * Real.log (((42:ℕ)):ℝ) ≤ (2278205/524288) := imul_nn (2268867/524288) (2278205/524288) hT hL42 (by norm_num)
  have hd42 := dtrig _ (8881/2048) (4669/524288) (by norm_num) hx42
  have hc42 : (-1877260151/5000000000) ≤ Real.cos (t * Real.log (((42:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((42:ℕ)):ℝ)) ≤ (-3588706567/10000000000) := cos_encl2 _ (8881/2048) (isub (-1877260151/5000000000) (-3588706567/10000000000) (imul_py (-458960779/1250000000) (-3671540637/10000000000) pt282.1 hd42.1 (by norm_num)) (imul_nx (-8283407/1000000000) (8283407/1000000000) pt282.2 hd42.2 (by norm_num)) (by norm_num))
  have hs42 : (-1866848369/2000000000) ≤ Real.sin (t * Real.log (((42:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((42:ℕ)):ℝ)) ≤ (-4634238629/5000000000) := sin_encl2 _ (8881/2048) (iadd (-1866848369/2000000000) (-4634238629/5000000000) (imul_py (-930154397/1000000000) (-9301175133/10000000000) pt282.2 hd42.1 (by norm_num)) (imul_nx (-261583/80000000) (261583/80000000) pt282.1 hd42.2 (by norm_num)) (by norm_num))
  have hr42 : (-579335591/10000000000) ≤ rr 42 σ t ∧ rr 42 σ t ≤ (-68215349/1250000000) := imul_px (-579335591/10000000000) (-68215349/1250000000) hp42 hc42 (by norm_num)
  have hi42 : (-180038263/1250000000) ≤ ii 42 σ t ∧ ii 42 σ t ≤ (-1409426821/10000000000) := imul_px (-180038263/1250000000) (-1409426821/10000000000) hp42 hs42 (by norm_num)
  have hS42 : (-9925720007/2000000000) ≤ SR 42 σ t ∧ SR 42 σ t ≤ (-12033426241/2500000000) := SR_step 41 hS41 hr42 (by norm_num)
  have hI42 : (3399807107/10000000000) ≤ SI 42 σ t ∧ SI 42 σ t ≤ (984564279/2000000000) := SI_step 41 hI41 hi42 (by norm_num)
  have hL43 := logb43
  have hp43 : (78787/524288) ≤ (((43:ℕ)):ℝ)^(-σ) ∧ (((43:ℕ)):ℝ)^(-σ) ≤ (319813/2097152) := rpow_mid 43 (by norm_num) rp124 rp125 h1 h2
  have hx43 : (4566301/1048576) ≤ t * Real.log (((43:ℕ)):ℝ) ∧ t * Real.log (((43:ℕ)):ℝ) ≤ (4585187/1048576) := imul_nn (4566301/1048576) (4585187/1048576) hT hL43 (by norm_num)
  have hd43 := dtrig _ (8937/2048) (9443/1048576) (by norm_num) hx43
  have hc43 : (-3500644491/10000000000) ≤ Real.cos (t * Real.log (((43:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((43:ℕ)):ℝ)) ≤ (-133249183/400000000) := cos_encl2 _ (8937/2048) (isub (-3500644491/10000000000) (-133249183/400000000) (imul_py (-3416006293/10000000000) (-3415867773/10000000000) pt283.1 hd43.1 (by norm_num)) (imul_nx (-42319099/5000000000) (42319099/5000000000) pt283.2 hd43.2 (by norm_num)) (by norm_num))
  have hs43 : (-4714607529/5000000000) ≤ Real.sin (t * Real.log (((43:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((43:ℕ)):ℝ)) ≤ (-4683653971/5000000000) := sin_encl2 _ (8937/2048) (iadd (-4714607529/5000000000) (-4683653971/5000000000) (imul_py (-4699226027/5000000000) (-4699035473/5000000000) pt283.2 hd43.1 (by norm_num)) (imul_nx (-7690751/2500000000) (7690751/2500000000) pt283.1 hd43.2 (by norm_num)) (by norm_num))
  have hr43 : (-133460953/2500000000) ≤ rr 43 σ t ∧ rr 43 σ t ≤ (-100119623/2000000000) := imul_px (-133460953/2500000000) (-100119623/2000000000) hp43 hc43 (by norm_num)
  have hi43 : (-1437943247/10000000000) ≤ ii 43 σ t ∧ ii 43 σ t ≤ (-56306617/400000000) := imul_px (-1437943247/10000000000) (-56306617/400000000) hp43 hs43 (by norm_num)
  have hS43 : (-50162443847/10000000000) ≤ SR 43 σ t ∧ SR 43 σ t ≤ (-48634303079/10000000000) := SR_step 42 hS42 hr43 (by norm_num)
  have hI43 : (98093193/500000000) ≤ SI 43 σ t ∧ SI 43 σ t ≤ (351515597/1000000000) := SI_step 42 hI42 hi43 (by norm_num)
  have hL44 := logb44
  have hp44 : (2492145/16777216) ≤ (((44:ℕ)):ℝ)^(-σ) ∧ (((44:ℕ)):ℝ)^(-σ) ≤ (2529263/16777216) := rpow_mid 44 (by norm_num) rp127 rp128 h1 h2
  have hx44 : (4593971/1048576) ≤ t * Real.log (((44:ℕ)):ℝ) ∧ t * Real.log (((44:ℕ)):ℝ) ≤ (4612813/1048576) := imul_nn (4593971/1048576) (4612813/1048576) hT hL44 (by norm_num)
  have hd44 := dtrig _ (8991/2048) (9421/1048576) (by norm_num) hx44
  have hc44 : (-650451537/2000000000) ≤ Real.cos (t * Real.log (((44:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((44:ℕ)):ℝ)) ≤ (-1540844119/5000000000) := cos_encl2 _ (8991/2048) (isub (-650451537/2000000000) (-1540844119/5000000000) (imul_py (-5067259/16000000) (-395863631/1250000000) pt284.1 hd44.1 (by norm_num)) (imul_nx (-8522081/1000000000) (8522081/1000000000) pt284.2 hd44.2 (by norm_num)) (by norm_num))
  have hs44 : (-9513699701/10000000000) ≤ Real.sin (t * Real.log (((44:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((44:ℕ)):ℝ)) ≤ (-4728203981/5000000000) := sin_encl2 _ (8991/2048) (iadd (-9513699701/10000000000) (-4728203981/5000000000) (imul_py (-37940981/40000000) (-9484862413/10000000000) pt284.2 hd44.1 (by norm_num)) (imul_nx (-28454451/10000000000) (28454451/10000000000) pt284.1 hd44.2 (by norm_num)) (by norm_num))
  have hr44 : (-490296783/10000000000) ≤ rr 44 σ t ∧ rr 44 σ t ≤ (-228882251/5000000000) := imul_px (-490296783/10000000000) (-228882251/5000000000) hp44 hc44 (by norm_num)
  have hi44 : (-2294793/16000000) ≤ ii 44 σ t ∧ ii 44 σ t ≤ (-280937431/2000000000) := imul_px (-2294793/16000000) (-280937431/2000000000) hp44 hs44 (by norm_num)
  have hS44 : (-5065274063/1000000000) ≤ SR 44 σ t ∧ SR 44 σ t ≤ (-49092067581/10000000000) := SR_step 43 hS43 hr44 (by norm_num)
  have hI44 : (105523647/2000000000) ≤ SI 44 σ t ∧ SI 44 σ t ≤ (422093763/2000000000) := SI_step 43 hI43 hi44 (by norm_num)
  have hL45 := logb45
  have hp45 : (2464083/16777216) ≤ (((45:ℕ)):ℝ)^(-σ) ∧ (((45:ℕ)):ℝ)^(-σ) ≤ (1250501/8388608) := rpow_mid 45 (by norm_num) rp130 rp131 h1 h2
  have hx45 : (4621495/1048576) ≤ t * Real.log (((45:ℕ)):ℝ) ∧ t * Real.log (((45:ℕ)):ℝ) ≤ (4640585/1048576) := imul_nn (4621495/1048576) (4640585/1048576) hT hL45 (by norm_num)
  have hd45 := dtrig _ (9045/2048) (9545/1048576) (by norm_num) hx45
  have hc45 : (-1501469151/5000000000) ≤ Real.cos (t * Real.log (((45:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((45:ℕ)):ℝ)) ≤ (-282867243/1000000000) := cos_encl2 _ (9045/2048) (isub (-1501469151/5000000000) (-282867243/1000000000) (imul_py (-291586577/1000000000) (-1457872481/5000000000) pt285.1 hd45.1 (by norm_num)) (imul_nx (-21768133/2500000000) (21768133/2500000000) pt285.2 hd45.2 (by norm_num)) (by norm_num))
  have hs45 : (-9591987019/10000000000) ≤ Real.sin (t * Real.log (((45:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((45:ℕ)):ℝ)) ≤ (-9538505503/10000000000) := sin_encl2 _ (9045/2048) (iadd (-9591987019/10000000000) (-9538505503/10000000000) (imul_py (-9565444413/10000000000) (-9565048109/10000000000) pt285.2 hd45.1 (by norm_num)) (imul_nx (-13271303/5000000000) (13271303/5000000000) pt285.1 hd45.2 (by norm_num)) (by norm_num))
  have hr45 : (-55956503/1250000000) ≤ rr 45 σ t ∧ rr 45 σ t ≤ (-415449359/10000000000) := imul_px (-55956503/1250000000) (-415449359/10000000000) hp45 hc45 (by norm_num)
  have hi45 : (-714945159/5000000000) ≤ ii 45 σ t ∧ ii 45 σ t ≤ (-87557991/625000000) := imul_px (-714945159/5000000000) (-87557991/625000000) hp45 hs45 (by norm_num)
  have hS45 : (-25550196327/5000000000) ≤ SR 45 σ t ∧ SR 45 σ t ≤ (-2475375847/500000000) := SR_step 44 hS44 hr45 (by norm_num)
  have hI45 : (-902272083/10000000000) ≤ SI 45 σ t ∧ SI 45 σ t ≤ (709540959/10000000000) := SI_step 44 hI44 hi45 (by norm_num)
  have hL46 := logb46
  have hp46 : (2436943/16777216) ≤ (((46:ℕ)):ℝ)^(-σ) ∧ (((46:ℕ)):ℝ)^(-σ) ≤ (618417/4194304) := rpow_mid 46 (by norm_num) rp133 rp134 h1 h2
  have hx46 : (2324089/524288) ≤ t * Real.log (((46:ℕ)):ℝ) ∧ t * Real.log (((46:ℕ)):ℝ) ≤ (2333575/524288) := imul_nn (2324089/524288) (2333575/524288) hT hL46 (by norm_num)
  have hd46 := dtrig _ (9097/2048) (4743/524288) (by norm_num) hx46
  have hc46 : (-2759255517/10000000000) ≤ Real.cos (t * Real.log (((46:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((46:ℕ)):ℝ)) ≤ (-161549621/625000000) := cos_encl2 _ (9097/2048) (isub (-2759255517/10000000000) (-161549621/625000000) (imul_py (-1336039699/5000000000) (-534394011/2000000000) pt286.1 hd46.1 (by norm_num)) (imul_nx (-87176119/10000000000) (87176119/10000000000) pt286.2 hd46.2 (by norm_num)) (by norm_num))
  have hs46 : (-75473141/78125000) ≤ Real.sin (t * Real.log (((46:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((46:ℕ)):ℝ)) ≤ (-9611821499/10000000000) := sin_encl2 _ (9097/2048) (iadd (-75473141/78125000) (-9611821499/10000000000) (imul_py (-1927277787/2000000000) (-2408998653/2500000000) pt286.2 hd46.1 (by norm_num)) (imul_nx (-24173113/10000000000) (24173113/10000000000) pt286.1 hd46.2 (by norm_num)) (by norm_num))
  have hr46 : (-81366087/2000000000) ≤ rr 46 σ t ∧ rr 46 σ t ≤ (-93862347/2500000000) := imul_px (-81366087/2000000000) (-93862347/2500000000) hp46 hc46 (by norm_num)
  have hi46 : (-71218679/500000000) ≤ ii 46 σ t ∧ ii 46 σ t ≤ (-1396147079/10000000000) := imul_px (-71218679/500000000) (-1396147079/10000000000) hp46 hs46 (by norm_num)
  have hS46 : (-51507223089/10000000000) ≤ SR 46 σ t ∧ SR 46 σ t ≤ (-6235370791/1250000000) := SR_step 45 hS45 hr46 (by norm_num)
  have hI46 : (-2326645663/10000000000) ≤ SI 46 σ t ∧ SI 46 σ t ≤ (-17165153/250000000) := SI_step 45 hI45 hi46 (by norm_num)
  have hL47 := logb47
  have hp47 : (602669/4194304) ≤ (((47:ℕ)):ℝ)^(-σ) ∧ (((47:ℕ)):ℝ)^(-σ) ≤ (2447211/16777216) := rpow_mid 47 (by norm_num) rp136 rp137 h1 h2
  have hx47 : (292143/65536) ≤ t * Real.log (((47:ℕ)):ℝ) ∧ t * Real.log (((47:ℕ)):ℝ) ≤ (293329/65536) := imul_nn (292143/65536) (293329/65536) hT hL47 (by norm_num)
  have hd47 := dtrig _ (2287/512) (593/65536) (by norm_num) hx47
  have hc47 : (-1259538277/5000000000) ≤ Real.cos (t * Real.log (((47:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((47:ℕ)):ℝ)) ≤ (-2343438029/10000000000) := cos_encl2 _ (2287/512) (isub (-1259538277/5000000000) (-2343438029/10000000000) (imul_py (-1215653529/5000000000) (-97248301/400000000) pt287.1 hd47.1 (by norm_num)) (imul_nx (-10971187/1250000000) (10971187/1250000000) pt287.2 hd47.2 (by norm_num)) (by norm_num))
  have hs47 : (-9721934951/10000000000) ≤ Real.sin (t * Real.log (((47:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((47:ℕ)):ℝ)) ≤ (-241938467/250000000) := sin_encl2 _ (2287/512) (iadd (-9721934951/10000000000) (-241938467/250000000) (imul_py (-9699935361/10000000000) (-969953827/1000000000) pt287.2 hd47.1 (by norm_num)) (imul_nx (-2199959/1000000000) (2199959/1000000000) pt287.1 hd47.2 (by norm_num)) (by norm_num))
  have hr47 : (-367445461/10000000000) ≤ rr 47 σ t ∧ rr 47 σ t ≤ (-2104517/62500000) := imul_px (-367445461/10000000000) (-2104517/62500000) hp47 hc47 (by norm_num)
  have hi47 : (-709045713/5000000000) ≤ ii 47 σ t ∧ ii 47 σ t ≤ (-1390541209/10000000000) := imul_px (-709045713/5000000000) (-1390541209/10000000000) hp47 hs47 (by norm_num)
  have hS47 : (-1037493371/200000000) ≤ SR 47 σ t ∧ SR 47 σ t ≤ (-6277461131/1250000000) := SR_step 46 hS46 hr47 (by norm_num)
  have hI47 : (-3744737089/10000000000) ≤ SI 47 σ t ∧ SI 47 σ t ≤ (-2077147329/10000000000) := SI_step 46 hI46 hi47 (by norm_num)
  have hL48 := logb48
  have hp48 : (2385237/16777216) ≤ (((48:ℕ)):ℝ)^(-σ) ∧ (((48:ℕ)):ℝ)^(-σ) ≤ (2421585/16777216) := rpow_mid 48 (by norm_num) rp139 rp140 h1 h2
  have hx48 : (587481/131072) ≤ t * Real.log (((48:ℕ)):ℝ) ∧ t * Real.log (((48:ℕ)):ℝ) ≤ (589863/131072) := imul_nn (587481/131072) (589863/131072) hT hL48 (by norm_num)
  have hd48 := dtrig _ (4599/1024) (1191/131072) (by norm_num) hx48
  have hc48 : (-285305471/1250000000) ≤ Real.cos (t * Real.log (((48:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((48:ℕ)):ℝ)) ≤ (-1052524037/5000000000) := cos_encl2 _ (4599/1024) (isub (-285305471/1250000000) (-1052524037/5000000000) (imul_py (-438758241/2000000000) (-2193700637/10000000000) pt288.1 hd48.1 (by norm_num)) (imul_nx (-88652563/10000000000) (88652563/10000000000) pt288.2 hd48.2 (by norm_num)) (by norm_num))
  have hs48 : (-9776331007/10000000000) ≤ Real.sin (t * Real.log (((48:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((48:ℕ)):ℝ)) ≤ (-608503749/625000000) := sin_encl2 _ (4599/1024) (iadd (-9776331007/10000000000) (-608503749/625000000) (imul_py (-2439099221/2500000000) (-9755994107/10000000000) pt288.2 hd48.1 (by norm_num)) (imul_nx (-19934123/10000000000) (19934123/10000000000) pt288.1 hd48.2 (by norm_num)) (by norm_num))
  have hr48 : (-82360679/2500000000) ≤ rr 48 σ t ∧ rr 48 σ t ≤ (-299277219/10000000000) := imul_px (-82360679/2500000000) (-299277219/10000000000) hp48 hc48 (by norm_num)
  have hi48 : (-1411093267/10000000000) ≤ ii 48 σ t ∧ ii 48 σ t ≤ (-1384187371/10000000000) := imul_px (-1411093267/10000000000) (-1384187371/10000000000) hp48 hs48 (by norm_num)
  have hS48 : (-26102055633/5000000000) ≤ SR 48 σ t ∧ SR 48 σ t ≤ (-50518966267/10000000000) := SR_step 47 hS47 hr48 (by norm_num)
  have hI48 : (-1288957589/2500000000) ≤ SI 48 σ t ∧ SI 48 σ t ≤ (-34613347/100000000) := SI_step 47 hI47 hi48 (by norm_num)
  have hL49 := logb49
  have hp49 : (1180291/8388608) ≤ (((49:ℕ)):ℝ)^(-σ) ∧ (((49:ℕ)):ℝ)^(-σ) ≤ (599187/4194304) := rpow_mid 49 (by norm_num) rp142 rp143 h1 h2
  have hx49 : (4724881/1048576) ≤ t * Real.log (((49:ℕ)):ℝ) ∧ t * Real.log (((49:ℕ)):ℝ) ≤ (4744047/1048576) := imul_nn (4724881/1048576) (4744047/1048576) hT hL49 (by norm_num)
  have hd49 := dtrig _ (9247/2048) (9583/1048576) (by norm_num) hx49
  have hc49 : (-2049374611/10000000000) ≤ Real.cos (t * Real.log (((49:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((49:ℕ)):ℝ)) ≤ (-18700559/100000000) := cos_encl2 _ (9247/2048) (isub (-2049374611/10000000000) (-18700559/100000000) (imul_py (-1959756177/10000000000) (-979837167/5000000000) pt289.1 hd49.1 (by norm_num)) (imul_nx (-44809217/5000000000) (44809217/5000000000) pt289.2 hd49.2 (by norm_num)) (by norm_num))
  have hs49 : (-491199901/500000000) ≤ Real.sin (t * Real.log (((49:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((49:ℕ)):ℝ)) ≤ (-61173549/62500000) := sin_encl2 _ (9247/2048) (iadd (-491199901/500000000) (-61173549/62500000) (imul_py (-1225760961/1250000000) (-2451419543/2500000000) pt289.2 hd49.1 (by norm_num)) (imul_nx (-4477583/2500000000) (4477583/2500000000) pt289.1 hd49.2 (by norm_num)) (by norm_num))
  have hr49 : (-292768151/10000000000) ≤ rr 49 σ t ∧ rr 49 σ t ≤ (-263119953/10000000000) := imul_px (-292768151/10000000000) (-263119953/10000000000) hp49 hc49 (by norm_num)
  have hi49 : (-701714981/5000000000) ≤ ii 49 σ t ∧ ii 49 σ t ≤ (-13771551/100000000) := imul_px (-701714981/5000000000) (-13771551/100000000) hp49 hs49 (by norm_num)
  have hS49 : (-52496879417/10000000000) ≤ SR 49 σ t ∧ SR 49 σ t ≤ (-2539104311/500000000) := SR_step 48 hS48 hr49 (by norm_num)
  have hI49 : (-3279630159/5000000000) ≤ SI 49 σ t ∧ SI 49 σ t ≤ (-24192449/50000000) := SI_step 48 hI48 hi49 (by norm_num)
  have hL50 := logb50
  have hp50 : (73021/524288) ≤ (((50:ℕ)):ℝ)^(-σ) ∧ (((50:ℕ)):ℝ)^(-σ) ≤ (2372659/16777216) := rpow_mid 50 (by norm_num) rp145 rp146 h1 h2
  have hx50 : (148419/32768) ≤ t * Real.log (((50:ℕ)):ℝ) ∧ t * Real.log (((50:ℕ)):ℝ) ≤ (149021/32768) := imul_nn (148419/32768) (149021/32768) hT hL50 (by norm_num)
  have hd50 := dtrig _ (9295/2048) (301/32768) (by norm_num) hx50
  have hc50 : (-363976523/2000000000) ≤ Real.cos (t * Real.log (((50:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((50:ℕ)):ℝ)) ≤ (-1638862021/10000000000) := cos_encl2 _ (9295/2048) (isub (-363976523/2000000000) (-1638862021/10000000000) (imul_py (-2161761/12500000) (-432333959/2500000000) pt290.1 hd50.1 (by norm_num)) (imul_nx (-18094763/2000000000) (18094763/2000000000) pt290.2 hd50.2 (by norm_num)) (by norm_num))
  have hs50 : (-9865208057/10000000000) ≤ Real.sin (t * Real.log (((50:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((50:ℕ)):ℝ)) ≤ (-9833020543/10000000000) := sin_encl2 _ (9295/2048) (iadd (-9865208057/10000000000) (-9833020543/10000000000) (imul_py (-9849322069/10000000000) (-9848906531/10000000000) pt290.2 hd50.1 (by norm_num)) (imul_nx (-3971497/2500000000) (3971497/2500000000) pt290.1 hd50.2 (by norm_num)) (by norm_num))
  have hr50 : (-64342631/2500000000) ≤ rr 50 σ t ∧ rr 50 σ t ≤ (-228254973/10000000000) := imul_px (-64342631/2500000000) (-228254973/10000000000) hp50 hc50 (by norm_num)
  have hi50 : (-1395152491/10000000000) ≤ ii 50 σ t ∧ ii 50 σ t ≤ (-136950873/1000000000) := imul_px (-1395152491/10000000000) (-136950873/1000000000) hp50 hs50 (by norm_num)
  have hS50 : (-52754249941/10000000000) ≤ SR 50 σ t ∧ SR 50 σ t ≤ (-51010341193/10000000000) := SR_step 49 hS49 hr50 (by norm_num)
  have hI50 : (-7954412809/10000000000) ≤ SI 50 σ t ∧ SI 50 σ t ≤ (-620799853/1000000000) := SI_step 49 hI49 hi50 (by norm_num)
  have hL51 := logb51
  have hp51 : (2313471/16777216) ≤ (((51:ℕ)):ℝ)^(-σ) ∧ (((51:ℕ)):ℝ)^(-σ) ≤ (2349283/16777216) := rpow_mid 51 (by norm_num) rp148 rp149 h1 h2
  have hx51 : (596679/131072) ≤ t * Real.log (((51:ℕ)):ℝ) ∧ t * Real.log (((51:ℕ)):ℝ) ≤ (599097/131072) := imul_nn (596679/131072) (599097/131072) hT hL51 (by norm_num)
  have hd51 := dtrig _ (4671/1024) (1209/131072) (by norm_num) hx51
  have hc51 : (-1594130669/10000000000) ≤ Real.cos (t * Real.log (((51:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((51:ℕ)):ℝ)) ≤ (-705841699/5000000000) := cos_encl2 _ (4671/1024) (isub (-1594130669/10000000000) (-705841699/5000000000) (imul_py (-751469501/5000000000) (-300575013/2000000000) pt291.1 hd51.1 (by norm_num)) (imul_nx (-91191667/10000000000) (91191667/10000000000) pt291.2 hd51.2 (by norm_num)) (by norm_num))
  have hs51 : (-4950138321/5000000000) ≤ Real.sin (t * Real.log (((51:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((51:ℕ)):ℝ)) ≤ (-9872130033/10000000000) := sin_encl2 _ (4671/1024) (iadd (-4950138321/5000000000) (-9872130033/10000000000) (imul_py (-79091309/80000000) (-197719861/200000000) pt291.2 hd51.1 (by norm_num)) (imul_nx (-13863017/10000000000) (13863017/10000000000) pt291.1 hd51.2 (by norm_num)) (by norm_num))
  have hr51 : (-44644643/2000000000) ≤ rr 51 σ t ∧ rr 51 σ t ≤ (-19466213/1000000000) := imul_px (-44644643/2000000000) (-19466213/1000000000) hp51 hc51 (by norm_num)
  have hi51 : (-1386317707/10000000000) ≤ ii 51 σ t ∧ ii 51 σ t ≤ (-1361303719/10000000000) := imul_px (-1386317707/10000000000) (-1361303719/10000000000) hp51 hs51 (by norm_num)
  have hS51 : (-13244368289/2500000000) ≤ SR 51 σ t ∧ SR 51 σ t ≤ (-51205003323/10000000000) := SR_step 50 hS50 hr51 (by norm_num)
  have hI51 : (-2335182629/2500000000) ≤ SI 51 σ t ∧ SI 51 σ t ≤ (-7569302249/10000000000) := SI_step 50 hI50 hi51 (by norm_num)
  have hL52 := logb52
  have hp52 : (2290945/16777216) ≤ (((52:ℕ)):ℝ)^(-σ) ∧ (((52:ℕ)):ℝ)^(-σ) ≤ (290823/2097152) := rpow_mid 52 (by norm_num) rp151 rp152 h1 h2
  have hx52 : (2398433/524288) ≤ t * Real.log (((52:ℕ)):ℝ) ∧ t * Real.log (((52:ℕ)):ℝ) ≤ (2408223/524288) := imul_nn (2398433/524288) (2408223/524288) hT hL52 (by norm_num)
  have hd52 := dtrig _ (2347/512) (4895/524288) (by norm_num) hx52
  have hc52 : (-274623309/2000000000) ≤ Real.cos (t * Real.log (((52:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((52:ℕ)):ℝ)) ≤ (-14848357/125000000) := cos_encl2 _ (2347/512) (isub (-274623309/2000000000) (-14848357/125000000) (imul_py (-1280520459/10000000000) (-640232323/5000000000) pt292.1 hd52.1 (by norm_num)) (imul_nx (-46298043/5000000000) (46298043/5000000000) pt292.2 hd52.2 (by norm_num)) (by norm_num))
  have hs52 : (-9929630037/10000000000) ≤ Real.sin (t * Real.log (((52:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((52:ℕ)):ℝ)) ≤ (-9905286689/10000000000) := sin_encl2 _ (2347/512) (iadd (-9929630037/10000000000) (-9905286689/10000000000) (imul_py (-4958837247/5000000000) (-1239655279/1250000000) pt292.2 hd52.1 (by norm_num)) (imul_nx (-11955543/10000000000) (11955543/10000000000) pt292.1 hd52.2 (by norm_num)) (by norm_num))
  have hr52 : (-19041723/1000000000) ≤ rr 52 σ t ∧ rr 52 σ t ≤ (-32440919/2000000000) := imul_px (-19041723/1000000000) (-32440919/2000000000) hp52 hc52 (by norm_num)
  have hi52 : (-34424839/250000000) ≤ ii 52 σ t ∧ ii 52 σ t ≤ (-270515287/2000000000) := imul_px (-34424839/250000000) (-270515287/2000000000) hp52 hs52 (by norm_num)
  have hS52 : (-26583945193/5000000000) ≤ SR 52 σ t ∧ SR 52 σ t ≤ (-25683603959/5000000000) := SR_step 51 hS51 hr52 (by norm_num)
  have hI52 : (-2679431019/2500000000) ≤ SI 52 σ t ∧ SI 52 σ t ≤ (-2230469671/2500000000) := SI_step 51 hI51 hi52 (by norm_num)
  have e1 := imul_nx (25482950803/10000000000) (26583945193/10000000000) hM hS52 (by norm_num)
  have e2 := imul_px (-12459354239/10000000000) (-10329862663/10000000000) hT hI52 (by norm_num)
  have e3 := icmul (-247542399/250000000) (-421731947/500000000) (((52:ℕ)):ℝ) (by positivity) hr52 (by norm_num)
  have hPR : (780475151/2500000000) ≤ PRe 52 σ t ∧ PRe 52 σ t ≤ (781944359/1000000000) := iadd (780475151/2500000000) (781944359/1000000000) (iadd (3255899141/2500000000) (1625408253/1000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-30903836287/5000000000) (-59473595417/10000000000) hT hS52 (by norm_num)
  have f2 := imul_nx (4426088253/10000000000) (2679431019/5000000000) hM hI52 (by norm_num)
  have f3 := icmul (-447522907/62500000) (-3516698731/500000000) (((52:ℕ)):ℝ) (by positivity) hi52 (by norm_num)
  have hPI : (395930001/1250000000) ≤ PIm 52 σ t ∧ PIm 52 σ t ≤ (154079629/200000000) := isub (395930001/1250000000) (154079629/200000000) (isub (-16791633653/2500000000) (-6389968367/1000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (780475151/2500000000)^2 ≤ PRe 52 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (395930001/1250000000)^2 ≤ PIm 52 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 52 σ t (1/2) (129/256) (93/80) (290823/2097152) (780475151/2500000000) (395930001/1250000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp52.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx3 (σ t : ℝ) (h1 : (129/256) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (741/640) ≤ t) (h4 : t ≤ (93/80)) : ZC σ t := by
  refine ⟨44, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (741/640) ≤ t ∧ t ≤ (93/80) := ⟨h3, h4⟩
  have hM : (-127/256) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1478901/2097152) := rpow_mid 2 (by norm_num) rp156 rp157 h1 h2
  have hx2 : (420759/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (422505/524288) := imul_nn (420759/524288) (422505/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1647/2048) (873/524288) (by norm_num) hx2
  have hc2 : (692487937/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (347443791/500000000) := cos_encl2 _ (1647/2048) (isub (692487937/1000000000) (347443791/500000000) (imul_nn (3468436393/5000000000) (1734220601/2500000000) pt242.1 hd2.1 (by norm_num)) (imul_px (-1499177/1250000000) (1499177/1250000000) pt242.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3595596559/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (288572181/400000000) := sin_encl2 _ (1647/2048) (iadd (3595596559/5000000000) (288572181/400000000) (imul_nn (1800685957/2500000000) (1440550763/2000000000) pt242.2 hd2.1 (by norm_num)) (imul_px (-1155071/1000000000) (1155071/1000000000) pt242.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4870183453/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2450156069/5000000000) := imul_nn (4870183453/10000000000) (2450156069/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (2528739337/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (63593639/125000000) := imul_nn (2528739337/5000000000) (63593639/125000000) hp2 hs2 (by norm_num)
  have hS2 : (14870183453/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7450156069/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2528739337/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (63593639/125000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9644853/16777216) := rpow_mid 3 (by norm_num) rp158 rp159 h1 h2
  have hx3 : (1333465/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1339175/1048576) := imul_nn (1333465/1048576) (1339175/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1305/1024) (2855/1048576) (by norm_num) hx3
  have hc3 : (2894570157/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (736665381/2500000000) := cos_encl2 _ (1305/1024) (isub (2894570157/10000000000) (736665381/2500000000) (imul_nn (2920610427/10000000000) (1460310627/5000000000) pt243.1 hd3.1 (by norm_num)) (imul_px (-2604027/1000000000) (2604027/1000000000) pt243.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4778002973/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (598246599/625000000) := sin_encl2 _ (1305/1024) (iadd (4778002973/5000000000) (598246599/625000000) (imul_nn (9563958039/10000000000) (9563993491/10000000000) pt243.2 hd3.1 (by norm_num)) (imul_px (-7952093/10000000000) (7952093/10000000000) pt243.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (414224573/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1693970993/10000000000) := imul_nn (414224573/2500000000) (1693970993/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (5470010771/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (687837661/1250000000) := imul_nn (5470010771/10000000000) (687837661/1250000000) hp3 hs3 (by norm_num)
  have hS3 : (3305416349/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16594283131/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2105497889/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1323774051/1250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8343307/16777216) := rpow_mid 4 (by norm_num) rp160 rp161 h1 h2
  have hx4 : (420759/262144) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (422505/262144) := imul_nn (420759/262144) (422505/262144) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1647/1024) (873/262144) (by norm_num) hx4
  have hc4 : (-40921127/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-6853033/200000000) := cos_encl2 _ (1647/1024) (isub (-40921127/1000000000) (-6853033/200000000) (imul_py (-375932503/10000000000) (-375930417/10000000000) pt244.1 hd4.1 (by norm_num)) (imul_px (-33278767/10000000000) (33278767/10000000000) pt244.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (2497905971/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4997091591/5000000000) := sin_encl2 _ (1647/1024) (iadd (2497905971/2500000000) (4997091591/5000000000) (imul_nn (4996437913/5000000000) (249823281/250000000) pt244.2 hd4.1 (by norm_num)) (imul_nx (-625971/5000000000) (625971/5000000000) pt244.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-6359397/312500000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-21185033/1250000000) := imul_px (-6359397/312500000) (-21185033/1250000000) hp4 hc4 (by norm_num)
  have hi4 : (988399183/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2485052899/5000000000) := imul_nn (988399183/2000000000) (2485052899/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (16323581041/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (16424802867/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (193368567/125000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7780149103/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7455979/16777216) := rpow_mid 5 (by norm_num) rp162 rp163 h1 h2
  have hx5 : (15265/8192) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (15327/8192) := imul_nn (15265/8192) (15327/8192) hT hL5 (by norm_num)
  have hd5 := dtrig _ (239/128) (31/8192) (by norm_num) hx5
  have hc5 : (-2956898231/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2884493773/10000000000) := cos_encl2 _ (239/128) (isub (-2956898231/10000000000) (-2884493773/10000000000) (imul_py (-2920706459/10000000000) (-584137109/2000000000) pt245.1 hd5.1 (by norm_num)) (imul_px (-9047943/2500000000) (9047943/2500000000) pt245.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (597052907/625000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (191500399/200000000) := sin_encl2 _ (239/128) (iadd (597052907/625000000) (191500399/200000000) (imul_nn (9563898991/10000000000) (9563967471/10000000000) pt245.2 hd5.1 (by norm_num)) (imul_nx (-11052479/10000000000) (11052479/10000000000) pt245.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-32851951/250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1273866107/10000000000) := imul_px (-32851951/250000000) (-1273866107/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (1054695239/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2127621999/5000000000) := imul_nn (1054695239/2500000000) (2127621999/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (15009503001/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (378773419/250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (4922066579/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (4953885551/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6801501/16777216) := rpow_mid 6 (by norm_num) rp164 rp165 h1 h2
  have hx6 : (2175067/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2184101/1048576) := imul_nn (2175067/1048576) (2184101/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4257/2048) (4517/1048576) (by norm_num) hx6
  have hc6 : (-980069977/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-120625547/250000000) := cos_encl2 _ (4257/2048) (isub (-980069977/2000000000) (-120625547/250000000) (imul_py (-2431354221/5000000000) (-4862663323/10000000000) pt246.1 hd6.1 (by norm_num)) (imul_px (-37641443/10000000000) (37641443/10000000000) pt246.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (871705301/1000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4379514361/5000000000) := sin_encl2 _ (4257/2048) (iadd (871705301/1000000000) (4379514361/5000000000) (imul_nn (1092250041/1250000000) (2184520351/2500000000) pt246.2 hd6.1 (by norm_num)) (imul_nx (-10473659/5000000000) (10473659/5000000000) pt246.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-993303497/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-242803079/1250000000) := imul_px (-993303497/5000000000) (-242803079/1250000000) hp6 hc6 (by norm_num)
  have hi6 : (3509252167/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3550919451/10000000000) := imul_nn (3509252167/10000000000) (3550919451/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (13022896007/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (103191501/78125000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (23197518483/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (4673292331/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (786647/2097152) := rpow_mid 7 (by norm_num) rp166 rp167 h1 h2
  have hx7 : (1180973/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1186003/524288) := imul_nn (1180973/524288) (1186003/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4623/2048) (2515/524288) (by norm_num) hx7
  have hc7 : (-6375657341/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1260275951/2000000000) := cos_encl2 _ (4623/2048) (isub (-6375657341/10000000000) (-1260275951/2000000000) (imul_py (-6338555013/10000000000) (-6338482083/10000000000) pt247.1 hd7.1 (by norm_num)) (imul_px (-4637791/1250000000) (4637791/1250000000) pt247.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (7704019951/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (776492081/1000000000) := sin_encl2 _ (4623/2048) (iadd (7704019951/10000000000) (776492081/1000000000) (imul_nn (1546885177/2000000000) (1933628719/2500000000) pt247.2 hd7.1 (by norm_num)) (imul_nx (-15202967/5000000000) (15202967/5000000000) pt247.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-149470321/625000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-234576311/1000000000) := imul_px (-149470321/625000000) (-234576311/1000000000) hp7 hc7 (by norm_num)
  have hi7 : (573582501/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (728160341/2500000000) := imul_nn (573582501/2000000000) (728160341/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (10631370871/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (5431374509/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (6516357747/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (26279103019/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2941829/8388608) := rpow_mid 8 (by norm_num) rp168 rp169 h1 h2
  have hx8 : (2524555/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2535029/1048576) := imul_nn (2524555/1048576) (2535029/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4941/2048) (5237/1048576) (by norm_num) hx8
  have hc8 : (-936463873/1250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7425080627/10000000000) := cos_encl2 _ (4941/2048) (isub (-936463873/1250000000) (-7425080627/10000000000) (imul_py (-7458442317/10000000000) (-3729174647/5000000000) pt248.1 hd8.1 (by norm_num)) (imul_px (-33268667/10000000000) (33268667/10000000000) pt248.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (6623870493/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (6698454349/10000000000) := sin_encl2 _ (4941/2048) (iadd (6623870493/10000000000) (6698454349/10000000000) (imul_nn (6661120881/10000000000) (6661203961/10000000000) pt248.2 hd8.1 (by norm_num)) (imul_nx (-9312597/2500000000) (9312597/2500000000) pt248.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1313646593/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2582858293/10000000000) := imul_px (-1313646593/5000000000) (-2582858293/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (2304152601/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2349103363/10000000000) := imul_nn (2304152601/10000000000) (2349103363/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (1600815537/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (331195629/400000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (28369583589/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (14314103191/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2772307/8388608) := rpow_mid 9 (by norm_num) rp170 rp171 h1 h2
  have hx9 : (1333775/524288) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1339377/524288) := imul_nn (1333775/524288) (1339377/524288) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5221/2048) (2801/524288) (by norm_num) hx9
  have hc9 : (-1040818199/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8266778249/10000000000) := cos_encl2 _ (5221/2048) (isub (-1040818199/1250000000) (-8266778249/10000000000) (imul_py (-8296721123/10000000000) (-4148301359/5000000000) pt249.1 hd9.1 (by norm_num)) (imul_px (-29824469/10000000000) (29824469/10000000000) pt249.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (5538105299/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (5626835161/10000000000) := sin_encl2 _ (5221/2048) (iadd (5538105299/10000000000) (5626835161/10000000000) (imul_nn (1116486079/2000000000) (1116502013/2000000000) pt249.2 hd9.1 (by norm_num)) (imul_nx (-5540637/1250000000) (5540637/1250000000) pt249.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2751796321/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2708693253/10000000000) := imul_px (-2751796321/10000000000) (-2708693253/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (907308023/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (2324479/12500000) := imul_nn (907308023/5000000000) (2324479/12500000) hp9 hs9 (by norm_num)
  have hS9 : (1313070341/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (174099921/312500000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (6036839927/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (15243894791/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5257919/16777216) := rpow_mid 10 (by norm_num) rp172 rp173 h1 h2
  have hx10 : (2795463/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2806841/1048576) := imul_nn (2795463/1048576) (2806841/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5471/2048) (5689/1048576) (by norm_num) hx10
  have hc10 : (-4469665569/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8890037741/10000000000) := cos_encl2 _ (5471/2048) (isub (-4469665569/5000000000) (-8890037741/10000000000) (imul_py (-8914750043/10000000000) (-2228654709/2500000000) pt250.1 hd10.1 (by norm_num)) (imul_px (-4916219/2000000000) (4916219/2000000000) pt250.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (896453113/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (572383171/1250000000) := sin_encl2 _ (5471/2048) (iadd (896453113/2000000000) (572383171/1250000000) (imul_nn (36245057/80000000) (566337351/1250000000) pt250.2 hd10.1 (by norm_num)) (imul_nx (-302291/62500000) (302291/62500000) pt250.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-1400777073/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-86286109/312500000) := imul_px (-1400777073/5000000000) (-86286109/312500000) hp10 hc10 (by norm_num)
  have hi10 : (1392146189/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (89691411/625000000) := imul_nn (1392146189/10000000000) (89691411/625000000) hp10 hs10 (by norm_num)
  have hS10 : (1225363609/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (21953453/78125000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (986760807/312500000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (15961426079/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5011363/16777216) := rpow_mid 11 (by norm_num) rp174 rp175 h1 h2
  have hx11 : (1455383/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1461481/524288) := imul_nn (1455383/524288) (1461481/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5697/2048) (3049/524288) (by norm_num) hx11
  have hc11 : (-37519839/40000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-9338844273/10000000000) := cos_encl2 _ (5697/2048) (isub (-37519839/40000000) (-9338844273/10000000000) (imul_py (-9359481147/10000000000) (-2339830719/2500000000) pt251.1 hd11.1 (by norm_num)) (imul_px (-20478603/10000000000) (20478603/10000000000) pt251.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (433361213/1250000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (357580949/1000000000) := sin_encl2 _ (5697/2048) (iadd (433361213/1250000000) (357580949/1000000000) (imul_nn (3521319823/10000000000) (3521379371/10000000000) pt251.2 hd11.1 (by norm_num)) (imul_nx (-54430119/10000000000) (54430119/10000000000) pt251.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-112071951/400000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2763507513/10000000000) := imul_px (-112071951/400000000) (-2763507513/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (256476483/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (267024031/2500000000) := imul_nn (256476483/2500000000) (267024031/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (-351071557/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (46534471/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (8150562939/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (16495474141/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (149887/524288) := rpow_mid 12 (by norm_num) rp176 rp177 h1 h2
  have hx12 : (1508335/524288) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1514513/524288) := imul_nn (1508335/524288) (1514513/524288) hT hL12 (by norm_num)
  have hd12 := dtrig _ (369/128) (3089/524288) (by norm_num) hx12
  have hc12 : (-1936421157/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-301618237/312500000) := cos_encl2 _ (369/128) (isub (-1936421157/2000000000) (-301618237/312500000) (imul_py (-9667028579/10000000000) (-966686079/1000000000) pt252.1 hd12.1 (by norm_num)) (imul_px (-7538603/5000000000) (7538603/5000000000) pt252.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (62550363/250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (523194267/2000000000) := sin_encl2 _ (369/128) (iadd (62550363/250000000) (523194267/2000000000) (imul_nn (2558970719/10000000000) (79969223/312500000) pt252.2 hd12.1 (by norm_num)) (imul_nx (-56956199/10000000000) (56956199/10000000000) pt252.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2767985897/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-546531983/2000000000) := imul_px (-2767985897/10000000000) (-546531983/2000000000) hp12 hc12 (by norm_num)
  have hi12 : (17709563/250000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (373935791/5000000000) := imul_nn (17709563/250000000) (373935791/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-1559528727/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-671531361/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (8327658569/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (4217352483/1250000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (575847/2097152) := rpow_mid 13 (by norm_num) rp178 rp179 h1 h2
  have hx13 : (778415/262144) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (781649/262144) := imul_nn (778415/262144) (781649/262144) hT hL13 (by norm_num)
  have hd13 := dtrig _ (3047/1024) (1617/262144) (by norm_num) hx13
  have hc13 : (-1974543587/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9852144437/10000000000) := cos_encl2 _ (3047/1024) (isub (-1974543587/2000000000) (-9852144437/10000000000) (imul_py (-9862525001/10000000000) (-9862337371/10000000000) pt253.1 hd13.1 (by norm_num)) (imul_px (-5096467/5000000000) (5096467/5000000000) pt253.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (397896453/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (214161071/1250000000) := sin_encl2 _ (3047/1024) (iadd (397896453/2500000000) (214161071/1250000000) (imul_nn (1652421471/10000000000) (1652452909/10000000000) pt253.2 hd13.1 (by norm_num)) (imul_nx (-60835659/10000000000) (60835659/10000000000) pt253.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-1355451347/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2678281289/10000000000) := imul_px (-1355451347/5000000000) (-2678281289/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (432668697/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (94088753/2000000000) := imul_nn (432668697/10000000000) (94088753/2000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1457490037/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-5364406733/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (33743302973/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (34209263629/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1109479/4194304) := rpow_mid 14 (by norm_num) rp180 rp181 h1 h2
  have hx14 : (3203549/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3216931/1048576) := imul_nn (3203549/1048576) (3216931/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (3135/1024) (6691/1048576) (by norm_num) hx14
  have hc14 : (-4986532757/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9962655001/10000000000) := cos_encl2 _ (3135/1024) (isub (-4986532757/5000000000) (-9962655001/10000000000) (imul_py (-4983980863/5000000000) (-9967758789/10000000000) pt254.1 hd14.1 (by norm_num)) (imul_px (-1275947/2500000000) (1275947/2500000000) pt254.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (23006709/312500000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (863442797/10000000000) := sin_encl2 _ (3135/1024) (iadd (23006709/312500000) (863442797/10000000000) (imul_nn (3999103/50000000) (159967377/2000000000) pt254.2 hd14.1 (by norm_num)) (imul_nx (-7950739/1250000000) (7950739/1250000000) pt254.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-2638079347/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-2608294843/10000000000) := imul_px (-2638079347/10000000000) (-2608294843/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (48186577/2500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (1427489/62500000) := imul_nn (48186577/2500000000) (1427489/62500000) hp14 hs14 (by norm_num)
  have hS14 : (-1693607899/2000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-996587697/1250000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (33936049281/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (34437661869/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4241171/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4286279/16777216) := rpow_mid 15 (by norm_num) rp182 rp183 h1 h2
  have hx15 : (3287385/1048576) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (3301031/1048576) := imul_nn (3287385/1048576) (3301031/1048576) hT hL15 (by norm_num)
  have hd15 := dtrig _ (3217/1024) (6823/1048576) (by norm_num) hx15
  have hc15 : (-500000029/500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-4999893859/5000000000) := cos_encl2 _ (3217/1024) (isub (-500000029/500000000) (-4999893859/5000000000) (imul_py (-1) (-4999894149/5000000000) pt255.1 hd15.1 (by norm_num)) (imul_nx (-29/500000000) (29/500000000) pt255.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (-65158289/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (4061257/625000000) := sin_encl2 _ (3217/1024) (iadd (-65158289/10000000000) (4061257/625000000) (imul_py (-8909/1000000000) (-89087/10000000000) pt255.2 hd15.1 (by norm_num)) (imul_nx (-65069199/10000000000) (65069199/10000000000) pt255.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-2554821521/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-505576249/2000000000) := imul_px (-2554821521/10000000000) (-505576249/2000000000) hp15 hc15 (by norm_num)
  have hi15 : (-16646779/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (8300629/5000000000) := imul_px (-16646779/10000000000) (8300629/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (-1377857627/1250000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-10500582821/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (16959701251/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (34454263127/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (2052213/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2074563/8388608) := rpow_mid 16 (by norm_num) rp184 rp185 h1 h2
  have hx16 : (3366073/1048576) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3380039/1048576) := imul_nn (3366073/1048576) (3380039/1048576) hT hL16 (by norm_num)
  have hd16 := dtrig _ (1647/512) (6983/1048576) (by norm_num) hx16
  have hc16 : (-9976738463/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-9966510319/10000000000) := cos_encl2 _ (1647/512) (isub (-9976738463/10000000000) (-9966510319/10000000000) (imul_py (-9971734951/10000000000) (-9971513831/10000000000) pt256.1 hd16.1 (by norm_num)) (imul_nx (-625439/1250000000) (625439/1250000000) pt256.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-408870189/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-342455011/5000000000) := sin_encl2 _ (1647/512) (iadd (-408870189/5000000000) (-342455011/5000000000) (imul_py (-751333531/10000000000) (-751316869/10000000000) pt256.2 hd16.1 (by norm_num)) (imul_nx (-66406847/10000000000) (66406847/10000000000) pt256.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-2467319069/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-1219117763/5000000000) := imul_px (-2467319069/10000000000) (-1219117763/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (-50558267/2500000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-83779171/5000000000) := imul_px (-50558267/2500000000) (-83779171/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (-2698036017/2000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-12938818347/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (16858584717/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (6857340957/2000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3979993/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (2012145/8388608) := rpow_mid 17 (by norm_num) rp186 rp187 h1 h2
  have hx17 : (3439675/1048576) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (3453893/1048576) := imul_nn (3439675/1048576) (3453893/1048576) hT hL17 (by norm_num)
  have hd17 := dtrig _ (1683/512) (7109/1048576) (by norm_num) hx17
  have hc17 : (-990414189/1000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-2471063237/2500000000) := cos_encl2 _ (1683/512) (isub (-990414189/1000000000) (-2471063237/2500000000) (imul_py (-1978862223/2000000000) (-9894083723/10000000000) pt257.1 hd17.1 (by norm_num)) (imul_nx (-393231/400000000) (393231/400000000) pt257.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-303423453/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-276584719/2000000000) := sin_encl2 _ (1683/512) (iadd (-303423453/2000000000) (-276584719/2000000000) (imul_py (-1450037093/10000000000) (-1450003767/10000000000) pt257.2 hd17.1 (by norm_num)) (imul_nx (-16770043/2500000000) (16770043/2500000000) pt257.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-1187835311/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-2344802471/10000000000) := imul_px (-1187835311/5000000000) (-2344802471/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (-363905421/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-41008191/1250000000) := imul_px (-363905421/10000000000) (-41008191/1250000000) hp17 hs17 (by norm_num)
  have hS17 : (-15865850707/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-7641810409/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (33353264013/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (33958639257/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3866131/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1955017/8388608) := rpow_mid 18 (by norm_num) rp188 rp189 h1 h2
  have hx18 : (877267/262144) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (880941/262144) := imul_nn (877267/262144) (880941/262144) hT hL18 (by norm_num)
  have hd18 := dtrig _ (1717/512) (1837/262144) (by norm_num) hx18
  have hc18 : (-2447755561/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9761302601/10000000000) := cos_encl2 _ (1717/512) (isub (-2447755561/2500000000) (-9761302601/10000000000) (imul_py (-9776282443/10000000000) (-4888021201/5000000000) pt258.1 hd18.1 (by norm_num)) (imul_nx (-14739801/10000000000) (14739801/10000000000) pt258.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-1085955327/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-81393699/400000000) := sin_encl2 _ (1717/512) (iadd (-1085955327/5000000000) (-81393699/400000000) (imul_py (-525850597/2500000000) (-2103350741/10000000000) pt258.2 hd18.1 (by norm_num)) (imul_nx (-34254133/5000000000) (34254133/5000000000) pt258.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-1140929159/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-562347093/2500000000) := imul_px (-1140929159/5000000000) (-562347093/2500000000) hp18 hc18 (by norm_num)
  have hi18 : (-506177217/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-468907807/10000000000) := imul_px (-506177217/10000000000) (-468907807/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (-725908361/400000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-1753300919/1000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (8211771699/2500000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (669794629/200000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1880713/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (237809/1048576) := rpow_mid 19 (by norm_num) rp190 rp191 h1 h2
  have hx19 : (3574709/1048576) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (3589195/1048576) := imul_nn (3574709/1048576) (3589195/1048576) hT hL19 (by norm_num)
  have hd19 := dtrig _ (1749/512) (7243/1048576) (by norm_num) hx19
  have hc19 : (-9644535919/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9606868997/10000000000) := cos_encl2 _ (1749/512) (isub (-9644535919/10000000000) (-9606868997/10000000000) (imul_py (-4812908639/5000000000) (-4812793819/5000000000) pt259.1 hd19.1 (by norm_num)) (imul_nx (-18718641/10000000000) (18718641/10000000000) pt259.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-694101357/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2643360821/10000000000) := sin_encl2 _ (1749/512) (iadd (-694101357/2500000000) (-2643360821/10000000000) (imul_py (-54198309/200000000) (-2709850799/10000000000) pt259.2 hd19.1 (by norm_num)) (imul_nx (-33244989/5000000000) (33244989/5000000000) pt259.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-1093653413/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-53846131/250000000) := imul_px (-1093653413/5000000000) (-53846131/250000000) hp19 hc19 (by norm_num)
  have hi19 : (-39354217/625000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-296318713/5000000000) := imul_px (-39354217/625000000) (-296318713/5000000000) hp19 hs19 (by norm_num)
  have hS19 : (-20335015851/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-1968685443/1000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (8054354831/2500000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (4112136753/1250000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (916179/4194304) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1853929/8388608) := rpow_mid 20 (by norm_num) rp192 rp193 h1 h2
  have hx20 : (3636981/1048576) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (3651851/1048576) := imul_nn (3636981/1048576) (3651851/1048576) hT hL20 (by norm_num)
  have hd20 := dtrig _ (3559/1024) (7435/1048576) (by norm_num) hx20
  have hc20 : (-9470652261/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-4711963207/5000000000) := cos_encl2 _ (3559/1024) (isub (-9470652261/10000000000) (-4711963207/5000000000) (imul_py (-9447408083/10000000000) (-295224081/312500000) pt260.1 hd20.1 (by norm_num)) (imul_nx (-11622089/5000000000) (11622089/5000000000) pt260.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-3345169999/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-16055563/50000000) := sin_encl2 _ (3559/1024) (iadd (-3345169999/10000000000) (-16055563/50000000) (imul_py (-409772813/1250000000) (-655620019/2000000000) pt260.2 hd20.1 (by norm_num)) (imul_nx (-13397499/2000000000) (13397499/2000000000) pt260.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-2093066797/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-2058506841/10000000000) := imul_px (-2093066797/10000000000) (-2058506841/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-369650583/5000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-28056659/400000000) := imul_px (-369650583/5000000000) (-28056659/400000000) hp20 hs20 (by norm_num)
  have hS20 : (-2803510331/1250000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-21745361271/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (15739059079/5000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (32195677549/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3575033/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3617809/16777216) := rpow_mid 21 (by norm_num) rp194 rp195 h1 h2
  have hx21 : (3696215/1048576) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (3711401/1048576) := imul_nn (3696215/1048576) (3711401/1048576) hT hL21 (by norm_num)
  have hd21 := dtrig _ (3617/1024) (7593/1048576) (by norm_num) hx21
  have hc21 : (-4637125767/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9218863423/10000000000) := cos_encl2 _ (3617/1024) (isub (-4637125767/5000000000) (-9218863423/10000000000) (imul_py (-9246678693/10000000000) (-1155804533/1250000000) pt261.1 hd21.1 (by norm_num)) (imul_nx (-27572841/10000000000) (27572841/10000000000) pt261.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-968675993/2500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-935172283/2500000000) := sin_encl2 _ (3617/1024) (iadd (-968675993/2500000000) (-935172283/2500000000) (imul_py (-951936617/2500000000) (-951911659/2500000000) pt261.2 hd21.1 (by norm_num)) (imul_nx (-1046211/156250000) (1046211/156250000) pt261.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-249985387/1250000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-982217221/5000000000) := imul_px (-249985387/1250000000) (-982217221/5000000000) hp21 hc21 (by norm_num)
  have hi21 : (-835534269/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-159419621/2000000000) := imul_px (-835534269/10000000000) (-159419621/2000000000) hp21 hs21 (by norm_num)
  have hS21 : (-1526747859/625000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-23709795713/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (30642583889/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (7849644861/2500000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3491569/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (883497/4194304) := rpow_mid 22 (by norm_num) rp196 rp197 h1 h2
  have hx22 : (3752369/1048576) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (3767887/1048576) := imul_nn (3752369/1048576) (3767887/1048576) hT hL22 (by norm_num)
  have hd22 := dtrig _ (459/128) (7759/1048576) (by norm_num) hx22
  have hc22 : (-4530366549/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-281152171/312500000) := cos_encl2 _ (459/128) (isub (-4530366549/5000000000) (-281152171/312500000) (imul_py (-9028924877/10000000000) (-9028677693/10000000000) pt262.1 hd22.1 (by norm_num)) (imul_nx (-31808221/10000000000) (31808221/10000000000) pt262.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-4365474457/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-2115868323/5000000000) := sin_encl2 _ (459/128) (iadd (-4365474457/10000000000) (-2115868323/5000000000) (imul_py (-2149332197/5000000000) (-4298546709/10000000000) pt262.2 hd22.1 (by norm_num)) (imul_nx (-66810063/10000000000) (66810063/10000000000) pt262.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-954285921/5000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-1872372063/10000000000) := imul_px (-954285921/5000000000) (-1872372063/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-183910541/2000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-880682497/10000000000) := imul_px (-183910541/2000000000) (-880682497/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-13168268793/5000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-799442743/312500000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (1857689449/625000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (30517896947/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (853409/4194304) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (863927/4194304) := rpow_mid 23 (by norm_num) rp198 rp199 h1 h2
  have hx23 : (951665/262144) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (955535/262144) := imul_nn (951665/262144) (955535/262144) hT hL23 (by norm_num)
  have hd23 := dtrig _ (3725/1024) (1935/262144) (by norm_num) hx23
  have hc23 : (-4414789773/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-8759068411/10000000000) := cos_encl2 _ (3725/1024) (isub (-4414789773/5000000000) (-8759068411/10000000000) (imul_py (-2198610943/2500000000) (-1758840837/2000000000) pt263.1 hd23.1 (by norm_num)) (imul_nx (-17567887/5000000000) (17567887/5000000000) pt263.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-482493233/1000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-2347485673/5000000000) := sin_encl2 _ (3725/1024) (iadd (-482493233/1000000000) (-2347485673/5000000000) (imul_py (-4760016677/10000000000) (-4759886999/10000000000) pt263.2 hd23.1 (by norm_num)) (imul_nx (-64915653/10000000000) (64915653/10000000000) pt263.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-363736733/2000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-891097523/5000000000) := imul_px (-363736733/2000000000) (-891097523/5000000000) hp23 hc23 (by norm_num)
  have hi23 : (-496910729/5000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-119409883/1250000000) := imul_px (-496910729/5000000000) (-119409883/1250000000) hp23 hs23 (by norm_num)
  have hS23 : (-28155221251/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-13682181411/5000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (14364604863/5000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (29562617883/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3340651/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (1691193/8388608) := rpow_mid 24 (by norm_num) rp200 rp201 h1 h2
  have hx24 : (120571/32768) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (121061/32768) := imul_nn (120571/32768) (121061/32768) hT hL24 (by norm_num)
  have hd24 := dtrig _ (7551/2048) (245/32768) (by norm_num) hx24
  have hc24 : (-8587887557/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (-8510072779/10000000000) := cos_encl2 _ (7551/2048) (isub (-8587887557/10000000000) (-8510072779/10000000000) (imul_py (-66789841/78125000) (-534303793/625000000) pt264.1 hd24.1 (by norm_num)) (imul_nx (-38787909/10000000000) (38787909/10000000000) pt264.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24 : (-5251683957/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (-5123699019/10000000000) := sin_encl2 _ (7551/2048) (iadd (-5251683957/10000000000) (-5123699019/10000000000) (imul_py (-5187763991/10000000000) (-1037523797/2000000000) pt264.2 hd24.1 (by norm_num)) (imul_nx (-31959983/5000000000) (31959983/5000000000) pt264.1 hd24.2 (by norm_num)) (by norm_num))
  have hr24 : (-865684469/5000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (-847255681/5000000000) := imul_px (-865684469/5000000000) (-847255681/5000000000) hp24 hc24 (by norm_num)
  have hi24 : (-211754111/2000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (-1020222321/10000000000) := imul_px (-211754111/2000000000) (-1020222321/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (-29886590189/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (-3632359273/1250000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (27670439171/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (14271197781/5000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (204507/1048576) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (3313519/16777216) := rpow_mid 25 (by norm_num) rp202 rp203 h1 h2
  have hx25 : (15265/4096) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (15327/4096) := imul_nn (15265/4096) (15327/4096) hT hL25 (by norm_num)
  have hd25 := dtrig _ (239/64) (31/4096) (by norm_num) hx25
  have hc25 : (-4168088487/5000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (-8251375001/10000000000) := cos_encl2 _ (239/64) (isub (-4168088487/5000000000) (-8251375001/10000000000) (imul_py (-8293894757/10000000000) (-4146828609/5000000000) pt265.1 hd25.1 (by norm_num)) (imul_nx (-42282217/10000000000) (42282217/10000000000) pt265.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25 : (-564947949/1000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (-5523777131/10000000000) := sin_encl2 _ (239/64) (iadd (-564947949/1000000000) (-5523777131/10000000000) (imul_py (-5586708313/10000000000) (-1396637077/2500000000) pt265.2 hd25.1 (by norm_num)) (imul_nx (-62771177/10000000000) (62771177/10000000000) pt265.1 hd25.2 (by norm_num)) (by norm_num))
  have hr25 : (-823202157/5000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (-804645513/5000000000) := imul_px (-823202157/5000000000) (-804645513/5000000000) hp25 hc25 (by norm_num)
  have hi25 : (-69736159/625000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (-107731923/1000000000) := imul_px (-69736159/625000000) (-107731923/1000000000) hp25 hs25 (by norm_num)
  have hS25 : (-31532994503/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (-3066816521/1000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (26554660627/10000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (6866269083/2500000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (3207587/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (3248675/16777216) := rpow_mid 26 (by norm_num) rp204 rp205 h1 h2
  have hx26 : (3955263/1048576) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (3971521/1048576) := imul_nn (3955263/1048576) (3971521/1048576) hT hL26 (by norm_num)
  have hd26 := dtrig _ (7741/2048) (8129/1048576) (by norm_num) hx26
  have hc26 : (-1009740423/1250000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-7985312787/10000000000) := cos_encl2 _ (7741/2048) (isub (-1009740423/1250000000) (-7985312787/10000000000) (imul_py (-8031738763/10000000000) (-125492147/156250000) pt266.1 hd26.1 (by norm_num)) (imul_nx (-46184621/10000000000) (46184621/10000000000) pt266.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26 : (-376232013/625000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (-5895002383/10000000000) := sin_encl2 _ (7741/2048) (iadd (-376232013/625000000) (-5895002383/10000000000) (imul_py (-5957446807/10000000000) (-744658473/1250000000) pt266.2 hd26.1 (by norm_num)) (imul_nx (-62265401/10000000000) (62265401/10000000000) pt266.1 hd26.2 (by norm_num)) (by norm_num))
  have hr26 : (-1564177737/10000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-190836083/1250000000) := imul_px (-1564177737/10000000000) (-190836083/1250000000) hp26 hc26 (by norm_num)
  have hi26 : (-72852107/625000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (-563524157/5000000000) := imul_px (-72852107/625000000) (-563524157/5000000000) hp26 hs26 (by norm_num)
  have hS26 : (-413714653/125000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (-16097426937/5000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (5077805383/2000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (13169014009/5000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (3146699/16777216) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (3187477/16777216) := rpow_mid 27 (by norm_num) rp206 rp207 h1 h2
  have hx27 : (4001325/1048576) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (4017619/1048576) := imul_nn (4001325/1048576) (4017619/1048576) hT hL27 (by norm_num)
  have hd27 := dtrig _ (7831/2048) (8147/1048576) (by norm_num) hx27
  have hc27 : (-3905625323/5000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-241032783/312500000) := cos_encl2 _ (7831/2048) (isub (-3905625323/5000000000) (-241032783/312500000) (imul_py (-7762266997/10000000000) (-1552406541/2000000000) pt267.1 hd27.1 (by norm_num)) (imul_nx (-48983649/10000000000) (48983649/10000000000) pt267.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27 : (-3182424259/5000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (-6244039043/10000000000) := sin_encl2 _ (7831/2048) (iadd (-3182424259/5000000000) (-6244039043/10000000000) (imul_py (-6304538927/10000000000) (-3152174317/5000000000) pt267.2 hd27.1 (by norm_num)) (imul_nx (-60309591/10000000000) (60309591/10000000000) pt267.1 hd27.2 (by norm_num)) (by norm_num))
  have hr27 : (-1484047281/10000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-1446643099/10000000000) := imul_px (-1484047281/10000000000) (-1446643099/10000000000) hp27 hc27 (by norm_num)
  have hi27 : (-241849521/2000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (-1171118701/10000000000) := imul_px (-241849521/2000000000) (-1171118701/10000000000) hp27 hs27 (by norm_num)
  have hS27 : (-34581219521/10000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (-33641496973/10000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (2417977931/1000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (25166909317/10000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (3089119/16777216) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (782399/4194304) := rpow_mid 28 (by norm_num) rp208 rp209 h1 h2
  have hx28 : (126411/32768) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (126933/32768) := imul_nn (126411/32768) (126933/32768) hT hL28 (by norm_num)
  have hd28 := dtrig _ (7917/2048) (261/32768) (by norm_num) hx28
  have hc28 : (-94294101/125000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-1859438899/2500000000) := cos_encl2 _ (7917/2048) (isub (-94294101/125000000) (-1859438899/2500000000) (imul_py (-7490760647/10000000000) (-7490523029/10000000000) pt268.1 hd28.1 (by norm_num)) (imul_nx (-52767433/10000000000) (52767433/10000000000) pt268.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28 : (-83556307/125000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (-1641241319/2500000000) := sin_encl2 _ (7917/2048) (iadd (-83556307/125000000) (-1641241319/2500000000) (imul_py (-6624839993/10000000000) (-6624629843/10000000000) pt268.2 hd28.1 (by norm_num)) (imul_nx (-59664567/10000000000) (59664567/10000000000) pt268.1 hd28.2 (by norm_num)) (by norm_num))
  have hr28 : (-281431619/2000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-1369483001/10000000000) := imul_px (-281431619/2000000000) (-1369483001/10000000000) hp28 hc28 (by norm_num)
  have hi28 : (-1246917173/10000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (-4835119/40000000) := imul_px (-1246917173/10000000000) (-4835119/40000000) hp28 hs28 (by norm_num)
  have hS28 : (-2249273601/625000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (-17505489987/5000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (22932862137/10000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (23958129567/10000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (3034559/16777216) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (3074743/16777216) := rpow_mid 29 (by norm_num) rp210 rp211 h1 h2
  have hx29 : (255505/65536) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (256559/65536) := imul_nn (255505/65536) (256559/65536) hT hL29 (by norm_num)
  have hd29 := dtrig _ (8001/2048) (527/65536) (by norm_num) hx29
  have hc29 : (-1453702593/2000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-286275351/400000000) := cos_encl2 _ (8001/2048) (isub (-1453702593/2000000000) (-286275351/400000000) (imul_py (-7212814973/10000000000) (-7212581767/10000000000) pt269.1 hd29.1 (by norm_num)) (imul_nx (-6962249/1250000000) (6962249/1250000000) pt269.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29 : (-1396884289/2000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (-6868195499/10000000000) := sin_encl2 _ (8001/2048) (iadd (-1396884289/2000000000) (-6868195499/10000000000) (imul_py (-1385284089/2000000000) (-6926196499/10000000000) pt269.2 hd29.1 (by norm_num)) (imul_nx (-58001/10000000) (58001/10000000) pt269.1 hd29.2 (by norm_num)) (by norm_num))
  have hr29 : (-333023211/2500000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-258898569/2000000000) := imul_px (-333023211/2500000000) (-258898569/2000000000) hp29 hc29 (by norm_num)
  have hi29 : (-256005537/2000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (-155284587/1250000000) := imul_px (-256005537/2000000000) (-155284587/1250000000) hp29 hs29 (by norm_num)
  have hS29 : (-1866023523/500000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (-36305472819/10000000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (5413208613/2500000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (22715852871/10000000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (745691/4194304) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (1511331/8388608) := rpow_mid 30 (by norm_num) rp212 rp213 h1 h2
  have hx30 : (4128987/1048576) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (4145957/1048576) := imul_nn (4128987/1048576) (4145957/1048576) hT hL30 (by norm_num)
  have hd30 := dtrig _ (8081/2048) (8485/1048576) (by norm_num) hx30
  have hc30 : (-6995102891/10000000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-6878306469/10000000000) := cos_encl2 _ (8081/2048) (isub (-6995102891/10000000000) (-6878306469/10000000000) (imul_py (-1387363647/2000000000) (-55492729/80000000) pt270.1 hd30.1 (by norm_num)) (imul_nx (-3642791/625000000) (3642791/625000000) pt270.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30 : (-7258947839/10000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-1786611893/2500000000) := sin_encl2 _ (8081/2048) (iadd (-7258947839/10000000000) (-1786611893/2500000000) (imul_py (-1440563123/2000000000) (-1800644949/2500000000) pt270.2 hd30.1 (by norm_num)) (imul_nx (-438533/78125000) (438533/78125000) pt270.1 hd30.2 (by norm_num)) (by norm_num))
  have hr30 : (-630135289/5000000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-611435321/5000000000) := imul_px (-630135289/5000000000) (-611435321/5000000000) hp30 hc30 (by norm_num)
  have hi30 : (-653903061/5000000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-635271267/5000000000) := imul_px (-653903061/5000000000) (-635271267/5000000000) hp30 hs30 (by norm_num)
  have hS30 : (-19290370519/5000000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-37528343461/10000000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (2034502833/1000000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (21445310337/10000000000) := SI_step 29 hI29 hi30 (by norm_num)
  have hL31 := logb31
  have hp31 : (2933509/16777216) ≤ (((31:ℕ)):ℝ)^(-σ) ∧ (((31:ℕ)):ℝ)^(-σ) ≤ (2973129/16777216) := rpow_mid 31 (by norm_num) rp214 rp215 h1 h2
  have hx31 : (4168889/1048576) ≤ t * Real.log (((31:ℕ)):ℝ) ∧ t * Real.log (((31:ℕ)):ℝ) ≤ (4185927/1048576) := imul_nn (4168889/1048576) (4185927/1048576) hT hL31 (by norm_num)
  have hd31 := dtrig _ (8159/2048) (8519/1048576) (by norm_num) hx31
  have hc31 : (-3359074889/5000000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ≤ (-6596686729/10000000000) := cos_encl2 _ (8159/2048) (isub (-3359074889/5000000000) (-6596686729/10000000000) (imul_py (-416095507/625000000) (-1331461679/2000000000) pt271.1 hd31.1 (by norm_num)) (imul_nx (-30310833/5000000000) (30310833/5000000000) pt271.2 hd31.2 (by norm_num)) (by norm_num))
  have hs31 : (-1878952931/2500000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ≤ (-7407389269/10000000000) := sin_encl2 _ (8159/2048) (iadd (-1878952931/2500000000) (-7407389269/10000000000) (imul_py (-59693789/80000000) (-932684671/1250000000) pt271.2 hd31.1 (by norm_num)) (imul_nx (-54088099/10000000000) (54088099/10000000000) pt271.1 hd31.2 (by norm_num)) (by norm_num))
  have hr31 : (-29763469/250000000) ≤ rr 31 σ t ∧ rr 31 σ t ≤ (-11534357/100000000) := imul_px (-29763469/250000000) (-11534357/100000000) hp31 hc31 (by norm_num)
  have hi31 : (-1331894267/10000000000) ≤ ii 31 σ t ∧ ii 31 σ t ≤ (-1295187657/10000000000) := imul_px (-1331894267/10000000000) (-1295187657/10000000000) hp31 hs31 (by norm_num)
  have hS31 : (-19885639899/5000000000) ≤ SR 31 σ t ∧ SR 31 σ t ≤ (-38681779161/10000000000) := SR_step 30 hS30 hr31 (by norm_num)
  have hI31 : (19013134063/10000000000) ≤ SI 31 σ t ∧ SI 31 σ t ≤ (503753067/250000000) := SI_step 30 hI30 hi31 (by norm_num)
  have hL32 := logb32
  have hp32 : (2886593/16777216) ≤ (((32:ℕ)):ℝ)^(-σ) ∧ (((32:ℕ)):ℝ)^(-σ) ≤ (1462971/8388608) := rpow_mid 32 (by norm_num) rp216 rp217 h1 h2
  have hx32 : (4207591/1048576) ≤ t * Real.log (((32:ℕ)):ℝ) ∧ t * Real.log (((32:ℕ)):ℝ) ≤ (4225049/1048576) := imul_nn (4207591/1048576) (4225049/1048576) hT hL32 (by norm_num)
  have hd32 := dtrig _ (8235/2048) (8729/1048576) (by norm_num) hx32
  have hc32 : (-6440237681/10000000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ≤ (-6311757841/10000000000) := cos_encl2 _ (8235/2048) (isub (-6440237681/10000000000) (-6311757841/10000000000) (imul_py (-6376108227/10000000000) (-1275177459/2000000000) pt272.1 hd32.1 (by norm_num)) (imul_nx (-32064727/5000000000) (32064727/5000000000) pt272.2 hd32.2 (by norm_num)) (by norm_num))
  have hs32 : (-969583141/1250000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ≤ (-1912560201/2500000000) := sin_encl2 _ (8235/2048) (iadd (-969583141/1250000000) (-1912560201/2500000000) (imul_py (-770358643/1000000000) (-3851659751/5000000000) pt272.2 hd32.1 (by norm_num)) (imul_nx (-26539349/5000000000) (26539349/5000000000) pt272.1 hd32.2 (by norm_num)) (by norm_num))
  have hr32 : (-140396967/1250000000) ≤ rr 32 σ t ∧ rr 32 σ t ≤ (-217193079/2000000000) := imul_px (-140396967/1250000000) (-217193079/2000000000) hp32 hc32 (by norm_num)
  have hi32 : (-338190083/2500000000) ≤ ii 32 σ t ∧ ii 32 σ t ≤ (-1316257211/10000000000) := imul_px (-338190083/2500000000) (-1316257211/10000000000) hp32 hs32 (by norm_num)
  have hS32 : (-20447227767/5000000000) ≤ SR 32 σ t ∧ SR 32 σ t ≤ (-9941936139/2500000000) := SR_step 31 hS31 hr32 (by norm_num)
  have hI32 : (17660373731/10000000000) ≤ SI 32 σ t ∧ SI 32 σ t ≤ (18833865469/10000000000) := SI_step 31 hI31 hi32 (by norm_num)
  have hL33 := logb33
  have hp33 : (2841837/16777216) ≤ (((33:ℕ)):ℝ)^(-σ) ∧ (((33:ℕ)):ℝ)^(-σ) ≤ (2880923/16777216) := rpow_mid 33 (by norm_num) rp218 rp219 h1 h2
  have hx33 : (2122475/524288) ≤ t * Real.log (((33:ℕ)):ℝ) ∧ t * Real.log (((33:ℕ)):ℝ) ≤ (2131221/524288) := imul_nn (2122475/524288) (2131221/524288) hT hL33 (by norm_num)
  have hd33 := dtrig _ (2077/512) (4373/524288) (by norm_num) hx33
  have hc33 : (-6163634327/10000000000) ≤ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ≤ (-3015602329/5000000000) := cos_encl2 _ (2077/512) (isub (-6163634327/10000000000) (-3015602329/5000000000) (imul_py (-762190693/1250000000) (-6097313441/10000000000) pt273.1 hd33.1 (by norm_num)) (imul_nx (-66108783/10000000000) (66108783/10000000000) pt273.2 hd33.2 (by norm_num)) (by norm_num))
  have hs33 : (-7976776843/10000000000) ≤ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ≤ (-246087007/312500000) := sin_encl2 _ (2077/512) (iadd (-7976776843/10000000000) (-246087007/312500000) (imul_py (-1585183677/2000000000) (-3962821341/5000000000) pt273.2 hd33.1 (by norm_num)) (imul_nx (-25429229/5000000000) (25429229/5000000000) pt273.1 hd33.2 (by norm_num)) (by norm_num))
  have hr33 : (-1058397049/10000000000) ≤ rr 33 σ t ∧ rr 33 σ t ≤ (-510802881/5000000000) := imul_px (-1058397049/10000000000) (-510802881/5000000000) hp33 hc33 (by norm_num)
  have hi33 : (-68487167/500000000) ≤ ii 33 σ t ∧ ii 33 σ t ≤ (-1333883593/10000000000) := imul_px (-68487167/500000000) (-1333883593/10000000000) hp33 hs33 (by norm_num)
  have hS33 : (-41952852583/10000000000) ≤ SR 33 σ t ∧ SR 33 σ t ≤ (-20394675159/5000000000) := SR_step 32 hS32 hr33 (by norm_num)
  have hI33 : (16290630391/10000000000) ≤ SI 33 σ t ∧ SI 33 σ t ≤ (4374995469/2500000000) := SI_step 32 hI32 hi33 (by norm_num)
  have hL34 := logb34
  have hp34 : (349885/2097152) ≤ (((34:ℕ)):ℝ)^(-σ) ∧ (((34:ℕ)):ℝ)^(-σ) ≤ (2837909/16777216) := rpow_mid 34 (by norm_num) rp220 rp221 h1 h2
  have hx34 : (4281193/1048576) ≤ t * Real.log (((34:ℕ)):ℝ) ∧ t * Real.log (((34:ℕ)):ℝ) ≤ (4298903/1048576) := imul_nn (4281193/1048576) (4298903/1048576) hT hL34 (by norm_num)
  have hd34 := dtrig _ (8379/2048) (8855/1048576) (by norm_num) hx34
  have hc34 : (-588781849/1000000000) ≤ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ≤ (-1437564127/2500000000) := cos_encl2 _ (8379/2048) (isub (-588781849/1000000000) (-1437564127/2500000000) (imul_py (-5819141247/10000000000) (-5818933751/10000000000) pt274.1 hd34.1 (by norm_num)) (imul_nx (-68677243/10000000000) (68677243/10000000000) pt274.2 hd34.2 (by norm_num)) (by norm_num))
  have hs34 : (-1636328759/2000000000) ≤ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ≤ (-1616614201/2000000000) := sin_encl2 _ (8379/2048) (iadd (-1636328759/2000000000) (-1616614201/2000000000) (imul_py (-1016562799/1250000000) (-1016526551/1250000000) pt274.2 hd34.1 (by norm_num)) (imul_nx (-49141403/10000000000) (49141403/10000000000) pt274.1 hd34.2 (by norm_num)) (by norm_num))
  have hr34 : (-497969779/5000000000) ≤ rr 34 σ t ∧ rr 34 σ t ≤ (-959362267/10000000000) := imul_px (-497969779/5000000000) (-959362267/10000000000) hp34 hc34 (by norm_num)
  have hi34 : (-172993247/1250000000) ≤ ii 34 σ t ∧ ii 34 σ t ≤ (-1348564767/10000000000) := imul_px (-172993247/1250000000) (-1348564767/10000000000) hp34 hs34 (by norm_num)
  have hS34 : (-42948792141/10000000000) ≤ SR 34 σ t ∧ SR 34 σ t ≤ (-8349742517/2000000000) := SR_step 33 hS33 hr34 (by norm_num)
  have hI34 : (2981336883/2000000000) ≤ SI 34 σ t ∧ SI 34 σ t ≤ (16151417109/10000000000) := SI_step 33 hI33 hi34 (by norm_num)
  have hL35 := logb35
  have hp35 : (2758179/16777216) ≤ (((35:ℕ)):ℝ)^(-σ) ∧ (((35:ℕ)):ℝ)^(-σ) ≤ (2796757/16777216) := rpow_mid 35 (by norm_num) rp222 rp223 h1 h2
  have hx35 : (4316385/1048576) ≤ t * Real.log (((35:ℕ)):ℝ) ∧ t * Real.log (((35:ℕ)):ℝ) ≤ (4334367/1048576) := imul_nn (4316385/1048576) (4334367/1048576) hT hL35 (by norm_num)
  have hd35 := dtrig _ (33/8) (8991/1048576) (by norm_num) hx35
  have hc35 : (-701658559/1250000000) ≤ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ≤ (-5470318331/10000000000) := cos_encl2 _ (33/8) (isub (-701658559/1250000000) (-5470318331/10000000000) (imul_py (-1108379053/2000000000) (-2770845769/5000000000) pt275.1 hd35.1 (by norm_num)) (imul_nx (-71373207/10000000000) (71373207/10000000000) pt275.2 hd35.2 (by norm_num)) (by norm_num))
  have hs35 : (-8371424049/10000000000) ≤ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ≤ (-8276080247/10000000000) := sin_encl2 _ (33/8) (iadd (-8371424049/10000000000) (-8276080247/10000000000) (imul_py (-4161952573/5000000000) (-166471983/200000000) pt275.2 hd35.1 (by norm_num)) (imul_nx (-47518903/10000000000) (47518903/10000000000) pt275.1 hd35.2 (by norm_num)) (by norm_num))
  have hr35 : (-935730213/10000000000) ≤ rr 35 σ t ∧ rr 35 σ t ≤ (-449660931/5000000000) := imul_px (-935730213/10000000000) (-449660931/5000000000) hp35 hc35 (by norm_num)
  have hi35 : (-1395513941/10000000000) ≤ ii 35 σ t ∧ ii 35 σ t ≤ (-272117981/2000000000) := imul_px (-1395513941/10000000000) (-272117981/2000000000) hp35 hs35 (by norm_num)
  have hS35 : (-21942261177/5000000000) ≤ SR 35 σ t ∧ SR 35 σ t ≤ (-42648034447/10000000000) := SR_step 34 hS34 hr35 (by norm_num)
  have hI35 : (6755585237/5000000000) ≤ SI 35 σ t ∧ SI 35 σ t ≤ (3697706801/2500000000) := SI_step 34 hI34 hi35 (by norm_num)
  have hL36 := logb36
  have hp36 : (2719003/16777216) ≤ (((36:ℕ)):ℝ)^(-σ) ∧ (((36:ℕ)):ℝ)^(-σ) ≤ (344667/2097152) := rpow_mid 36 (by norm_num) rp224 rp225 h1 h2
  have hx36 : (4350135/1048576) ≤ t * Real.log (((36:ℕ)):ℝ) ∧ t * Real.log (((36:ℕ)):ℝ) ≤ (4368201/1048576) := imul_nn (4350135/1048576) (4368201/1048576) hT hL36 (by norm_num)
  have hd36 := dtrig _ (4257/1024) (9033/1048576) (by norm_num) hx36
  have hc36 : (-1336005241/2500000000) ≤ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ≤ (-2598705053/5000000000) := cos_encl2 _ (4257/1024) (isub (-1336005241/2500000000) (-2598705053/5000000000) (imul_py (-5270813323/10000000000) (-5270617747/10000000000) pt276.1 hd36.1 (by norm_num)) (imul_nx (-73207641/10000000000) (73207641/10000000000) pt276.2 hd36.2 (by norm_num)) (by norm_num))
  have hs36 : (-4271777037/5000000000) ≤ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ≤ (-8452427481/10000000000) := sin_encl2 _ (4257/1024) (iadd (-4271777037/5000000000) (-8452427481/10000000000) (imul_py (-8498148441/10000000000) (-4248916557/5000000000) pt276.2 hd36.1 (by norm_num)) (imul_nx (-45405633/10000000000) (45405633/10000000000) pt276.1 hd36.2 (by norm_num)) (by norm_num))
  have hr36 : (-878290021/10000000000) ≤ rr 36 σ t ∧ rr 36 σ t ≤ (-842319349/10000000000) := imul_px (-878290021/10000000000) (-842319349/10000000000) hp36 hc36 (by norm_num)
  have hi36 : (-1404133393/10000000000) ≤ ii 36 σ t ∧ ii 36 σ t ≤ (-1369844417/10000000000) := imul_px (-1404133393/10000000000) (-1369844417/10000000000) hp36 hs36 (by norm_num)
  have hS36 : (-358102499/80000000) ≤ SR 36 σ t ∧ SR 36 σ t ≤ (-10872588449/2500000000) := SR_step 35 hS35 hr36 (by norm_num)
  have hI36 : (12107037081/10000000000) ≤ SI 36 σ t ∧ SI 36 σ t ≤ (13420982787/10000000000) := SI_step 35 hI35 hi36 (by norm_num)
  have hL37 := logb37
  have hp37 : (1340717/8388608) ≤ (((37:ℕ)):ℝ)^(-σ) ∧ (((37:ℕ)):ℝ)^(-σ) ≤ (2719529/16777216) := rpow_mid 37 (by norm_num) rp226 rp227 h1 h2
  have hx37 : (2191925/524288) ≤ t * Real.log (((37:ℕ)):ℝ) ∧ t * Real.log (((37:ℕ)):ℝ) ≤ (2201035/524288) := imul_nn (2191925/524288) (2201035/524288) hT hL37 (by norm_num)
  have hd37 := dtrig _ (2145/512) (4555/524288) (by norm_num) hx37
  have hc37 : (-126738167/250000000) ≤ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ≤ (-4918800523/10000000000) := cos_encl2 _ (2145/512) (isub (-126738167/250000000) (-4918800523/10000000000) (imul_py (-998851569/2000000000) (-2497034679/5000000000) pt277.1 hd37.1 (by norm_num)) (imul_nx (-15053767/2000000000) (15053767/2000000000) pt277.2 hd37.2 (by norm_num)) (by norm_num))
  have hs37 : (-4353478357/5000000000) ≤ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ≤ (-861984979/1000000000) := sin_encl2 _ (2145/512) (iadd (-4353478357/5000000000) (-861984979/1000000000) (imul_py (-541472921/625000000) (-1082904971/1250000000) pt277.2 hd37.1 (by norm_num)) (imul_nx (-21694989/5000000000) (21694989/5000000000) pt277.1 hd37.2 (by norm_num)) (by norm_num))
  have hr37 : (-205438209/2500000000) ≤ rr 37 σ t ∧ rr 37 σ t ≤ (-49134489/625000000) := imul_px (-205438209/2500000000) (-49134489/625000000) hp37 hc37 (by norm_num)
  have hi37 : (-352841933/2500000000) ≤ ii 37 σ t ∧ ii 37 σ t ≤ (-172209429/1250000000) := imul_px (-352841933/2500000000) (-172209429/1250000000) hp37 hs37 (by norm_num)
  have hS37 : (-45584565211/10000000000) ≤ SR 37 σ t ∧ SR 37 σ t ≤ (-2213825281/500000000) := SR_step 36 hS36 hr37 (by norm_num)
  have hI37 : (10695669349/10000000000) ≤ SI 37 σ t ∧ SI 37 σ t ≤ (2408661471/2000000000) := SI_step 36 hI36 hi37 (by norm_num)
  have hL38 := logb38
  have hp38 : (2645365/16777216) ≤ (((38:ℕ)):ℝ)^(-σ) ∧ (((38:ℕ)):ℝ)^(-σ) ≤ (2683227/16777216) := rpow_mid 38 (by norm_num) rp228 rp229 h1 h2
  have hx38 : (4416227/1048576) ≤ t * Real.log (((38:ℕ)):ℝ) ∧ t * Real.log (((38:ℕ)):ℝ) ≤ (4434205/1048576) := imul_nn (4416227/1048576) (4434205/1048576) hT hL38 (by norm_num)
  have hd38 := dtrig _ (8643/2048) (8989/1048576) (by norm_num) hx38
  have hc38 : (-4800981649/10000000000) ≤ Real.cos (t * Real.log (((38:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((38:ℕ)):ℝ)) ≤ (-290606653/625000000) := cos_encl2 _ (8643/2048) (isub (-4800981649/10000000000) (-290606653/625000000) (imul_py (-2362715433/5000000000) (-4725257231/10000000000) pt278.1 hd38.1 (by norm_num)) (imul_nx (-75550783/10000000000) (75550783/10000000000) pt278.2 hd38.2 (by norm_num)) (by norm_num))
  have hs38 : (-4426792409/5000000000) ≤ Real.sin (t * Real.log (((38:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((38:ℕ)):ℝ)) ≤ (-877224273/1000000000) := sin_encl2 _ (8643/2048) (iadd (-4426792409/5000000000) (-877224273/1000000000) (imul_py (-8813075691/10000000000) (-8812751857/10000000000) pt278.2 hd38.1 (by norm_num)) (imul_nx (-40509127/10000000000) (40509127/10000000000) pt278.1 hd38.2 (by norm_num)) (by norm_num))
  have hr38 : (-767834401/10000000000) ≤ rr 38 σ t ∧ rr 38 σ t ≤ (-146629461/2000000000) := imul_px (-767834401/10000000000) (-146629461/2000000000) hp38 hc38 (by norm_num)
  have hi38 : (-1415978541/10000000000) ≤ ii 38 σ t ∧ ii 38 σ t ≤ (-276634501/2000000000) := imul_px (-1415978541/10000000000) (-276634501/2000000000) hp38 hs38 (by norm_num)
  have hS38 : (-11588099903/2500000000) ≤ SR 38 σ t ∧ SR 38 σ t ≤ (-1800386117/400000000) := SR_step 37 hS37 hr38 (by norm_num)
  have hI38 : (1159961351/1250000000) ≤ SI 38 σ t ∧ SI 38 σ t ≤ (213202697/200000000) := SI_step 37 hI37 hi38 (by norm_num)
  have hL39 := logb39
  have hp39 : (652675/4194304) ≤ (((39:ℕ)):ℝ)^(-σ) ∧ (((39:ℕ)):ℝ)^(-σ) ≤ (2648335/16777216) := rpow_mid 39 (by norm_num) rp230 rp231 h1 h2
  have hx39 : (4447763/1048576) ≤ t * Real.log (((39:ℕ)):ℝ) ∧ t * Real.log (((39:ℕ)):ℝ) ≤ (4466157/1048576) := imul_nn (4447763/1048576) (4466157/1048576) hT hL39 (by norm_num)
  have hd39 := dtrig _ (8705/2048) (9197/1048576) (by norm_num) hx39
  have hc39 : (-2267511201/5000000000) ≤ Real.cos (t * Real.log (((39:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((39:ℕ)):ℝ)) ≤ (-17100839/39062500) := cos_encl2 _ (8705/2048) (isub (-2267511201/5000000000) (-17100839/39062500) (imul_py (-4456504303/10000000000) (-4456332883/10000000000) pt279.1 hd39.1 (by norm_num)) (imul_nx (-78518099/10000000000) (78518099/10000000000) pt279.2 hd39.2 (by norm_num)) (by norm_num))
  have hs39 : (-8991158421/10000000000) ≤ Real.sin (t * Real.log (((39:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((39:ℕ)):ℝ)) ≤ (-8912638593/10000000000) := sin_encl2 _ (8705/2048) (iadd (-8991158421/10000000000) (-8912638593/10000000000) (imul_py (-8952070677/10000000000) (-8951726337/10000000000) pt279.2 hd39.1 (by norm_num)) (imul_nx (-305373/78125000) (305373/78125000) pt279.1 hd39.2 (by norm_num)) (by norm_num))
  have hr39 : (-143173439/2000000000) ≤ rr 39 σ t ∧ rr 39 σ t ≤ (-170307771/2500000000) := imul_px (-143173439/2000000000) (-170307771/2500000000) hp39 hc39 (by norm_num)
  have hi39 : (-354820483/2500000000) ≤ ii 39 σ t ∧ ii 39 σ t ≤ (-1386894319/10000000000) := imul_px (-354820483/2500000000) (-1386894319/10000000000) hp39 hs39 (by norm_num)
  have hS39 : (-47068266807/10000000000) ≤ SR 39 σ t ∧ SR 39 σ t ≤ (-45690884009/10000000000) := SR_step 38 hS38 hr39 (by norm_num)
  have hI39 : (1965102219/2500000000) ≤ SI 39 σ t ∧ SI 39 σ t ≤ (9273240531/10000000000) := SI_step 38 hI38 hi39 (by norm_num)
  have hL40 := logb40
  have hp40 : (1288675/8388608) ≤ (((40:ℕ)):ℝ)^(-σ) ∧ (((40:ℕ)):ℝ)^(-σ) ≤ (2614763/16777216) := rpow_mid 40 (by norm_num) rp232 rp233 h1 h2
  have hx40 : (1119625/262144) ≤ t * Real.log (((40:ℕ)):ℝ) ∧ t * Real.log (((40:ℕ)):ℝ) ≤ (1124215/262144) := imul_nn (1119625/262144) (1124215/262144) hT hL40 (by norm_num)
  have hd40 := dtrig _ (8765/2048) (2295/262144) (by norm_num) hx40
  have hc40 : (-4271843937/10000000000) ≤ Real.cos (t * Real.log (((40:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((40:ℕ)):ℝ)) ≤ (-4112718871/10000000000) := cos_encl2 _ (8765/2048) (isub (-4271843937/10000000000) (-4112718871/10000000000) (imul_py (-524045217/1250000000) (-262012567/625000000) pt280.1 hd40.1 (by norm_num)) (imul_nx (-79482201/10000000000) (79482201/10000000000) pt280.2 hd40.2 (by norm_num)) (by norm_num))
  have hs40 : (-911547511/1000000000) ≤ Real.sin (t * Real.log (((40:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((40:ℕ)):ℝ)) ≤ (-1130215149/1250000000) := sin_encl2 _ (8765/2048) (iadd (-911547511/1000000000) (-1130215149/1250000000) (imul_py (-9078772113/10000000000) (-9078424189/10000000000) pt280.2 hd40.1 (by norm_num)) (imul_nx (-36702997/10000000000) (36702997/10000000000) pt280.1 hd40.2 (by norm_num)) (by norm_num))
  have hr40 : (-332887753/5000000000) ≤ rr 40 σ t ∧ rr 40 σ t ≤ (-315902113/5000000000) := imul_px (-332887753/5000000000) (-315902113/5000000000) hp40 hc40 (by norm_num)
  have hi40 : (-177583151/1250000000) ≤ ii 40 σ t ∧ ii 40 σ t ≤ (-55560303/400000000) := imul_px (-177583151/1250000000) (-55560303/400000000) hp40 hs40 (by norm_num)
  have hS40 : (-47734042313/10000000000) ≤ SR 40 σ t ∧ SR 40 σ t ≤ (-9264537647/2000000000) := SR_step 39 hS39 hr40 (by norm_num)
  have hI40 : (1609935917/2500000000) ≤ SI 40 σ t ∧ SI 40 σ t ≤ (1971058239/2500000000) := SI_step 39 hI39 hi40 (by norm_num)
  have hL41 := logb41
  have hp41 : (1272617/8388608) ≤ (((41:ℕ)):ℝ)^(-σ) ∧ (((41:ℕ)):ℝ)^(-σ) ≤ (2582429/16777216) := rpow_mid 41 (by norm_num) rp234 rp235 h1 h2
  have hx41 : (1127005/262144) ≤ t * Real.log (((41:ℕ)):ℝ) ∧ t * Real.log (((41:ℕ)):ℝ) ≤ (1131683/262144) := imul_nn (1127005/262144) (1131683/262144) hT hL41 (by norm_num)
  have hd41 := dtrig _ (8823/2048) (2339/262144) (by norm_num) hx41
  have hc41 : (-4015634119/10000000000) ≤ Real.cos (t * Real.log (((41:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((41:ℕ)):ℝ)) ≤ (-1925705981/5000000000) := cos_encl2 _ (8823/2048) (isub (-4015634119/10000000000) (-1925705981/5000000000) (imul_py (-983400333/2500000000) (-3933444749/10000000000) pt281.1 hd41.1 (by norm_num)) (imul_nx (-82032787/10000000000) (82032787/10000000000) pt281.2 hd41.2 (by norm_num)) (by norm_num))
  have hs41 : (-2307235643/2500000000) ≤ Real.sin (t * Real.log (((41:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((41:ℕ)):ℝ)) ≤ (-9158380877/10000000000) := sin_encl2 _ (8823/2048) (iadd (-2307235643/2500000000) (-9158380877/10000000000) (imul_py (-9193844711/10000000000) (-4596739369/5000000000) pt281.2 hd41.1 (by norm_num)) (imul_nx (-35097861/10000000000) (35097861/10000000000) pt281.1 hd41.2 (by norm_num)) (by norm_num))
  have hr41 : (-618105531/10000000000) ≤ rr 41 σ t ∧ rr 41 σ t ≤ (-292144557/5000000000) := imul_px (-618105531/10000000000) (-292144557/5000000000) hp41 hc41 (by norm_num)
  have hi41 : (-1420562801/10000000000) ≤ ii 41 σ t ∧ ii 41 σ t ≤ (-55575901/400000000) := imul_px (-1420562801/10000000000) (-55575901/400000000) hp41 hs41 (by norm_num)
  have hS41 : (-12088036961/2500000000) ≤ SR 41 σ t ∧ SR 41 σ t ≤ (-46906977349/10000000000) := SR_step 40 hS40 hr41 (by norm_num)
  have hI41 : (5019180867/10000000000) ≤ SI 41 σ t ∧ SI 41 σ t ≤ (6494835431/10000000000) := SI_step 40 hI40 hi41 (by norm_num)
  have hL42 := logb42
  have hp42 : (2514277/16777216) ≤ (((42:ℕ)):ℝ)^(-σ) ∧ (((42:ℕ)):ℝ)^(-σ) ≤ (2551261/16777216) := rpow_mid 42 (by norm_num) rp236 rp237 h1 h2
  have hx42 : (2268867/524288) ≤ t * Real.log (((42:ℕ)):ℝ) ∧ t * Real.log (((42:ℕ)):ℝ) ≤ (2278205/524288) := imul_nn (2268867/524288) (2278205/524288) hT hL42 (by norm_num)
  have hd42 := dtrig _ (8881/2048) (4669/524288) (by norm_num) hx42
  have hc42 : (-1877260151/5000000000) ≤ Real.cos (t * Real.log (((42:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((42:ℕ)):ℝ)) ≤ (-3588706567/10000000000) := cos_encl2 _ (8881/2048) (isub (-1877260151/5000000000) (-3588706567/10000000000) (imul_py (-458960779/1250000000) (-3671540637/10000000000) pt282.1 hd42.1 (by norm_num)) (imul_nx (-8283407/1000000000) (8283407/1000000000) pt282.2 hd42.2 (by norm_num)) (by norm_num))
  have hs42 : (-1866848369/2000000000) ≤ Real.sin (t * Real.log (((42:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((42:ℕ)):ℝ)) ≤ (-4634238629/5000000000) := sin_encl2 _ (8881/2048) (iadd (-1866848369/2000000000) (-4634238629/5000000000) (imul_py (-930154397/1000000000) (-9301175133/10000000000) pt282.2 hd42.1 (by norm_num)) (imul_nx (-261583/80000000) (261583/80000000) pt282.1 hd42.2 (by norm_num)) (by norm_num))
  have hr42 : (-28546933/500000000) ≤ rr 42 σ t ∧ rr 42 σ t ≤ (-537812851/10000000000) := imul_px (-28546933/500000000) (-537812851/10000000000) hp42 hc42 (by norm_num)
  have hi42 : (-22178597/156250000) ≤ ii 42 σ t ∧ ii 42 σ t ≤ (-1388997983/10000000000) := imul_px (-22178597/156250000) (-1388997983/10000000000) hp42 hs42 (by norm_num)
  have hS42 : (-6115385813/1250000000) ≤ SR 42 σ t ∧ SR 42 σ t ≤ (-237223951/50000000) := SR_step 41 hS41 hr42 (by norm_num)
  have hI42 : (3599750659/10000000000) ≤ SI 42 σ t ∧ SI 42 σ t ≤ (638229681/1250000000) := SI_step 41 hI41 hi42 (by norm_num)
  have hL43 := logb43
  have hp43 : (2484413/16777216) ≤ (((43:ℕ)):ℝ)^(-σ) ∧ (((43:ℕ)):ℝ)^(-σ) ≤ (2521189/16777216) := rpow_mid 43 (by norm_num) rp238 rp239 h1 h2
  have hx43 : (4566301/1048576) ≤ t * Real.log (((43:ℕ)):ℝ) ∧ t * Real.log (((43:ℕ)):ℝ) ≤ (4585187/1048576) := imul_nn (4566301/1048576) (4585187/1048576) hT hL43 (by norm_num)
  have hd43 := dtrig _ (8937/2048) (9443/1048576) (by norm_num) hx43
  have hc43 : (-3500644491/10000000000) ≤ Real.cos (t * Real.log (((43:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((43:ℕ)):ℝ)) ≤ (-133249183/400000000) := cos_encl2 _ (8937/2048) (isub (-3500644491/10000000000) (-133249183/400000000) (imul_py (-3416006293/10000000000) (-3415867773/10000000000) pt283.1 hd43.1 (by norm_num)) (imul_nx (-42319099/5000000000) (42319099/5000000000) pt283.2 hd43.2 (by norm_num)) (by norm_num))
  have hs43 : (-4714607529/5000000000) ≤ Real.sin (t * Real.log (((43:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((43:ℕ)):ℝ)) ≤ (-4683653971/5000000000) := sin_encl2 _ (8937/2048) (iadd (-4714607529/5000000000) (-4683653971/5000000000) (imul_py (-4699226027/5000000000) (-4699035473/5000000000) pt283.2 hd43.1 (by norm_num)) (imul_nx (-7690751/2500000000) (7690751/2500000000) pt283.1 hd43.2 (by norm_num)) (by norm_num))
  have hr43 : (-526057863/10000000000) ≤ rr 43 σ t ∧ rr 43 σ t ≤ (-61662123/1250000000) := imul_px (-526057863/10000000000) (-61662123/1250000000) hp43 hc43 (by norm_num)
  have hi43 : (-354242821/2500000000) ≤ ii 43 σ t ∧ ii 43 σ t ≤ (-1387134887/10000000000) := imul_px (-354242821/2500000000) (-1387134887/10000000000) hp43 hs43 (by norm_num)
  have hS43 : (-49449144367/10000000000) ≤ SR 43 σ t ∧ SR 43 σ t ≤ (-2996130449/625000000) := SR_step 42 hS42 hr43 (by norm_num)
  have hI43 : (3492447/16000000) ≤ SI 43 σ t ∧ SI 43 σ t ≤ (3718702561/10000000000) := SI_step 42 hI42 hi43 (by norm_num)
  have hL44 := logb44
  have hp44 : (2455577/16777216) ≤ (((44:ℕ)):ℝ)^(-σ) ∧ (((44:ℕ)):ℝ)^(-σ) ≤ (1246075/8388608) := rpow_mid 44 (by norm_num) rp240 rp241 h1 h2
  have hx44 : (4593971/1048576) ≤ t * Real.log (((44:ℕ)):ℝ) ∧ t * Real.log (((44:ℕ)):ℝ) ≤ (4612813/1048576) := imul_nn (4593971/1048576) (4612813/1048576) hT hL44 (by norm_num)
  have hd44 := dtrig _ (8991/2048) (9421/1048576) (by norm_num) hx44
  have hc44 : (-650451537/2000000000) ≤ Real.cos (t * Real.log (((44:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((44:ℕ)):ℝ)) ≤ (-1540844119/5000000000) := cos_encl2 _ (8991/2048) (isub (-650451537/2000000000) (-1540844119/5000000000) (imul_py (-5067259/16000000) (-395863631/1250000000) pt284.1 hd44.1 (by norm_num)) (imul_nx (-8522081/1000000000) (8522081/1000000000) pt284.2 hd44.2 (by norm_num)) (by norm_num))
  have hs44 : (-9513699701/10000000000) ≤ Real.sin (t * Real.log (((44:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((44:ℕ)):ℝ)) ≤ (-4728203981/5000000000) := sin_encl2 _ (8991/2048) (iadd (-9513699701/10000000000) (-4728203981/5000000000) (imul_py (-37940981/40000000) (-9484862413/10000000000) pt284.2 hd44.1 (by norm_num)) (imul_nx (-28454451/10000000000) (28454451/10000000000) pt284.1 hd44.2 (by norm_num)) (by norm_num))
  have hr44 : (-483102441/10000000000) ≤ rr 44 σ t ∧ rr 44 σ t ≤ (-14095237/312500000) := imul_px (-483102441/10000000000) (-14095237/312500000) hp44 hc44 (by norm_num)
  have hi44 : (-706600151/5000000000) ≤ ii 44 σ t ∧ ii 44 σ t ≤ (-692037877/5000000000) := imul_px (-706600151/5000000000) (-692037877/5000000000) hp44 hs44 (by norm_num)
  have hS44 : (-6241530851/1250000000) ≤ SR 44 σ t ∧ SR 44 σ t ≤ (-3024320923/625000000) := SR_step 43 hS43 hr44 (by norm_num)
  have hI44 : (769579073/10000000000) ≤ SI 44 σ t ∧ SI 44 σ t ≤ (2334626807/10000000000) := SI_step 43 hI43 hi44 (by norm_num)
  have e1 := imul_nx (5954131817/2500000000) (4954215113/2000000000) hM hS44 (by norm_num)
  have e2 := imul_nn (89102827/1000000000) (169625229/625000000) hT hI44 (by norm_num)
  have e3 := icmul (-5314126851/2500000000) (-155047607/78125000) (((44:ℕ)):ℝ) (by positivity) hr44 (by norm_num)
  have hPR : (1725524067/5000000000) ≤ PRe 44 σ t ∧ PRe 44 σ t ≤ (7638985533/10000000000) := iadd (1725524067/5000000000) (7638985533/10000000000) (iadd (12353777769/5000000000) (27485079229/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-11609247383/2000000000) (-28012772549/5000000000) hT hS44 (by norm_num)
  have f2 := imul_py (-144774221/1250000000) (-378777199/10000000000) hM hI44 (by norm_num)
  have f3 := icmul (-7772601661/1250000000) (-7612416647/1250000000) (((44:ℕ)):ℝ) (by positivity) hi44 (by norm_num)
  have hPI : (161593673/500000000) ≤ PIm 44 σ t ∧ PIm 44 σ t ≤ (3656730979/5000000000) := isub (161593673/500000000) (3656730979/5000000000) (isub (-14416864929/2500000000) (-5486735133/1000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1725524067/5000000000)^2 ≤ PRe 44 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (161593673/500000000)^2 ≤ PIm 44 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 44 σ t (129/256) (65/128) (93/80) (1246075/8388608) (1725524067/5000000000) (161593673/500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp44.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx4 (σ t : ℝ) (h1 : (65/128) ≤ σ) (h2 : σ ≤ (131/256)) (h3 : (369/320) ≤ t) (h4 : t ≤ (741/640)) : ZC σ t := by
  refine ⟨37, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (369/320) ≤ t ∧ t ≤ (741/640) := ⟨h3, h4⟩
  have hM : (-63/128) ≤ σ - 1 ∧ σ - 1 ≤ (-125/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2941827/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11799217/16777216) := rpow_mid 2 (by norm_num) rp293 rp294 h1 h2
  have hx2 : (837841/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (841519/1048576) := imul_nn (837841/1048576) (841519/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (205/256) (1839/1048576) (by norm_num) hx2
  have hc2 : (1737214833/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (871756401/1250000000) := cos_encl2 _ (205/256) (isub (1737214833/2500000000) (871756401/1250000000) (imul_nn (1740362479/2500000000) (435091289/625000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-1573823/1250000000) (1573823/1250000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (179169541/250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (17978027/25000000) := sin_encl2 _ (205/256) (iadd (179169541/250000000) (17978027/25000000) (imul_nn (7178990699/10000000000) (7179001741/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-12209059/10000000000) (12209059/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4873834133/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4789812/9765625) := imul_nn (4873834133/10000000000) (4789812/9765625) hp2 hc2 (by norm_num)
  have hi2 : (1256670459/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (5057493253/10000000000) := imul_nn (1256670459/2500000000) (5057493253/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (14873834133/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14555437/9765625) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1256670459/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (5057493253/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4781211/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (300111/524288) := rpow_mid 3 (by norm_num) rp295 rp296 h1 h2
  have hx3 : (1328375/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1334025/1048576) := imul_nn (1328375/1048576) (1334025/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (325/256) (2825/1048576) (by norm_num) hx3
  have hc3 : (588309351/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2993013353/10000000000) := cos_encl2 _ (325/256) (isub (588309351/2000000000) (2993013353/10000000000) (imul_nn (2967274669/10000000000) (2967285439/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-12863957/5000000000) (12863957/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9541589779/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (597350809/625000000) := sin_encl2 _ (325/256) (iadd (9541589779/10000000000) (597350809/625000000) (imul_nn (298424501/312500000) (9549618691/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-7994253/10000000000) (7994253/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1676578009/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (856624823/5000000000) := imul_nn (1676578009/10000000000) (856624823/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (543836999/1000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1367733373/2500000000) := imul_nn (543836999/1000000000) (1367733373/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (8275206071/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8309008567/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (5232525913/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2105685349/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2063357/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8298249/16777216) := rpow_mid 4 (by norm_num) rp297 rp298 h1 h2
  have hx4 : (838111/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (841761/524288) := imul_nn (838111/524288) (841761/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3281/2048) (1825/524288) (by norm_num) hx4
  have hc4 : (-21705361/625000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-55539931/2000000000) := cos_encl2 _ (3281/2048) (isub (-21705361/625000000) (-55539931/2000000000) (imul_py (-312493663/10000000000) (-39061471/1250000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-34792113/10000000000) (34792113/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4996983937/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2499050989/2500000000) := sin_encl2 _ (3281/2048) (iadd (4996983937/5000000000) (2499050989/2500000000) (imul_nn (9995055637/10000000000) (9995116193/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_nx (-1087763/10000000000) (1087763/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-171772471/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-68306151/5000000000) := imul_px (-171772471/10000000000) (-68306151/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (4916458981/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2472132131/5000000000) := imul_nn (4916458981/10000000000) (2472132131/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (16378639671/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (515043901/312500000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (15381510807/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (15472691007/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1840703/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1852313/4194304) := rpow_mid 5 (by norm_num) rp299 rp300 h1 h2
  have hx5 : (973017/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (977191/524288) := imul_nn (973017/524288) (977191/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3809/2048) (2087/524288) (by norm_num) hx5
  have hc5 : (-2888734967/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2812402759/10000000000) := cos_encl2 _ (3809/2048) (isub (-2888734967/10000000000) (-2812402759/10000000000) (imul_py (-712645039/2500000000) (-285055757/1000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-38154811/10000000000) (38154811/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9573679583/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9596449773/10000000000) := sin_encl2 _ (3809/2048) (iadd (9573679583/10000000000) (9596449773/10000000000) (imul_nn (9585026707/10000000000) (9585102649/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-2836781/2500000000) (2836781/2500000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-318934997/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-123424487/1000000000) := imul_px (-318934997/2500000000) (-123424487/1000000000) hp5 hc5 (by norm_num)
  have hi5 : (42014839/100000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (423804013/1000000000) := imul_nn (42014839/100000000) (423804013/1000000000) hp5 hs5 (by norm_num)
  have hS5 : (15102899683/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (7623579981/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (19582994707/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19710731137/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6706951/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6754063/16777216) := rpow_mid 6 (by norm_num) rp301 rp302 h1 h2
  have hx6 : (1083233/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1087647/524288) := imul_nn (1083233/524288) (1087647/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (265/128) (2207/524288) (by norm_num) hx6
  have hc6 : (-2413480303/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-950602929/2000000000) := cos_encl2 _ (265/128) (isub (-2413480303/5000000000) (-950602929/2000000000) (imul_py (-2395004423/5000000000) (-957993281/2000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-461897/125000000) (461897/125000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4378951387/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (2199576953/2500000000) := sin_encl2 _ (265/128) (iadd (4378951387/5000000000) (2199576953/2500000000) (imul_nn (1755613281/2000000000) (8778144181/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-20163631/10000000000) (20163631/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1943206551/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-237511369/1250000000) := imul_px (-1943206551/10000000000) (-237511369/1250000000) hp6 hc6 (by norm_num)
  have hi6 : (109409587/312500000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1770982899/5000000000) := imul_nn (109409587/312500000) (1770982899/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (3289923283/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1334706901/1000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (23084101491/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (4650539387/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6198223/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3122761/8388608) := rpow_mid 7 (by norm_num) rp303 rp304 h1 h2
  have hx7 : (588219/262144) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (590661/262144) := imul_nn (588219/262144) (590661/262144) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4605/2048) (1221/262144) (by norm_num) hx7
  have hc7 : (-252264617/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-6233980429/10000000000) := cos_encl2 _ (4605/2048) (isub (-252264617/400000000) (-6233980429/10000000000) (imul_py (-195947873/312500000) (-3135131959/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-36283489/10000000000) (36283489/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (7760635269/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (781913099/1000000000) := sin_encl2 _ (4605/2048) (iadd (7760635269/10000000000) (781913099/1000000000) (imul_nn (7789840879/10000000000) (389496269/500000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-2920561/1000000000) (2920561/1000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-234771403/1000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-575774921/2500000000) := imul_px (-234771403/1000000000) (-575774921/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (573422289/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2910766281/10000000000) := imul_nn (573422289/2000000000) (2910766281/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (5405989551/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (5521984663/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3243901617/1250000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1635216451/625000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5788841/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5836059/16777216) := rpow_mid 8 (by norm_num) rp305 rp306 h1 h2
  have hx8 : (1257167/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1262385/524288) := imul_nn (1257167/524288) (1262385/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4921/2048) (2609/524288) (by norm_num) hx8
  have hc8 : (-3713272861/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1471887303/2000000000) := cos_encl2 _ (4921/2048) (isub (-3713272861/5000000000) (-1471887303/2000000000) (imul_py (-924129611/1250000000) (-7392945349/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-16754417/5000000000) (16754417/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (6696848383/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (6770511293/10000000000) := sin_encl2 _ (4921/2048) (iadd (6696848383/10000000000) (6770511293/10000000000) (imul_nn (134672763/200000000) (3366860763/5000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-36789767/10000000000) (36789767/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-51667403/200000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1269656653/5000000000) := imul_px (-51667403/200000000) (-1269656653/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (2310692697/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2355164491/10000000000) := imul_nn (2310692697/10000000000) (2355164491/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (1028576119/1250000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (425232801/500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (28261905633/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (28518627707/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1362561/4194304) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5497229/16777216) := rpow_mid 9 (by norm_num) rp307 rp308 h1 h2
  have hx9 : (1328375/524288) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1334025/524288) := imul_nn (1328375/524288) (1334025/524288) hT hL9 (by norm_num)
  have hd9 := dtrig _ (325/128) (2825/524288) (by norm_num) hx9
  have hc9 : (-8269580251/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4104193497/5000000000) := cos_encl2 _ (325/128) (isub (-8269580251/10000000000) (-4104193497/5000000000) (imul_py (-329561737/400000000) (-411946191/500000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-15268413/5000000000) (15268413/5000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (2811406259/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (2855841503/5000000000) := sin_encl2 _ (325/128) (iadd (2811406259/5000000000) (2855841503/5000000000) (imul_nn (2833603313/5000000000) (2833644449/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-11098527/2500000000) (11098527/2500000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2709613823/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2666575429/10000000000) := imul_px (-2709613823/10000000000) (-2666575429/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (1826626073/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (374298447/2000000000) := imul_nn (1826626073/10000000000) (374298447/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (5518995129/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (5838080591/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (15044265853/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (15195059971/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5164175/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2605419/8388608) := rpow_mid 10 (by norm_num) rp309 rp310 h1 h2
  have hx10 : (2784145/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2795631/1048576) := imul_nn (2784145/1048576) (2795631/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5449/2048) (5743/1048576) (by norm_num) hx10
  have hc10 : (-4445452241/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-1105012071/1250000000) := cos_encl2 _ (5449/2048) (isub (-4445452241/5000000000) (-1105012071/1250000000) (imul_py (-8865567011/10000000000) (-8865434039/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-25337471/10000000000) (25337471/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (2288786903/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2337377879/5000000000) := sin_encl2 _ (5449/2048) (iadd (2288786903/5000000000) (2337377879/5000000000) (imul_nn (578266261/1250000000) (1156549869/2500000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-24278141/5000000000) (24278141/5000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2761427339/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2721059661/10000000000) := imul_px (-2761427339/10000000000) (-2721059661/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (56360703/400000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1451933083/10000000000) := imul_nn (56360703/400000000) (1451933083/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (275756779/1000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (311702093/1000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (31497549281/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1273682121/400000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4918351/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4964641/16777216) := rpow_mid 11 (by norm_num) rp311 rp312 h1 h2
  have hx11 : (362375/131072) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (363897/131072) := imul_nn (362375/131072) (363897/131072) hT hL11 (by norm_num)
  have hd11 := dtrig _ (2837/1024) (761/131072) (by norm_num) hx11
  have hc11 : (-934039901/1000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-185962679/200000000) := cos_encl2 _ (2837/1024) (isub (-934039901/1000000000) (-185962679/200000000) (imul_py (-4659672509/5000000000) (-4659593971/5000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-2631749/1250000000) (2631749/1250000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (893024377/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (3680374291/10000000000) := sin_encl2 _ (2837/1024) (iadd (893024377/2500000000) (3680374291/10000000000) (imul_nn (3626205339/10000000000) (181313323/500000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-54107831/10000000000) (54107831/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-43187037/156250000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1362904501/5000000000) := imul_px (-43187037/156250000) (-1362904501/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (130897979/1250000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2722701/25000000) := imul_nn (130897979/1250000000) (2722701/25000000) hp11 hs11 (by norm_num)
  have hS11 : (-3201289/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (48901491/1250000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (32544733113/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1317245337/400000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4704163/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1187513/4194304) := rpow_mid 12 (by norm_num) rp313 rp314 h1 h2
  have hx12 : (751077/262144) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (754203/262144) := imul_nn (751077/262144) (754203/262144) hT hL12 (by norm_num)
  have hd12 := dtrig _ (735/256) (1563/262144) (by norm_num) hx12
  have hc12 : (-9652309219/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9620273557/10000000000) := cos_encl2 _ (735/256) (isub (-9652309219/10000000000) (-9620273557/10000000000) (imul_py (-1204547129/1250000000) (-602262859/625000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-15932187/10000000000) (15932187/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (1307309581/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1364788993/5000000000) := sin_encl2 _ (735/256) (iadd (1307309581/5000000000) (1364788993/5000000000) (imul_nn (106882993/400000000) (2672122323/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-57455663/10000000000) (57455663/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2732811613/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2697428161/10000000000) := imul_px (-2732811613/10000000000) (-2697428161/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (366556487/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (77281221/1000000000) := imul_nn (366556487/5000000000) (77281221/1000000000) hp12 hs12 (by norm_num)
  have hS12 : (-2739214191/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-2306216233/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (33277846087/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (6740789127/2000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (282211/1048576) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2280425/8388608) := rpow_mid 13 (by norm_num) rp315 rp316 h1 h2
  have hx13 : (775345/262144) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (778575/262144) := imul_nn (775345/262144) (778575/262144) hT hL13 (by norm_num)
  have hd13 := dtrig _ (3035/1024) (1615/262144) (by norm_num) hx13
  have hc13 : (-2463343803/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-983140513/1000000000) := cos_encl2 _ (3035/1024) (isub (-2463343803/2500000000) (-983140513/1000000000) (imul_py (-2460620891/2500000000) (-4921148389/5000000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-85091/78125000) (85091/78125000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (1707242769/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (1828550209/10000000000) := sin_encl2 _ (3035/1024) (iadd (1707242769/10000000000) (1828550209/10000000000) (imul_nn (1767879713/10000000000) (353582653/2000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-3789809/625000000) (3789809/625000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2678618809/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2645998643/10000000000) := imul_px (-2678618809/10000000000) (-2645998643/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (9189657/200000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (497087433/10000000000) := imul_nn (9189657/200000000) (497087433/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-5417833/10000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1238053719/2500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (33737328937/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (8550258267/2500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1086837/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4392401/16777216) := rpow_mid 14 (by norm_num) rp317 rp318 h1 h2
  have hx14 : (398865/131072) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (400495/131072) := imul_nn (398865/131072) (400495/131072) hT hL14 (by norm_num)
  have hd14 := dtrig _ (6245/2048) (815/131072) (by norm_num) hx14
  have hc14 : (-9963185231/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9951533621/10000000000) := cos_encl2 _ (6245/2048) (isub (-9963185231/10000000000) (-9951533621/10000000000) (imul_py (-9957455673/10000000000) (-9957263179/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_px (-2864779/5000000000) (2864779/5000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (17190413/200000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (983368519/10000000000) := sin_encl2 _ (6245/2048) (iadd (17190413/200000000) (983368519/10000000000) (imul_nn (921435677/10000000000) (230363373/2500000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-61915027/10000000000) (61915027/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-2608436631/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-2578662621/10000000000) := imul_px (-2608436631/10000000000) (-2578662621/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (27840103/1250000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (51490651/2000000000) := imul_nn (27840103/1250000000) (51490651/2000000000) hp14 hs14 (by norm_num)
  have hS14 : (-8026269631/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-7530877497/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (33960049761/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (34458486323/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4196543/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (530147/2097152) := rpow_mid 15 (by norm_num) rp319 rp320 h1 h2
  have hx15 : (3274071/1048576) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (3287721/1048576) := imul_nn (3274071/1048576) (3287721/1048576) hT hL15 (by norm_num)
  have hd15 := dtrig _ (801/256) (6825/1048576) (by norm_num) hx15
  have hc15 : (-10000021001/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-2499539441/2500000000) := cos_encl2 _ (801/256) (isub (-10000021001/10000000000) (-2499539441/2500000000) (imul_py (-9999195287/10000000000) (-4999491739/5000000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-412857/5000000000) (412857/5000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (61774909/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (47985917/2500000000) := sin_encl2 _ (801/256) (iadd (61774909/10000000000) (47985917/2500000000) (imul_nn (15857243/1250000000) (126860633/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_nx (-13016607/2000000000) (13016607/2000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-2527943199/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-2500873743/10000000000) := imul_px (-2527943199/10000000000) (-2500873743/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (15451971/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (6065271/1250000000) := imul_nn (15451971/10000000000) (6065271/1250000000) hp15 hs15 (by norm_num)
  have hS15 : (-1055421283/1000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-250793781/250000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (8493875433/2500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (34507008491/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4060213/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (4104431/16777216) := rpow_mid 16 (by norm_num) rp321 rp322 h1 h2
  have hx16 : (1676195/524288) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (1683037/524288) := imul_nn (1676195/524288) (1683037/524288) hT hL16 (by norm_num)
  have hd16 := dtrig _ (6561/2048) (3421/524288) (by norm_num) hx16
  have hc16 : (-199696353/200000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-9976516623/10000000000) := cos_encl2 _ (6561/2048) (isub (-199696353/200000000) (-9976516623/10000000000) (imul_py (-9980773373/10000000000) (-99805609/100000000) pt42.1 hd16.1 (by norm_num)) (imul_nx (-4044277/10000000000) (4044277/10000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-684933687/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-110934121/2000000000) := sin_encl2 _ (6561/2048) (iadd (-684933687/10000000000) (-110934121/2000000000) (imul_py (-77476093/1250000000) (-154948887/2500000000) pt42.2 hd16.1 (by norm_num)) (imul_nx (-65124943/10000000000) (65124943/10000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-122135863/500000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-2414392381/10000000000) := imul_px (-122135863/500000000) (-2414392381/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (-10472771/625000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-33558619/2500000000) := imul_px (-10472771/625000000) (-33558619/2500000000) hp16 hs16 (by norm_num)
  have hS16 : (-1299693009/1000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-12446143621/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (8451984349/2500000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (6874554803/2000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (984047/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1989999/8388608) := rpow_mid 17 (by norm_num) rp323 rp324 h1 h2
  have hx17 : (3425749/1048576) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (3440171/1048576) := imul_nn (3425749/1048576) (3440171/1048576) hT hL17 (by norm_num)
  have hd17 := dtrig _ (6705/2048) (7211/1048576) (by norm_num) hx17
  have hc17 : (-4960820681/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-618953693/625000000) := cos_encl2 _ (6705/2048) (isub (-4960820681/5000000000) (-618953693/625000000) (imul_py (-9912567423/10000000000) (-9912333027/10000000000) pt45.1 hd17.1 (by norm_num)) (imul_nx (-9073939/10000000000) (9073939/10000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-346910117/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-625636447/5000000000) := sin_encl2 _ (6705/2048) (iadd (-346910117/2500000000) (-625636447/5000000000) (imul_py (-659736141/5000000000) (-32986027/250000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-34084093/5000000000) (34084093/5000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-470734987/2000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-2323453997/10000000000) := imul_px (-470734987/2000000000) (-2323453997/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (-329184907/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-293567499/10000000000) := imul_px (-329184907/10000000000) (-293567499/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (-614024201/400000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-7384798809/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (33478752489/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (8519801629/2500000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (1911363/8388608) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (483267/2097152) := rpow_mid 18 (by norm_num) rp325 rp326 h1 h2
  have hx18 : (3494861/1048576) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (3509299/1048576) := imul_nn (3494861/1048576) (3509299/1048576) hT hL18 (by norm_num)
  have hd18 := dtrig _ (855/256) (7219/1048576) (by norm_num) hx18
  have hc18 : (-4908842419/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-1223791683/1250000000) := cos_encl2 _ (855/256) (isub (-4908842419/5000000000) (-1223791683/1250000000) (imul_py (-2451031331/2500000000) (-4901946489/5000000000) pt48.1 hd18.1 (by norm_num)) (imul_nx (-6779757/5000000000) (6779757/5000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-407409419/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-951002973/5000000000) := sin_encl2 _ (855/256) (iadd (-407409419/2000000000) (-951002973/5000000000) (imul_py (-1969549859/10000000000) (-984751591/5000000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-16874309/2500000000) (16874309/2500000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-452476797/2000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1115374633/5000000000) := imul_px (-452476797/2000000000) (-1115374633/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (-234708223/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-433376287/10000000000) := imul_px (-234708223/5000000000) (-433376287/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (-1761298901/1000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-4250086721/2500000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (33009336043/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (33645830229/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3718411/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3761431/16777216) := rpow_mid 19 (by norm_num) rp327 rp328 h1 h2
  have hx19 : (890059/262144) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (893749/262144) := imul_nn (890059/262144) (893749/262144) hT hL19 (by norm_num)
  have hd19 := dtrig _ (871/256) (1845/262144) (by norm_num) hx19
  have hc19 : (-9680110843/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4821791059/5000000000) := cos_encl2 _ (871/256) (isub (-9680110843/10000000000) (-4821791059/5000000000) (imul_py (-9661966133/10000000000) (-2415431707/2500000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-1814471/1000000000) (1814471/1000000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-2646065357/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2509997417/10000000000) := sin_encl2 _ (871/256) (iadd (-2646065357/10000000000) (-2509997417/10000000000) (imul_py (-1289031657/5000000000) (-128899973/500000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-68002043/10000000000) (68002043/10000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-434053767/2000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-267168893/1250000000) := imul_px (-434053767/2000000000) (-267168893/1250000000) hp19 hc19 (by norm_num)
  have hi19 : (-593244569/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-55630219/1000000000) := imul_px (-593244569/10000000000) (-55630219/1000000000) hp19 hs19 (by norm_num)
  have hS19 : (-3956651569/2000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-4784424507/2500000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (16208045737/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (33089528039/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3622081/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3664721/16777216) := rpow_mid 20 (by norm_num) rp329 rp330 h1 h2
  have hx20 : (1811077/524288) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (1818491/524288) := imul_nn (1811077/524288) (1818491/524288) hT hL20 (by norm_num)
  have hd20 := dtrig _ (7089/2048) (3707/524288) (by norm_num) hx20
  have hc20 : (-9515109333/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-9470411327/10000000000) := cos_encl2 _ (7089/2048) (isub (-9515109333/10000000000) (-9470411327/10000000000) (imul_py (-4746439487/5000000000) (-4746320843/5000000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-22230359/10000000000) (22230359/10000000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-1605600673/5000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-1538441583/5000000000) := sin_encl2 _ (7089/2048) (iadd (-1605600673/5000000000) (-1538441583/5000000000) (imul_py (-196505097/625000000) (-39300037/125000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-33559897/5000000000) (33559897/5000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-2029714/9765625) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-255574263/1250000000) := imul_px (-2029714/9765625) (-255574263/1250000000) hp20 hc20 (by norm_num)
  have hi20 : (-701436819/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-664277079/10000000000) := imul_px (-701436819/10000000000) (-664277079/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-21861684981/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-5295573033/2500000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (6342930931/2000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (405315637/125000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3532769/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1787519/8388608) := rpow_mid 21 (by norm_num) rp331 rp332 h1 h2
  have hx21 : (3681251/1048576) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (3696669/1048576) := imul_nn (3681251/1048576) (3696669/1048576) hT hL21 (by norm_num)
  have hd21 := dtrig _ (7205/2048) (7709/1048576) (by norm_num) hx21
  have hc21 : (-1865339371/2000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-185447763/200000000) := cos_encl2 _ (7205/2048) (isub (-1865339371/2000000000) (-185447763/200000000) (imul_py (-1859933633/2000000000) (-232485421/250000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-2702869/1000000000) (2702869/1000000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-3744804691/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-901991333/2500000000) := sin_encl2 _ (7205/2048) (iadd (-3744804691/10000000000) (-901991333/2500000000) (imul_py (-367643469/1000000000) (-3676335333/10000000000) pt57.2 hd21.1 (by norm_num)) (imul_nx (-68370001/10000000000) (68370001/10000000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-397483059/2000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-244060199/1250000000) := imul_px (-397483059/2000000000) (-244060199/1250000000) hp21 hc21 (by norm_num)
  have hi21 : (-797976201/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-189931811/2500000000) := imul_px (-797976201/10000000000) (-189931811/2500000000) hp21 hs21 (by norm_num)
  have hS21 : (-5962275069/2500000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-5783693431/2500000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (15458339227/5000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (7916380929/2500000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3449663/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (1745787/8388608) := rpow_mid 22 (by norm_num) rp333 rp334 h1 h2
  have hx22 : (934375/262144) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (938265/262144) := imul_nn (934375/262144) (938265/262144) hT hL22 (by norm_num)
  have hd22 := dtrig _ (7315/2048) (1945/262144) (by norm_num) hx22
  have hc22 : (-9119829967/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-1811538941/2000000000) := cos_encl2 _ (7315/2048) (isub (-9119829967/10000000000) (-1811538941/2000000000) (imul_py (-9088887423/10000000000) (-9088637249/10000000000) pt60.1 hd22.1 (by norm_num)) (imul_nx (-1933909/625000000) (1933909/625000000) pt60.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-1059455627/2500000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-1025709037/2500000000) := sin_encl2 _ (7315/2048) (iadd (-1059455627/2500000000) (-1025709037/2500000000) (imul_py (-1042596681/2500000000) (-1042567983/2500000000) pt60.2 hd22.1 (by norm_num)) (imul_nx (-8429473/1250000000) (8429473/1250000000) pt60.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-1897964549/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-186240639/1000000000) := imul_px (-1897964549/10000000000) (-186240639/1000000000) hp22 hc22 (by norm_num)
  have hi22 : (-110243789/1250000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-843608501/10000000000) := imul_px (-110243789/1250000000) (-843608501/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-1029882593/400000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-12498590057/5000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (15017364071/5000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (6164383043/2000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (210755/1048576) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (3413641/16777216) := rpow_mid 23 (by norm_num) rp335 rp336 h1 h2
  have hx23 : (236953/65536) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (237927/65536) := imul_nn (236953/65536) (237927/65536) hT hL23 (by norm_num)
  have hd23 := dtrig _ (1855/512) (487/65536) (by norm_num) hx23
  have hc23 : (-4448817663/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-4414284539/5000000000) := cos_encl2 _ (1855/512) (isub (-4448817663/5000000000) (-4414284539/5000000000) (imul_py (-110790307/125000000) (-2215744961/2500000000) pt63.1 hd23.1 (by norm_num)) (imul_nx (-17205383/5000000000) (17205383/5000000000) pt63.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-469654863/1000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-4564694993/10000000000) := sin_encl2 _ (1855/512) (iadd (-469654863/1000000000) (-4564694993/10000000000) (imul_py (-4630685739/10000000000) (-1157639471/2500000000) pt63.2 hd23.1 (by norm_num)) (imul_nx (-65862891/10000000000) (65862891/10000000000) pt63.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-181039171/1000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-887234247/5000000000) := imul_px (-181039171/1000000000) (-887234247/5000000000) hp23 hc23 (by norm_num)
  have hi23 : (-59725087/625000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-917465489/10000000000) := imul_px (-59725087/625000000) (-917465489/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (-5511491307/2000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-836614019/312500000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (116316507/40000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (14952224863/5000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3299435/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (208791/1048576) := rpow_mid 24 (by norm_num) rp337 rp338 h1 h2
  have hx24 : (3842709/1048576) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (3858795/1048576) := imul_nn (3842709/1048576) (3858795/1048576) hT hL24 (by norm_num)
  have hd24 := dtrig _ (7521/2048) (8043/1048576) (by norm_num) hx24
  have hc24 : (-2165749949/2500000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (-8585091229/10000000000) := cos_encl2 _ (7521/2048) (isub (-2165749949/2500000000) (-8585091229/10000000000) (imul_py (-2156043091/2500000000) (-8623918661/10000000000) pt66.1 hd24.1 (by norm_num)) (imul_nx (-4853429/1250000000) (4853429/1250000000) pt66.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24 : (-1025626363/2000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (-2497840577/5000000000) := sin_encl2 _ (7521/2048) (iadd (-1025626363/2000000000) (-2497840577/5000000000) (imul_py (-5061980941/10000000000) (-1265458007/2500000000) pt66.2 hd24.1 (by norm_num)) (imul_nx (-33075437/5000000000) (33075437/5000000000) pt66.1 hd24.2 (by norm_num)) (by norm_num))
  have hr24 : (-344992903/2000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (-211044777/1250000000) := imul_px (-344992903/2000000000) (-211044777/1250000000) hp24 hc24 (by norm_num)
  have hi24 : (-1021106501/10000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (-122807363/1250000000) := imul_px (-1021106501/10000000000) (-122807363/1250000000) hp24 hs24 (by norm_num)
  have hS24 : (-585648421/200000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (-3557500853/1250000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (28058020249/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (14460995411/5000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (3231227/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (3272117/16777216) := rpow_mid 25 (by norm_num) rp339 rp340 h1 h2
  have hx25 : (3891917/1048576) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (3907891/1048576) := imul_nn (3891917/1048576) (3907891/1048576) hT hL25 (by norm_num)
  have hd25 := dtrig _ (7617/2048) (7987/1048576) (by norm_num) hx25
  have hc25 : (-336763947/400000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (-2083917489/2500000000) := cos_encl2 _ (7617/2048) (isub (-336763947/400000000) (-2083917489/2500000000) (imul_py (-8377505829/10000000000) (-4188631401/5000000000) pt69.1 hd25.1 (by norm_num)) (imul_nx (-20796423/5000000000) (20796423/5000000000) pt69.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25 : (-1381085547/2500000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (-539656091/1000000000) := sin_encl2 _ (7617/2048) (iadd (-1381085547/2500000000) (-539656091/1000000000) (imul_py (-5460530753/10000000000) (-1092074469/2000000000) pt69.2 hd25.1 (by norm_num)) (imul_nx (-12762287/2000000000) (12762287/2000000000) pt69.1 hd25.2 (by norm_num)) (by norm_num))
  have hr25 : (-4105013/25000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (-1605417837/10000000000) := imul_px (-4105013/25000000) (-1605417837/10000000000) hp25 hc25 (by norm_num)
  have hi25 : (-538715541/5000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (-1039356787/10000000000) := imul_px (-538715541/5000000000) (-1039356787/10000000000) hp25 hs25 (by norm_num)
  have hS25 : (-24739541/8000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (-30065424661/10000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (26980589167/10000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (5576526807/2000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (3167023/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (400949/2097152) := rpow_mid 26 (by norm_num) rp341 rp342 h1 h2
  have hx26 : (984873/262144) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (988887/262144) := imul_nn (984873/262144) (988887/262144) hT hL26 (by norm_num)
  have hd26 := dtrig _ (3855/1024) (2007/262144) (by norm_num) hx26
  have hc26 : (-8165666237/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-4038039293/5000000000) := cos_encl2 _ (3855/1024) (isub (-8165666237/10000000000) (-4038039293/5000000000) (imul_py (-8120991417/10000000000) (-4060376703/5000000000) pt72.1 hd26.1 (by norm_num)) (imul_nx (-2233741/500000000) (2233741/500000000) pt72.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26 : (-1474342477/2500000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (-1154569737/2000000000) := sin_encl2 _ (3855/1024) (iadd (-1474342477/2500000000) (-1154569737/2000000000) (imul_py (-2917597403/5000000000) (-5835023787/10000000000) pt72.2 hd26.1 (by norm_num)) (imul_nx (-31087551/5000000000) (31087551/5000000000) pt72.1 hd26.2 (by norm_num)) (by norm_num))
  have hr26 : (-1561172349/10000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-1524515547/10000000000) := imul_px (-1561172349/10000000000) (-1524515547/10000000000) hp26 hc26 (by norm_num)
  have hi26 : (-140937839/1250000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (-217947299/2000000000) := imul_px (-140937839/1250000000) (-217947299/2000000000) hp26 hs26 (by norm_num)
  have hS26 : (-32485598599/10000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (-1974371263/625000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (5170617291/2000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (1339644877/500000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (1553223/8388608) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (196669/1048576) := rpow_mid 27 (by norm_num) rp343 rp344 h1 h2
  have hx27 : (1992425/524288) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (2000663/524288) := imul_nn (1992425/524288) (2000663/524288) hT hL27 (by norm_num)
  have hd27 := dtrig _ (7799/2048) (4119/524288) (by norm_num) hx27
  have hc27 : (-7908395801/10000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-7811009407/10000000000) := cos_encl2 _ (7799/2048) (isub (-7908395801/10000000000) (-7811009407/10000000000) (imul_py (-7859823887/10000000000) (-7859581321/10000000000) pt75.1 hd27.1 (by norm_num)) (imul_nx (-24285957/5000000000) (24285957/5000000000) pt75.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27 : (-780529817/1250000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (-6120548381/10000000000) := sin_encl2 _ (7799/2048) (iadd (-780529817/1250000000) (-6120548381/10000000000) (imul_py (-6182488859/10000000000) (-3091149029/5000000000) pt75.2 hd27.1 (by norm_num)) (imul_nx (-61749677/10000000000) (61749677/10000000000) pt75.1 hd27.2 (by norm_num)) (by norm_num))
  have hr27 : (-1483284277/10000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-1446275647/10000000000) := imul_px (-1483284277/10000000000) (-1446275647/10000000000) hp27 hc27 (by norm_num)
  have hi27 : (-1171157979/10000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (-141659029/1250000000) := imul_px (-1171157979/10000000000) (-141659029/1250000000) hp27 hs27 (by norm_num)
  have hS27 : (-8492220719/2500000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (-6607243171/2000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (6170482119/2500000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (6414906327/2500000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (1524585/8388608) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (772281/4194304) := rpow_mid 28 (by norm_num) rp345 rp346 h1 h2
  have hx28 : (2014381/524288) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (2022739/524288) := imul_nn (2014381/524288) (2022739/524288) hT hL28 (by norm_num)
  have hd28 := dtrig _ (7885/2048) (4179/524288) (by norm_num) hx28
  have hc28 : (-119456581/156250000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-7541247957/10000000000) := cos_encl2 _ (7885/2048) (isub (-119456581/156250000) (-7541247957/10000000000) (imul_py (-379667759/500000000) (-7593113961/10000000000) pt78.1 hd28.1 (by norm_num)) (imul_nx (-12966501/2500000000) (12966501/2500000000) pt78.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28 : (-1641879533/2500000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (-6446261041/10000000000) := sin_encl2 _ (7885/2048) (iadd (-1641879533/2500000000) (-6446261041/10000000000) (imul_py (-6506992941/10000000000) (-813348279/1250000000) pt78.2 hd28.1 (by norm_num)) (imul_nx (-60525191/10000000000) (60525191/10000000000) pt78.1 hd28.2 (by norm_num)) (by norm_num))
  have hr28 : (-1407685057/10000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-1370581807/10000000000) := imul_px (-1407685057/10000000000) (-1370581807/10000000000) hp28 hc28 (by norm_num)
  have hi28 : (-241850351/2000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (-73223359/625000000) := imul_px (-241850351/2000000000) (-73223359/625000000) hp28 hs28 (by norm_num)
  have hS28 : (-35376567933/10000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (-17203398831/5000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (23472676721/10000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (6122012891/2500000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (2994905/16777216) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (758641/4194304) := rpow_mid 29 (by norm_num) rp347 rp348 h1 h2
  have hx29 : (4071151/1048576) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (4088081/1048576) := imul_nn (4071151/1048576) (4088081/1048576) hT hL29 (by norm_num)
  have hd29 := dtrig _ (249/64) (8465/1048576) (by norm_num) hx29
  have hc29 : (-3689225839/5000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-7268272011/10000000000) := cos_encl2 _ (249/64) (isub (-3689225839/5000000000) (-7268272011/10000000000) (imul_py (-1464696233/2000000000) (-1830810631/2500000000) pt81.1 hd29.1 (by norm_num)) (imul_nx (-54970513/10000000000) (54970513/10000000000) pt81.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29 : (-1373685117/2000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (-6749960923/10000000000) := sin_encl2 _ (249/64) (iadd (-1373685117/2000000000) (-6749960923/10000000000) (imul_py (-6809304197/10000000000) (-6809082311/10000000000) pt81.2 hd29.1 (by norm_num)) (imul_nx (-14780347/2500000000) (14780347/2500000000) pt81.1 hd29.2 (by norm_num)) (by norm_num))
  have hr29 : (-333642719/2500000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-324365261/2500000000) := imul_px (-333642719/2500000000) (-324365261/2500000000) hp29 hc29 (by norm_num)
  have hi29 : (-31058009/250000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (-602468601/5000000000) := imul_px (-31058009/250000000) (-602468601/5000000000) hp29 hs29 (by norm_num)
  have hS29 : (-36711138809/10000000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (-17852129353/5000000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (22230356361/10000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (11641557181/5000000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (2943397/16777216) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (2982769/16777216) := rpow_mid 30 (by norm_num) rp349 rp350 h1 h2
  have hx30 : (4112521/1048576) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (4129655/1048576) := imul_nn (4112521/1048576) (4129655/1048576) hT hL30 (by norm_num)
  have hd30 := dtrig _ (8049/2048) (8567/1048576) (by norm_num) hx30
  have hc30 : (-1776616531/2500000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-6990320403/10000000000) := cos_encl2 _ (8049/2048) (isub (-1776616531/2500000000) (-6990320403/10000000000) (imul_py (-881063861/1250000000) (-7048275639/10000000000) pt84.1 hd30.1 (by norm_num)) (imul_nx (-14488809/2500000000) (14488809/2500000000) pt84.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30 : (-1787785061/2500000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-351786451/500000000) := sin_encl2 _ (8049/2048) (iadd (-1787785061/2500000000) (-351786451/500000000) (imul_py (-443347063/625000000) (-221666133/312500000) pt84.2 hd30.1 (by norm_num)) (imul_nx (-14396809/2500000000) (14396809/2500000000) pt84.1 hd30.2 (by norm_num)) (by norm_num))
  have hr30 : (-157929561/1250000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-613191369/5000000000) := imul_px (-157929561/1250000000) (-613191369/5000000000) hp30 hc30 (by norm_num)
  have hi30 : (-1271378961/10000000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-77146827/625000000) := imul_px (-1271378961/10000000000) (-77146827/625000000) hp30 hs30 (by norm_num)
  have hS30 : (-37974575297/10000000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-9232660361/2500000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (104794887/50000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (2204876513/1000000000) := SI_step 29 hI29 hi30 (by norm_num)
  have hL31 := logb31
  have hp31 : (1447211/8388608) ≤ (((31:ℕ)):ℝ)^(-σ) ∧ (((31:ℕ)):ℝ)^(-σ) ≤ (1466757/8388608) := rpow_mid 31 (by norm_num) rp351 rp352 h1 h2
  have hx31 : (518997/131072) ≤ t * Real.log (((31:ℕ)):ℝ) ∧ t * Real.log (((31:ℕ)):ℝ) ≤ (521131/131072) := imul_nn (518997/131072) (521131/131072) hT hL31 (by norm_num)
  have hd31 := dtrig _ (4063/1024) (1067/131072) (by norm_num) hx31
  have hc31 : (-6836753021/10000000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ≤ (-6716805441/10000000000) := cos_encl2 _ (4063/1024) (isub (-6836753021/10000000000) (-6716805441/10000000000) (imul_py (-3388445753/5000000000) (-1694166739/2500000000) pt87.1 hd31.1 (by norm_num)) (imul_nx (-11972303/2000000000) (11972303/2000000000) pt87.2 hd31.2 (by norm_num)) (by norm_num))
  have hs31 : (-7408652711/10000000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ≤ (-3649036809/5000000000) := sin_encl2 _ (4063/1024) (iadd (-7408652711/10000000000) (-3649036809/5000000000) (imul_py (-114898203/156250000) (-7353241337/10000000000) pt87.2 hd31.1 (by norm_num)) (imul_nx (-55167719/10000000000) (55167719/10000000000) pt87.1 hd31.2 (by norm_num)) (by norm_num))
  have hr31 : (-1195413513/10000000000) ≤ rr 31 σ t ∧ rr 31 σ t ≤ (-579394979/5000000000) := imul_px (-1195413513/10000000000) (-579394979/5000000000) hp31 hc31 (by norm_num)
  have hi31 : (-64770539/500000000) ≤ ii 31 σ t ∧ ii 31 σ t ≤ (-1259070923/10000000000) := imul_px (-64770539/500000000) (-1259070923/10000000000) hp31 hs31 (by norm_num)
  have hS31 : (-3916998881/1000000000) ≤ SR 31 σ t ∧ SR 31 σ t ≤ (-19044715701/5000000000) := SR_step 30 hS30 hr31 (by norm_num)
  have hI31 : (983178331/500000000) ≤ SI 31 σ t ∧ SI 31 σ t ≤ (20789694207/10000000000) := SI_step 30 hI30 hi31 (by norm_num)
  have hL32 := logb32
  have hp32 : (2847777/16777216) ≤ (((32:ℕ)):ℝ)^(-σ) ∧ (((32:ℕ)):ℝ)^(-σ) ≤ (1443299/8388608) := rpow_mid 32 (by norm_num) rp353 rp354 h1 h2
  have hx32 : (523779/131072) ≤ t * Real.log (((32:ℕ)):ℝ) ∧ t * Real.log (((32:ℕ)):ℝ) ≤ (525949/131072) := imul_nn (523779/131072) (525949/131072) hT hL32 (by norm_num)
  have hd32 := dtrig _ (8201/2048) (1085/131072) (by norm_num) hx32
  have hc32 : (-3282999877/5000000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ≤ (-3220003997/5000000000) := cos_encl2 _ (8201/2048) (isub (-3282999877/5000000000) (-3220003997/5000000000) (imul_py (-6503115279/10000000000) (-6502892469/10000000000) pt90.1 hd32.1 (by norm_num)) (imul_nx (-2515379/400000000) (2515379/400000000) pt90.2 hd32.2 (by norm_num)) (by norm_num))
  have hs32 : (-7650508451/10000000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ≤ (-1885645997/2500000000) := sin_encl2 _ (8201/2048) (iadd (-7650508451/10000000000) (-1885645997/2500000000) (imul_py (-3798338179/5000000000) (-7596416081/10000000000) pt90.2 hd32.1 (by norm_num)) (imul_nx (-53832093/10000000000) (53832093/10000000000) pt90.1 hd32.2 (by norm_num)) (by norm_num))
  have hr32 : (-56485539/500000000) ≤ rr 32 σ t ∧ rr 32 σ t ≤ (-1093131699/10000000000) := imul_px (-56485539/500000000) (-1093131699/10000000000) hp32 hc32 (by norm_num)
  have hi32 : (-658152771/5000000000) ≤ ii 32 σ t ∧ ii 32 σ t ≤ (-1280283761/10000000000) := imul_px (-658152771/5000000000) (-1280283761/10000000000) hp32 hs32 (by norm_num)
  have hS32 : (-4029969959/1000000000) ≤ SR 32 σ t ∧ SR 32 σ t ≤ (-39182563101/10000000000) := SR_step 31 hS31 hr32 (by norm_num)
  have hI32 : (9173630539/5000000000) ≤ SI 32 σ t ∧ SI 32 σ t ≤ (9754705223/5000000000) := SI_step 31 hI31 hi32 (by norm_num)
  have hL33 := logb33
  have hp33 : (1401643/8388608) ≤ (((33:ℕ)):ℝ)^(-σ) ∧ (((33:ℕ)):ℝ)^(-σ) ≤ (1420921/8388608) := rpow_mid 33 (by norm_num) rp355 rp356 h1 h2
  have hx33 : (4227625/1048576) ≤ t * Real.log (((33:ℕ)):ℝ) ∧ t * Real.log (((33:ℕ)):ℝ) ≤ (4244951/1048576) := imul_nn (4227625/1048576) (4244951/1048576) hT hL33 (by norm_num)
  have hd33 := dtrig _ (4137/1024) (8663/1048576) (by norm_num) hx33
  have hc33 : (-3146448989/5000000000) ≤ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ≤ (-1540853303/2500000000) := cos_encl2 _ (4137/1024) (isub (-3146448989/5000000000) (-1540853303/2500000000) (imul_py (-3114130937/5000000000) (-1557012329/2500000000) pt93.1 hd33.1 (by norm_num)) (imul_nx (-8079513/1250000000) (8079513/1250000000) pt93.2 hd33.2 (by norm_num)) (by norm_num))
  have hs33 : (-7875058281/10000000000) ≤ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ≤ (-242871233/312500000) := sin_encl2 _ (4137/1024) (iadd (-7875058281/10000000000) (-242871233/312500000) (imul_py (-782360237/1000000000) (-7823335367/10000000000) pt93.2 hd33.1 (by norm_num)) (imul_nx (-51455911/10000000000) (51455911/10000000000) pt93.1 hd33.2 (by norm_num)) (by norm_num))
  have hr33 : (-1065935003/10000000000) ≤ rr 33 σ t ∧ rr 33 σ t ≤ (-41193509/400000000) := imul_px (-1065935003/10000000000) (-41193509/400000000) hp33 hc33 (by norm_num)
  have hi33 : (-1333932363/10000000000) ≤ ii 33 σ t ∧ ii 33 σ t ≤ (-649297263/5000000000) := imul_px (-1333932363/10000000000) (-649297263/5000000000) hp33 hs33 (by norm_num)
  have hS33 : (-41365634593/10000000000) ≤ SR 33 σ t ∧ SR 33 σ t ≤ (-20106200413/5000000000) := SR_step 32 hS32 hr33 (by norm_num)
  have hI33 : (3402665743/2000000000) ≤ SI 33 σ t ∧ SI 33 σ t ≤ (227635199/125000000) := SI_step 32 hI32 hi33 (by norm_num)
  have hL34 := logb34
  have hp34 : (690197/4194304) ≤ (((34:ℕ)):ℝ)^(-σ) ∧ (((34:ℕ)):ℝ)^(-σ) ≤ (2799085/16777216) := rpow_mid 34 (by norm_num) rp357 rp358 h1 h2
  have hx34 : (1065965/262144) ≤ t * Real.log (((34:ℕ)):ℝ) ∧ t * Real.log (((34:ℕ)):ℝ) ≤ (1070355/262144) := imul_nn (1065965/262144) (1070355/262144) hT hL34 (by norm_num)
  have hd34 := dtrig _ (8345/2048) (2195/262144) (by norm_num) hx34
  have hc34 : (-6020622699/10000000000) ≤ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ≤ (-5885859397/10000000000) := cos_encl2 _ (8345/2048) (isub (-6020622699/10000000000) (-5885859397/10000000000) (imul_py (-2976672699/5000000000) (-2976568349/5000000000) pt96.1 hd34.1 (by norm_num)) (imul_nx (-67277301/10000000000) (67277301/10000000000) pt96.2 hd34.2 (by norm_num)) (by norm_num))
  have hs34 : (-8084628223/10000000000) ≤ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ≤ (-1996162183/2500000000) := sin_encl2 _ (8345/2048) (iadd (-8084628223/10000000000) (-1996162183/2500000000) (imul_py (-8034779311/10000000000) (-2008624411/2500000000) pt96.2 hd34.1 (by norm_num)) (imul_nx (-3115557/625000000) (3115557/625000000) pt96.1 hd34.2 (by norm_num)) (by norm_num))
  have hr34 : (-1004471463/10000000000) ≤ rr 34 σ t ∧ rr 34 σ t ≤ (-968552231/10000000000) := imul_px (-1004471463/10000000000) (-968552231/10000000000) hp34 hc34 (by norm_num)
  have hi34 : (-67441349/500000000) ≤ ii 34 σ t ∧ ii 34 σ t ≤ (-328480041/2500000000) := imul_px (-67441349/500000000) (-328480041/2500000000) hp34 hs34 (by norm_num)
  have hS34 : (-5296263257/1250000000) ≤ SR 34 σ t ∧ SR 34 σ t ≤ (-41180953057/10000000000) := SR_step 33 hS33 hr34 (by norm_num)
  have hI34 : (3132900347/2000000000) ≤ SI 34 σ t ∧ SI 34 σ t ≤ (4224223939/2500000000) := SI_step 33 hI33 hi34 (by norm_num)
  have hL35 := logb35
  have hp35 : (1360069/8388608) ≤ (((35:ℕ)):ℝ)^(-σ) ∧ (((35:ℕ)):ℝ)^(-σ) ≤ (344773/2097152) := rpow_mid 35 (by norm_num) rp359 rp360 h1 h2
  have hx35 : (2149263/524288) ≤ t * Real.log (((35:ℕ)):ℝ) ∧ t * Real.log (((35:ℕ)):ℝ) ≤ (2158193/524288) := imul_nn (2149263/524288) (2158193/524288) hT hL35 (by norm_num)
  have hd35 := dtrig _ (8413/2048) (4465/524288) (by norm_num) hx35
  have hc35 : (-1150681077/2000000000) ≤ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ≤ (-561305513/1000000000) := cos_encl2 _ (8413/2048) (isub (-1150681077/2000000000) (-561305513/1000000000) (imul_py (-1420833327/2500000000) (-5683127207/10000000000) pt99.1 hd35.1 (by norm_num)) (imul_nx (-70072077/10000000000) (70072077/10000000000) pt99.2 hd35.2 (by norm_num)) (by norm_num))
  have hs35 : (-2069096287/2500000000) ≤ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ≤ (-8179284693/10000000000) := sin_encl2 _ (8413/2048) (iadd (-2069096287/2500000000) (-8179284693/10000000000) (imul_py (-822798411/1000000000) (-8227685731/10000000000) pt99.2 hd35.1 (by norm_num)) (imul_nx (-24200519/5000000000) (24200519/5000000000) pt99.1 hd35.2 (by norm_num)) (by norm_num))
  have hr35 : (-945863169/10000000000) ≤ rr 35 σ t ∧ rr 35 σ t ≤ (-910060677/10000000000) := imul_px (-945863169/10000000000) (-910060677/10000000000) hp35 hc35 (by norm_num)
  have hi35 : (-1360642499/10000000000) ≤ ii 35 σ t ∧ ii 35 σ t ≤ (-1326130813/10000000000) := imul_px (-1360642499/10000000000) (-1326130813/10000000000) hp35 hs35 (by norm_num)
  have hS35 : (-1732638769/400000000) ≤ SR 35 σ t ∧ SR 35 σ t ≤ (-21045506867/5000000000) := SR_step 34 hS34 hr35 (by norm_num)
  have hI35 : (3575964809/2500000000) ≤ SI 35 σ t ∧ SI 35 σ t ≤ (15570764943/10000000000) := SI_step 34 hI34 hi35 (by norm_num)
  have hL36 := logb36
  have hp36 : (2681207/16777216) ≤ (((36:ℕ)):ℝ)^(-σ) ∧ (((36:ℕ)):ℝ)^(-σ) ≤ (84969/524288) := rpow_mid 36 (by norm_num) rp361 rp362 h1 h2
  have hx36 : (4332933/1048576) ≤ t * Real.log (((36:ℕ)):ℝ) ∧ t * Real.log (((36:ℕ)):ℝ) ≤ (4350587/1048576) := imul_nn (4332933/1048576) (4350587/1048576) hT hL36 (by norm_num)
  have hd36 := dtrig _ (265/64) (8827/1048576) (by norm_num) hx36
  have hc36 : (-342622171/625000000) ≤ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ≤ (-133504491/250000000) := cos_encl2 _ (265/64) (isub (-342622171/625000000) (-133504491/250000000) (imul_py (-5411163053/10000000000) (-5410971323/10000000000) pt102.1 hd36.1 (by norm_num)) (imul_nx (-70791683/10000000000) (70791683/10000000000) pt102.2 hd36.2 (by norm_num)) (by norm_num))
  have hs36 : (-2113757319/2500000000) ≤ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ≤ (-8363628067/10000000000) := sin_encl2 _ (265/64) (iadd (-2113757319/2500000000) (-8363628067/10000000000) (imul_py (-1681895531/2000000000) (-1051147461/1250000000) pt102.2 hd36.1 (by norm_num)) (imul_nx (-45551621/10000000000) (45551621/10000000000) pt102.1 hd36.2 (by norm_num)) (by norm_num))
  have hr36 : (-888435769/10000000000) ≤ rr 36 σ t ∧ rr 36 σ t ≤ (-1365483/16000000) := imul_px (-888435769/10000000000) (-1365483/16000000) hp36 hc36 (by norm_num)
  have hi36 : (-685134299/5000000000) ≤ ii 36 σ t ∧ ii 36 σ t ≤ (-1336611397/10000000000) := imul_px (-685134299/5000000000) (-1336611397/10000000000) hp36 hs36 (by norm_num)
  have hS36 : (-22102202497/5000000000) ≤ SR 36 σ t ∧ SR 36 σ t ≤ (-42944440609/10000000000) := SR_step 35 hS35 hr36 (by norm_num)
  have hI36 : (6466795319/5000000000) ≤ SI 36 σ t ∧ SI 36 σ t ≤ (7117076773/5000000000) := SI_step 35 hI35 hi36 (by norm_num)
  have hL37 := logb37
  have hp37 : (2643877/16777216) ≤ (((37:ℕ)):ℝ)^(-σ) ∧ (((37:ℕ)):ℝ)^(-σ) ≤ (2681439/16777216) := rpow_mid 37 (by norm_num) rp363 rp364 h1 h2
  have hx37 : (2183051/524288) ≤ t * Real.log (((37:ℕ)):ℝ) ∧ t * Real.log (((37:ℕ)):ℝ) ≤ (2191989/524288) := imul_nn (2183051/524288) (2191989/524288) hT hL37 (by norm_num)
  have hd37 := dtrig _ (8545/2048) (4469/524288) (by norm_num) hx37
  have hc37 : (-1303672449/2500000000) ≤ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ≤ (-5068284093/10000000000) := cos_encl2 _ (8545/2048) (isub (-1303672449/2500000000) (-5068284093/10000000000) (imul_py (-5141580339/10000000000) (-102827871/200000000) pt105.1 hd37.1 (by norm_num)) (imul_nx (-73109457/10000000000) (73109457/10000000000) pt105.2 hd37.2 (by norm_num)) (by norm_num))
  have hs37 : (-8620781211/10000000000) ≤ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ≤ (-8532816563/10000000000) := sin_encl2 _ (8545/2048) (iadd (-8620781211/10000000000) (-8532816563/10000000000) (imul_py (-8576954683/10000000000) (-8576643091/10000000000) pt105.2 hd37.1 (by norm_num)) (imul_nx (-1369579/312500000) (1369579/312500000) pt105.1 hd37.2 (by norm_num)) (by norm_num))
  have hr37 : (-416722077/5000000000) ≤ rr 37 σ t ∧ rr 37 σ t ≤ (-49918591/625000000) := imul_px (-416722077/5000000000) (-49918591/625000000) hp37 hc37 (by norm_num)
  have hi37 : (-1377826867/10000000000) ≤ ii 37 σ t ∧ ii 37 σ t ≤ (-268932789/2000000000) := imul_px (-1377826867/10000000000) (-268932789/2000000000) hp37 hs37 (by norm_num)
  have hS37 : (-11259462287/2500000000) ≤ SR 37 σ t ∧ SR 37 σ t ≤ (-8748627613/2000000000) := SR_step 36 hS36 hr37 (by norm_num)
  have hI37 : (11555763771/10000000000) ≤ SI 37 σ t ∧ SI 37 σ t ≤ (12889489601/10000000000) := SI_step 36 hI36 hi37 (by norm_num)
  have e1 := imul_nx (21358954133/10000000000) (11083533189/5000000000) hM hS37 (by norm_num)
  have e2 := imul_nn (6662620049/5000000000) (14923612179/10000000000) hT hI37 (by norm_num)
  have e3 := icmul (-15418716849/5000000000) (-1846987867/625000000) (((37:ℕ)):ℝ) (by positivity) hr37 (by norm_num)
  have hPR : (3846760533/10000000000) ≤ PRe 37 σ t ∧ PRe 37 σ t ≤ (1507774537/2000000000) := iadd (3846760533/10000000000) (1507774537/2000000000) (iadd (34684194231/10000000000) (37090678557/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-52145384717/10000000000) (-50441306081/10000000000) hT hS37 (by norm_num)
  have f2 := imul_py (-6344045663/10000000000) (-2821231389/5000000000) hM hI37 (by norm_num)
  have f3 := icmul (-50979594079/10000000000) (-9950513193/2000000000) (((37:ℕ)):ℝ) (by positivity) hi37 (by norm_num)
  have hPI : (1624822013/5000000000) ≤ PIm 37 σ t ∧ PIm 37 σ t ≤ (6882333661/10000000000) := isub (1624822013/5000000000) (6882333661/10000000000) (isub (-46502921939/10000000000) (-22048630209/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3846760533/10000000000)^2 ≤ PRe 37 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1624822013/5000000000)^2 ≤ PIm 37 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 37 σ t (65/128) (131/256) (741/640) (2681439/16777216) (3846760533/10000000000) (1624822013/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp37.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx5 (σ t : ℝ) (h1 : (131/256) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (369/320) ≤ t) (h4 : t ≤ (741/640)) : ZC σ t := by
  refine ⟨30, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (369/320) ≤ t ∧ t ≤ (741/640) := ⟨h3, h4⟩
  have hM : (-125/256) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11767313/16777216) := rpow_mid 2 (by norm_num) rp365 rp366 h1 h2
  have hx2 : (837841/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (841519/1048576) := imul_nn (837841/1048576) (841519/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (205/256) (1839/1048576) (by norm_num) hx2
  have hc2 : (1737214833/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (871756401/1250000000) := cos_encl2 _ (205/256) (isub (1737214833/2500000000) (871756401/1250000000) (imul_nn (1740362479/2500000000) (435091289/625000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-1573823/1250000000) (1573823/1250000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (179169541/250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (17978027/25000000) := sin_encl2 _ (205/256) (iadd (179169541/250000000) (17978027/25000000) (imul_nn (7178990699/10000000000) (7179001741/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-12209059/10000000000) (12209059/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4860655617/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4891505447/10000000000) := imul_nn (4860655617/10000000000) (4891505447/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (501309003/1000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (315238641/625000000) := imul_nn (501309003/1000000000) (315238641/625000000) hp2 hs2 (by norm_num)
  have hS2 : (14860655617/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14891505447/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (501309003/1000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (315238641/625000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9562427/16777216) := rpow_mid 3 (by norm_num) rp367 rp368 h1 h2
  have hx3 : (1328375/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1334025/1048576) := imul_nn (1328375/1048576) (1334025/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (325/256) (2825/1048576) (by norm_num) hx3
  have hc3 : (588309351/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2993013353/10000000000) := cos_encl2 _ (325/256) (isub (588309351/2000000000) (2993013353/10000000000) (imul_nn (2967274669/10000000000) (2967285439/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-12863957/5000000000) (12863957/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9541589779/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (597350809/625000000) := sin_encl2 _ (325/256) (iadd (9541589779/10000000000) (597350809/625000000) (imul_nn (298424501/312500000) (9549618691/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-7994253/10000000000) (7994253/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1669398427/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1705913049/10000000000) := imul_nn (1669398427/10000000000) (1705913049/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (5415081349/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5447505479/10000000000) := imul_nn (5415081349/10000000000) (5447505479/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (4132513511/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (32416833/19531250) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (10428171379/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2098264747/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8253433/16777216) := rpow_mid 4 (by norm_num) rp369 rp370 h1 h2
  have hx4 : (838111/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (841761/524288) := imul_nn (838111/524288) (841761/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3281/2048) (1825/524288) (by norm_num) hx4
  have hc4 : (-21705361/625000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-55539931/2000000000) := cos_encl2 _ (3281/2048) (isub (-21705361/625000000) (-55539931/2000000000) (imul_py (-312493663/10000000000) (-39061471/1250000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-34792113/10000000000) (34792113/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4996983937/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2499050989/2500000000) := sin_encl2 _ (3281/2048) (iadd (4996983937/5000000000) (2499050989/2500000000) (imul_nn (9995055637/10000000000) (9995116193/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_nx (-1087763/10000000000) (1087763/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-170844787/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-135874521/10000000000) := imul_px (-170844787/10000000000) (-135874521/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1222476857/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (983512397/2000000000) := imul_nn (1222476857/2500000000) (983512397/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (16359209257/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (658461759/400000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (15318078807/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (385222143/250000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7362817/16777216) := rpow_mid 5 (by norm_num) rp371 rp372 h1 h2
  have hx5 : (973017/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (977191/524288) := imul_nn (973017/524288) (977191/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3809/2048) (2087/524288) (by norm_num) hx5
  have hc5 : (-2888734967/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2812402759/10000000000) := cos_encl2 _ (3809/2048) (isub (-2888734967/10000000000) (-2812402759/10000000000) (imul_py (-712645039/2500000000) (-285055757/1000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-38154811/10000000000) (38154811/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9573679583/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9596449773/10000000000) := sin_encl2 _ (3809/2048) (iadd (9573679583/10000000000) (9596449773/10000000000) (imul_nn (9585026707/10000000000) (9585102649/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-2836781/2500000000) (2836781/2500000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-316936179/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-613254823/5000000000) := imul_px (-316936179/2500000000) (-613254823/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (4175152483/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1052869909/2500000000) := imul_nn (4175152483/10000000000) (1052869909/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (15091464541/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (15235034329/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1949323129/1000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (4905091339/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1676739/4194304) := rpow_mid 6 (by norm_num) rp373 rp374 h1 h2
  have hx6 : (1083233/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1087647/524288) := imul_nn (1083233/524288) (1087647/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (265/128) (2207/524288) (by norm_num) hx6
  have hc6 : (-2413480303/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-950602929/2000000000) := cos_encl2 _ (265/128) (isub (-2413480303/5000000000) (-950602929/2000000000) (imul_py (-2395004423/5000000000) (-957993281/2000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-461897/125000000) (461897/125000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4378951387/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (2199576953/2500000000) := sin_encl2 _ (265/128) (iadd (4378951387/5000000000) (2199576953/2500000000) (imul_nn (1755613281/2000000000) (8778144181/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-20163631/10000000000) (20163631/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-192965343/1000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1886838663/10000000000) := imul_px (-192965343/1000000000) (-1886838663/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (1738344061/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (703452389/2000000000) := imul_nn (1738344061/5000000000) (703452389/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (13161811111/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (6674097833/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (5742479853/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (23137627301/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1549557/4194304) := rpow_mid 7 (by norm_num) rp375 rp376 h1 h2
  have hx7 : (588219/262144) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (590661/262144) := imul_nn (588219/262144) (590661/262144) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4605/2048) (1221/262144) (by norm_num) hx7
  have hc7 : (-252264617/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-6233980429/10000000000) := cos_encl2 _ (4605/2048) (isub (-252264617/400000000) (-6233980429/10000000000) (imul_py (-195947873/312500000) (-3135131959/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-36283489/10000000000) (36283489/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (7760635269/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (781913099/1000000000) := sin_encl2 _ (4605/2048) (iadd (7760635269/10000000000) (781913099/1000000000) (imul_nn (7789840879/10000000000) (389496269/500000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-2920561/1000000000) (2920561/1000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-2329936047/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-2285659849/10000000000) := imul_px (-2329936047/10000000000) (-2285659849/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1422700363/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (722181151/2500000000) := imul_nn (1422700363/5000000000) (722181151/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (1353984383/1250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (11062535817/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (12907660069/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (5205270381/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2894423/8388608) := rpow_mid 8 (by norm_num) rp377 rp378 h1 h2
  have hx8 : (1257167/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1262385/524288) := imul_nn (1257167/524288) (1262385/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4921/2048) (2609/524288) (by norm_num) hx8
  have hc8 : (-3713272861/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1471887303/2000000000) := cos_encl2 _ (4921/2048) (isub (-3713272861/5000000000) (-1471887303/2000000000) (imul_py (-924129611/1250000000) (-7392945349/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-16754417/5000000000) (16754417/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (6696848383/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (6770511293/10000000000) := sin_encl2 _ (4921/2048) (iadd (6696848383/10000000000) (6770511293/10000000000) (imul_nn (134672763/200000000) (3366860763/5000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-36789767/10000000000) (36789767/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2562471003/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2518770579/10000000000) := imul_px (-2562471003/10000000000) (-2518770579/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (1145999741/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2336111499/10000000000) := imul_nn (1145999741/5000000000) (2336111499/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (8269404061/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (4271882619/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1405365981/500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (7090615851/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5450249/16777216) := rpow_mid 9 (by norm_num) rp379 rp380 h1 h2
  have hx9 : (1328375/524288) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1334025/524288) := imul_nn (1328375/524288) (1334025/524288) hT hL9 (by norm_num)
  have hd9 := dtrig _ (325/128) (2825/524288) (by norm_num) hx9
  have hc9 : (-8269580251/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4104193497/5000000000) := cos_encl2 _ (325/128) (isub (-8269580251/10000000000) (-4104193497/5000000000) (imul_py (-329561737/400000000) (-411946191/500000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-15268413/5000000000) (15268413/5000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (2811406259/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (2855841503/5000000000) := sin_encl2 _ (325/128) (iadd (2811406259/5000000000) (2855841503/5000000000) (imul_nn (2833603313/5000000000) (2833644449/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-11098527/2500000000) (11098527/2500000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2686457127/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2643786281/10000000000) := imul_px (-2686457127/10000000000) (-2643786281/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (45275383/250000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (185549823/1000000000) := imul_nn (45275383/250000000) (185549823/1000000000) hp9 hs9 (by norm_num)
  have hS9 : (2791473467/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (5899978957/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (1495916747/500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (15108980817/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1291045/4194304) := rpow_mid 10 (by norm_num) rp381 rp382 h1 h2
  have hx10 : (2784145/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2795631/1048576) := imul_nn (2784145/1048576) (2795631/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5449/2048) (5743/1048576) (by norm_num) hx10
  have hc10 : (-4445452241/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-1105012071/1250000000) := cos_encl2 _ (5449/2048) (isub (-4445452241/5000000000) (-1105012071/1250000000) (imul_py (-8865567011/10000000000) (-8865434039/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-25337471/10000000000) (25337471/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (2288786903/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2337377879/5000000000) := sin_encl2 _ (5449/2048) (iadd (2288786903/5000000000) (2337377879/5000000000) (imul_nn (578266261/1250000000) (1156549869/2500000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-24278141/5000000000) (24278141/5000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-684175359/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-1348347389/5000000000) := imul_px (-684175359/2500000000) (-1348347389/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (279280193/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1438932431/10000000000) := imul_nn (279280193/2000000000) (1438932431/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (1423122749/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3203284179/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (6262947181/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (6331378813/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (1229589/4194304) := rpow_mid 11 (by norm_num) rp383 rp384 h1 h2
  have hx11 : (362375/131072) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (363897/131072) := imul_nn (362375/131072) (363897/131072) hT hL11 (by norm_num)
  have hd11 := dtrig _ (2837/1024) (761/131072) (by norm_num) hx11
  have hc11 : (-934039901/1000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-185962679/200000000) := cos_encl2 _ (2837/1024) (isub (-934039901/1000000000) (-185962679/200000000) (imul_py (-4659672509/5000000000) (-4659593971/5000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-2631749/1250000000) (2631749/1250000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (893024377/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (3680374291/10000000000) := sin_encl2 _ (2837/1024) (iadd (893024377/2500000000) (3680374291/10000000000) (imul_nn (3626205339/10000000000) (181313323/500000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-54107831/10000000000) (54107831/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2738202067/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1350198083/5000000000) := imul_px (-2738202067/10000000000) (-1350198083/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (259355223/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (53946349/500000000) := imul_nn (259355223/2500000000) (53946349/500000000) hp11 hs11 (by norm_num)
  have hS11 : (108043431/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (502888013/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (32352156797/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (6547164209/2000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (588021/2097152) := rpow_mid 12 (by norm_num) rp385 rp386 h1 h2
  have hx12 : (751077/262144) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (754203/262144) := imul_nn (751077/262144) (754203/262144) hT hL12 (by norm_num)
  have hd12 := dtrig _ (735/256) (1563/262144) (by norm_num) hx12
  have hc12 : (-9652309219/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9620273557/10000000000) := cos_encl2 _ (735/256) (isub (-9652309219/10000000000) (-9620273557/10000000000) (imul_py (-1204547129/1250000000) (-602262859/625000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-15932187/10000000000) (15932187/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (1307309581/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1364788993/5000000000) := sin_encl2 _ (735/256) (iadd (1307309581/5000000000) (1364788993/5000000000) (imul_nn (106882993/400000000) (2672122323/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-57455663/10000000000) (57455663/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2706413517/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1335685851/5000000000) := imul_px (-2706413517/10000000000) (-1335685851/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (181507823/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (765347089/10000000000) := imul_nn (181507823/2500000000) (765347089/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-1299185043/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-2168483689/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (33078188089/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (16750584067/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4515381/16777216) := rpow_mid 13 (by norm_num) rp387 rp388 h1 h2
  have hx13 : (775345/262144) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (778575/262144) := imul_nn (775345/262144) (778575/262144) hT hL13 (by norm_num)
  have hd13 := dtrig _ (3035/1024) (1615/262144) (by norm_num) hx13
  have hc13 : (-2463343803/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-983140513/1000000000) := cos_encl2 _ (3035/1024) (isub (-2463343803/2500000000) (-983140513/1000000000) (imul_py (-2460620891/2500000000) (-4921148389/5000000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-85091/78125000) (85091/78125000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (1707242769/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (1828550209/10000000000) := sin_encl2 _ (3035/1024) (iadd (1707242769/10000000000) (1828550209/10000000000) (imul_nn (1767879713/10000000000) (353582653/2000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-3789809/625000000) (3789809/625000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-53038291/200000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2619619969/10000000000) := imul_px (-53038291/200000000) (-2619619969/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (454902141/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (246065881/5000000000) := imul_nn (454902141/10000000000) (246065881/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1312571159/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-2394051829/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (3353309023/1000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (4249162487/1250000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4347353/16777216) := rpow_mid 14 (by norm_num) rp389 rp390 h1 h2
  have hx14 : (398865/131072) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (400495/131072) := imul_nn (398865/131072) (400495/131072) hT hL14 (by norm_num)
  have hd14 := dtrig _ (6245/2048) (815/131072) (by norm_num) hx14
  have hc14 : (-9963185231/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9951533621/10000000000) := cos_encl2 _ (6245/2048) (isub (-9963185231/10000000000) (-9951533621/10000000000) (imul_py (-9957455673/10000000000) (-9957263179/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_px (-2864779/5000000000) (2864779/5000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (17190413/200000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (983368519/10000000000) := sin_encl2 _ (6245/2048) (iadd (17190413/200000000) (983368519/10000000000) (imul_nn (921435677/10000000000) (230363373/2500000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-61915027/10000000000) (61915027/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-2581684781/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-159513543/625000000) := imul_px (-2581684781/10000000000) (-159513543/625000000) hp14 hc14 (by norm_num)
  have hi14 : (220436671/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (127406421/5000000000) := imul_nn (220436671/10000000000) (127406421/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-7831969417/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-3670160173/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (33753526901/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (17124056369/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1049137/4194304) := rpow_mid 15 (by norm_num) rp391 rp392 h1 h2
  have hx15 : (3274071/1048576) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (3287721/1048576) := imul_nn (3274071/1048576) (3287721/1048576) hT hL15 (by norm_num)
  have hd15 := dtrig _ (801/256) (6825/1048576) (by norm_num) hx15
  have hc15 : (-10000021001/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-2499539441/2500000000) := cos_encl2 _ (801/256) (isub (-10000021001/10000000000) (-2499539441/2500000000) (imul_py (-9999195287/10000000000) (-4999491739/5000000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-412857/5000000000) (412857/5000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (61774909/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (47985917/2500000000) := sin_encl2 _ (801/256) (iadd (61774909/10000000000) (47985917/2500000000) (imul_nn (15857243/1250000000) (126860633/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_nx (-13016607/2000000000) (13016607/2000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-1250671391/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-618639593/2500000000) := imul_px (-1250671391/5000000000) (-618639593/2500000000) hp15 hc15 (by norm_num)
  have hi15 : (7644689/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (48011591/10000000000) := imul_nn (7644689/5000000000) (48011591/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (-10333312199/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-4907439359/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (33768816279/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (34296124329/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2030109/8388608) := rpow_mid 16 (by norm_num) rp393 rp394 h1 h2
  have hx16 : (1676195/524288) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (1683037/524288) := imul_nn (1676195/524288) (1683037/524288) hT hL16 (by norm_num)
  have hd16 := dtrig _ (6561/2048) (3421/524288) (by norm_num) hx16
  have hc16 : (-199696353/200000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-9976516623/10000000000) := cos_encl2 _ (6561/2048) (isub (-199696353/200000000) (-9976516623/10000000000) (imul_py (-9980773373/10000000000) (-99805609/100000000) pt42.1 hd16.1 (by norm_num)) (imul_nx (-4044277/10000000000) (4044277/10000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-684933687/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-110934121/2000000000) := sin_encl2 _ (6561/2048) (iadd (-684933687/10000000000) (-110934121/2000000000) (imul_py (-77476093/1250000000) (-154948887/2500000000) pt42.2 hd16.1 (by norm_num)) (imul_nx (-65124943/10000000000) (65124943/10000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-2416404269/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-2388384911/10000000000) := imul_px (-2416404269/10000000000) (-2388384911/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (-165759331/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-66394261/5000000000) := imul_px (-165759331/10000000000) (-66394261/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (-3187429117/2500000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-12203263629/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (8400764237/2500000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (34163335807/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3892865/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3936193/16777216) := rpow_mid 17 (by norm_num) rp395 rp396 h1 h2
  have hx17 : (3425749/1048576) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (3440171/1048576) := imul_nn (3425749/1048576) (3440171/1048576) hT hL17 (by norm_num)
  have hd17 := dtrig _ (6705/2048) (7211/1048576) (by norm_num) hx17
  have hc17 : (-4960820681/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-618953693/625000000) := cos_encl2 _ (6705/2048) (isub (-4960820681/5000000000) (-618953693/625000000) (imul_py (-9912567423/10000000000) (-9912333027/10000000000) pt45.1 hd17.1 (by norm_num)) (imul_nx (-9073939/10000000000) (9073939/10000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-346910117/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-625636447/5000000000) := sin_encl2 _ (6705/2048) (iadd (-346910117/2500000000) (-625636447/5000000000) (imul_py (-659736141/5000000000) (-32986027/250000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-34084093/5000000000) (34084093/5000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-1163884857/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-1148940643/5000000000) := imul_px (-1163884857/5000000000) (-1148940643/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (-81390451/2500000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-290336397/10000000000) := imul_px (-81390451/2500000000) (-290336397/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (-7538743091/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-2900228983/2000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (4159686893/1250000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3387299941/1000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (118119/524288) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3822731/16777216) := rpow_mid 18 (by norm_num) rp397 rp398 h1 h2
  have hx18 : (3494861/1048576) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (3509299/1048576) := imul_nn (3494861/1048576) (3509299/1048576) hT hL18 (by norm_num)
  have hd18 := dtrig _ (855/256) (7219/1048576) (by norm_num) hx18
  have hc18 : (-4908842419/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-1223791683/1250000000) := cos_encl2 _ (855/256) (isub (-4908842419/5000000000) (-1223791683/1250000000) (imul_py (-2451031331/2500000000) (-4901946489/5000000000) pt48.1 hd18.1 (by norm_num)) (imul_nx (-6779757/5000000000) (6779757/5000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-407409419/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-951002973/5000000000) := sin_encl2 _ (855/256) (iadd (-407409419/2000000000) (-951002973/5000000000) (imul_py (-1969549859/10000000000) (-984751591/5000000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-16874309/2500000000) (16874309/2500000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-279623033/1250000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-441140899/2000000000) := imul_px (-279623033/1250000000) (-441140899/2000000000) hp18 hc18 (by norm_num)
  have hi18 : (-464146321/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-214255371/5000000000) := imul_px (-464146321/10000000000) (-214255371/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (-8657235223/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-1670684941/1000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (32813348823/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (8361122167/2500000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (229743/1048576) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (232401/1048576) := rpow_mid 19 (by norm_num) rp399 rp400 h1 h2
  have hx19 : (890059/262144) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (893749/262144) := imul_nn (890059/262144) (893749/262144) hT hL19 (by norm_num)
  have hd19 := dtrig _ (871/256) (1845/262144) (by norm_num) hx19
  have hc19 : (-9680110843/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4821791059/5000000000) := cos_encl2 _ (871/256) (isub (-9680110843/10000000000) (-4821791059/5000000000) (imul_py (-9661966133/10000000000) (-2415431707/2500000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-1814471/1000000000) (1814471/1000000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-2646065357/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2509997417/10000000000) := sin_encl2 _ (871/256) (iadd (-2646065357/10000000000) (-2509997417/10000000000) (imul_py (-1289031657/5000000000) (-128899973/500000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-68002043/10000000000) (68002043/10000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-2145450059/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-2112908827/10000000000) := imul_px (-2145450059/10000000000) (-2112908827/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-293230169/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-54994043/1000000000) := imul_px (-293230169/5000000000) (-54994043/1000000000) hp19 hs19 (by norm_num)
  have hS19 : (-3891984101/2000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-18819758237/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (6445377697/2000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (16447274119/5000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (1789971/8388608) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1811043/8388608) := rpow_mid 20 (by norm_num) rp401 rp402 h1 h2
  have hx20 : (1811077/524288) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (1818491/524288) := imul_nn (1811077/524288) (1818491/524288) hT hL20 (by norm_num)
  have hd20 := dtrig _ (7089/2048) (3707/524288) (by norm_num) hx20
  have hc20 : (-9515109333/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-9470411327/10000000000) := cos_encl2 _ (7089/2048) (isub (-9515109333/10000000000) (-9470411327/10000000000) (imul_py (-4746439487/5000000000) (-4746320843/5000000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-22230359/10000000000) (22230359/10000000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-1605600673/5000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-1538441583/5000000000) := sin_encl2 _ (7089/2048) (iadd (-1605600673/5000000000) (-1538441583/5000000000) (imul_py (-196505097/625000000) (-39300037/125000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-33559897/5000000000) (33559897/5000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-2054246921/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-101040373/500000000) := imul_px (-2054246921/10000000000) (-101040373/500000000) hp20 hc20 (by norm_num)
  have hi20 : (-173319093/2500000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-656548933/10000000000) := imul_px (-173319093/2500000000) (-656548933/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-10757083713/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-20840565697/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (31533612113/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (6447599861/2000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3491003/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1766387/8388608) := rpow_mid 21 (by norm_num) rp403 rp404 h1 h2
  have hx21 : (3681251/1048576) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (3696669/1048576) := imul_nn (3681251/1048576) (3696669/1048576) hT hL21 (by norm_num)
  have hd21 := dtrig _ (7205/2048) (7709/1048576) (by norm_num) hx21
  have hc21 : (-1865339371/2000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-185447763/200000000) := cos_encl2 _ (7205/2048) (isub (-1865339371/2000000000) (-185447763/200000000) (imul_py (-1859933633/2000000000) (-232485421/250000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-2702869/1000000000) (2702869/1000000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-3744804691/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-901991333/2500000000) := sin_encl2 _ (7205/2048) (iadd (-3744804691/10000000000) (-901991333/2500000000) (imul_py (-367643469/1000000000) (-3676335333/10000000000) pt57.2 hd21.1 (by norm_num)) (imul_nx (-68370001/10000000000) (68370001/10000000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-981960063/5000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-482349617/2500000000) := imul_px (-981960063/5000000000) (-482349617/2500000000) hp21 hc21 (by norm_num)
  have hi21 : (-197135637/2500000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-750745403/10000000000) := imul_px (-197135637/2500000000) (-750745403/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-183422559/78125000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-4553992833/2000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (6149013913/2000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (15743626951/5000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3408261/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (862417/4194304) := rpow_mid 22 (by norm_num) rp405 rp406 h1 h2
  have hx22 : (934375/262144) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (938265/262144) := imul_nn (934375/262144) (938265/262144) hT hL22 (by norm_num)
  have hd22 := dtrig _ (7315/2048) (1945/262144) (by norm_num) hx22
  have hc22 : (-9119829967/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-1811538941/2000000000) := cos_encl2 _ (7315/2048) (isub (-9119829967/10000000000) (-1811538941/2000000000) (imul_py (-9088887423/10000000000) (-9088637249/10000000000) pt60.1 hd22.1 (by norm_num)) (imul_nx (-1933909/625000000) (1933909/625000000) pt60.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-1059455627/2500000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-1025709037/2500000000) := sin_encl2 _ (7315/2048) (iadd (-1059455627/2500000000) (-1025709037/2500000000) (imul_py (-1042596681/2500000000) (-1042567983/2500000000) pt60.2 hd22.1 (by norm_num)) (imul_nx (-8429473/1250000000) (8429473/1250000000) pt60.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-1875185109/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-7360217/40000000) := imul_px (-1875185109/10000000000) (-7360217/40000000) hp22 hc22 (by norm_num)
  have hi22 : (-108920639/1250000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-833483721/10000000000) := imul_px (-108920639/1250000000) (-833483721/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-25353272661/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-4922003683/2000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (29873704453/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (30653770181/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3331031/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (3372085/16777216) := rpow_mid 23 (by norm_num) rp407 rp408 h1 h2
  have hx23 : (236953/65536) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (237927/65536) := imul_nn (236953/65536) (237927/65536) hT hL23 (by norm_num)
  have hd23 := dtrig _ (1855/512) (487/65536) (by norm_num) hx23
  have hc23 : (-4448817663/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-4414284539/5000000000) := cos_encl2 _ (1855/512) (isub (-4448817663/5000000000) (-4414284539/5000000000) (imul_py (-110790307/125000000) (-2215744961/2500000000) pt63.1 hd23.1 (by norm_num)) (imul_nx (-17205383/5000000000) (17205383/5000000000) pt63.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-469654863/1000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-4564694993/10000000000) := sin_encl2 _ (1855/512) (iadd (-469654863/1000000000) (-4564694993/10000000000) (imul_py (-4630685739/10000000000) (-1157639471/2500000000) pt63.2 hd23.1 (by norm_num)) (imul_nx (-65862891/10000000000) (65862891/10000000000) pt63.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-447088221/2500000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-109554221/625000000) := imul_px (-447088221/2500000000) (-109554221/625000000) hp23 hc23 (by norm_num)
  have hi23 : (-943968367/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-906296999/10000000000) := imul_px (-943968367/10000000000) (-906296999/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (-5428325109/2000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-26362885951/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (14464868043/5000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (14873736591/5000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (407341/2097152) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (206215/1048576) := rpow_mid 24 (by norm_num) rp409 rp410 h1 h2
  have hx24 : (3842709/1048576) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (3858795/1048576) := imul_nn (3842709/1048576) (3858795/1048576) hT hL24 (by norm_num)
  have hd24 := dtrig _ (7521/2048) (8043/1048576) (by norm_num) hx24
  have hc24 : (-2165749949/2500000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (-8585091229/10000000000) := cos_encl2 _ (7521/2048) (isub (-2165749949/2500000000) (-8585091229/10000000000) (imul_py (-2156043091/2500000000) (-8623918661/10000000000) pt66.1 hd24.1 (by norm_num)) (imul_nx (-4853429/1250000000) (4853429/1250000000) pt66.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24 : (-1025626363/2000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (-2497840577/5000000000) := sin_encl2 _ (7521/2048) (iadd (-1025626363/2000000000) (-2497840577/5000000000) (imul_py (-5061980941/10000000000) (-1265458007/2500000000) pt66.2 hd24.1 (by norm_num)) (imul_nx (-33075437/5000000000) (33075437/5000000000) pt66.1 hd24.2 (by norm_num)) (by norm_num))
  have hr24 : (-851841213/5000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (-1667527983/10000000000) := imul_px (-851841213/5000000000) (-1667527983/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (-1008508399/10000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (-970337751/10000000000) := imul_px (-1008508399/10000000000) (-970337751/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (-28845307971/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (-14015206967/5000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (27921227687/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (28777135431/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (3190853/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (6311/32768) := rpow_mid 25 (by norm_num) rp411 rp412 h1 h2
  have hx25 : (3891917/1048576) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (3907891/1048576) := imul_nn (3891917/1048576) (3907891/1048576) hT hL25 (by norm_num)
  have hd25 := dtrig _ (7617/2048) (7987/1048576) (by norm_num) hx25
  have hc25 : (-336763947/400000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (-2083917489/2500000000) := cos_encl2 _ (7617/2048) (isub (-336763947/400000000) (-2083917489/2500000000) (imul_py (-8377505829/10000000000) (-4188631401/5000000000) pt69.1 hd25.1 (by norm_num)) (imul_nx (-20796423/5000000000) (20796423/5000000000) pt69.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25 : (-1381085547/2500000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (-539656091/1000000000) := sin_encl2 _ (7617/2048) (iadd (-1381085547/2500000000) (-539656091/1000000000) (imul_py (-5460530753/10000000000) (-1092074469/2000000000) pt69.2 hd25.1 (by norm_num)) (imul_nx (-12762287/2000000000) (12762287/2000000000) pt69.1 hd25.2 (by norm_num)) (by norm_num))
  have hr25 : (-405372099/2500000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (-1585358231/10000000000) := imul_px (-405372099/2500000000) (-1585358231/10000000000) hp25 hc25 (by norm_num)
  have hi25 : (-212793723/2000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (-513185041/5000000000) := imul_px (-212793723/2000000000) (-513185041/5000000000) hp25 hs25 (by norm_num)
  have hS25 : (-30466796367/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (-5923154433/2000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (419644673/156250000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (27750765349/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (3126971/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (791757/4194304) := rpow_mid 26 (by norm_num) rp413 rp414 h1 h2
  have hx26 : (984873/262144) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (988887/262144) := imul_nn (984873/262144) (988887/262144) hT hL26 (by norm_num)
  have hd26 := dtrig _ (3855/1024) (2007/262144) (by norm_num) hx26
  have hc26 : (-8165666237/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-4038039293/5000000000) := cos_encl2 _ (3855/1024) (isub (-8165666237/10000000000) (-4038039293/5000000000) (imul_py (-8120991417/10000000000) (-4060376703/5000000000) pt72.1 hd26.1 (by norm_num)) (imul_nx (-2233741/500000000) (2233741/500000000) pt72.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26 : (-1474342477/2500000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (-1154569737/2000000000) := sin_encl2 _ (3855/1024) (iadd (-1474342477/2500000000) (-1154569737/2000000000) (imul_py (-2917597403/5000000000) (-5835023787/10000000000) pt72.2 hd26.1 (by norm_num)) (imul_nx (-31087551/5000000000) (31087551/5000000000) pt72.1 hd26.2 (by norm_num)) (by norm_num))
  have hr26 : (-770714689/5000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-376308911/2500000000) := imul_px (-770714689/5000000000) (-376308911/2500000000) hp26 hc26 (by norm_num)
  have hi26 : (-222648807/2000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (-537977529/5000000000) := imul_px (-222648807/2000000000) (-537977529/5000000000) hp26 hs26 (by norm_num)
  have hS26 : (-6401645149/2000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (-31121007809/10000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (25744015037/10000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (26674810291/10000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (3066709/16777216) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (3106451/16777216) := rpow_mid 27 (by norm_num) rp415 rp416 h1 h2
  have hx27 : (1992425/524288) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (2000663/524288) := imul_nn (1992425/524288) (2000663/524288) hT hL27 (by norm_num)
  have hd27 := dtrig _ (7799/2048) (4119/524288) (by norm_num) hx27
  have hc27 : (-7908395801/10000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-7811009407/10000000000) := cos_encl2 _ (7799/2048) (isub (-7908395801/10000000000) (-7811009407/10000000000) (imul_py (-7859823887/10000000000) (-7859581321/10000000000) pt75.1 hd27.1 (by norm_num)) (imul_nx (-24285957/5000000000) (24285957/5000000000) pt75.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27 : (-780529817/1250000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (-6120548381/10000000000) := sin_encl2 _ (7799/2048) (iadd (-780529817/1250000000) (-6120548381/10000000000) (imul_py (-6182488859/10000000000) (-3091149029/5000000000) pt75.2 hd27.1 (by norm_num)) (imul_nx (-61749677/10000000000) (61749677/10000000000) pt75.1 hd27.2 (by norm_num)) (by norm_num))
  have hr27 : (-732154967/5000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-285555039/2000000000) := imul_px (-732154967/5000000000) (-285555039/2000000000) hp27 hc27 (by norm_num)
  have hi27 : (-1156176391/10000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (-559387827/5000000000) := imul_px (-1156176391/10000000000) (-559387827/5000000000) hp27 hs27 (by norm_num)
  have hS27 : (-33472535679/10000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (-8137195751/2500000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (12293919323/5000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (25556034637/10000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (1504869/8388608) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (3049175/16777216) := rpow_mid 28 (by norm_num) rp417 rp418 h1 h2
  have hx28 : (2014381/524288) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (2022739/524288) := imul_nn (2014381/524288) (2022739/524288) hT hL28 (by norm_num)
  have hd28 := dtrig _ (7885/2048) (4179/524288) (by norm_num) hx28
  have hc28 : (-119456581/156250000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-7541247957/10000000000) := cos_encl2 _ (7885/2048) (isub (-119456581/156250000) (-7541247957/10000000000) (imul_py (-379667759/500000000) (-7593113961/10000000000) pt78.1 hd28.1 (by norm_num)) (imul_nx (-12966501/2500000000) (12966501/2500000000) pt78.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28 : (-1641879533/2500000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (-6446261041/10000000000) := sin_encl2 _ (7885/2048) (iadd (-1641879533/2500000000) (-6446261041/10000000000) (imul_py (-6506992941/10000000000) (-813348279/1250000000) pt78.2 hd28.1 (by norm_num)) (imul_nx (-60525191/10000000000) (60525191/10000000000) pt78.1 hd28.2 (by norm_num)) (by norm_num))
  have hr28 : (-1389480669/10000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-1352857383/10000000000) := imul_px (-1389480669/10000000000) (-1352857383/10000000000) hp28 hc28 (by norm_num)
  have hi28 : (-37300423/312500000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (-1156422901/10000000000) := imul_px (-37300423/312500000) (-1156422901/10000000000) hp28 hs28 (by norm_num)
  have hS28 : (-8715504087/2500000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (-33901640387/10000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (2339422511/1000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (3049951467/1250000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (2955769/16777216) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (1497455/8388608) := rpow_mid 29 (by norm_num) rp419 rp420 h1 h2
  have hx29 : (4071151/1048576) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (4088081/1048576) := imul_nn (4071151/1048576) (4088081/1048576) hT hL29 (by norm_num)
  have hd29 := dtrig _ (249/64) (8465/1048576) (by norm_num) hx29
  have hc29 : (-3689225839/5000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-7268272011/10000000000) := cos_encl2 _ (249/64) (isub (-3689225839/5000000000) (-7268272011/10000000000) (imul_py (-1464696233/2000000000) (-1830810631/2500000000) pt81.1 hd29.1 (by norm_num)) (imul_nx (-54970513/10000000000) (54970513/10000000000) pt81.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29 : (-1373685117/2000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (-6749960923/10000000000) := sin_encl2 _ (249/64) (iadd (-1373685117/2000000000) (-6749960923/10000000000) (imul_py (-6809304197/10000000000) (-6809082311/10000000000) pt81.2 hd29.1 (by norm_num)) (imul_nx (-14780347/2500000000) (14780347/2500000000) pt81.1 hd29.2 (by norm_num)) (by norm_num))
  have hr29 : (-1317131443/10000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-1280506437/10000000000) := imul_px (-1317131443/10000000000) (-1280506437/10000000000) hp29 hc29 (by norm_num)
  have hi29 : (-1226086407/10000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (-594595827/5000000000) := imul_px (-1226086407/10000000000) (-594595827/5000000000) hp29 hs29 (by norm_num)
  have hS29 : (-36179147791/10000000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (-4397768353/1250000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (22168138703/10000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (11605210041/5000000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (1452275/8388608) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (1471701/8388608) := rpow_mid 30 (by norm_num) rp421 rp422 h1 h2
  have hx30 : (4112521/1048576) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (4129655/1048576) := imul_nn (4112521/1048576) (4129655/1048576) hT hL30 (by norm_num)
  have hd30 := dtrig _ (8049/2048) (8567/1048576) (by norm_num) hx30
  have hc30 : (-1776616531/2500000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-6990320403/10000000000) := cos_encl2 _ (8049/2048) (isub (-1776616531/2500000000) (-6990320403/10000000000) (imul_py (-881063861/1250000000) (-7048275639/10000000000) pt84.1 hd30.1 (by norm_num)) (imul_nx (-14488809/2500000000) (14488809/2500000000) pt84.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30 : (-1787785061/2500000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-351786451/500000000) := sin_encl2 _ (8049/2048) (iadd (-1787785061/2500000000) (-351786451/500000000) (imul_py (-443347063/625000000) (-221666133/312500000) pt84.2 hd30.1 (by norm_num)) (imul_nx (-14396809/2500000000) (14396809/2500000000) pt84.1 hd30.2 (by norm_num)) (by norm_num))
  have hr30 : (-623380739/5000000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-1210196919/10000000000) := imul_px (-623380739/5000000000) (-1210196919/10000000000) hp30 hc30 (by norm_num)
  have hi30 : (-313649781/2500000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-1218058271/10000000000) := imul_px (-313649781/2500000000) (-1218058271/10000000000) hp30 hs30 (by norm_num)
  have hS30 : (-37425909269/10000000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-36392343743/10000000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (20913539579/10000000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (21992361811/10000000000) := SI_step 29 hI29 hi30 (by norm_num)
  have e1 := imul_nx (35255083/20000000) (18274369761/10000000000) hM hS30 (by norm_num)
  have e2 := imul_nn (24115925327/10000000000) (2546303141/1000000000) hT hI30 (by norm_num)
  have e3 := icmul (-1870142217/500000000) (-3630590757/1000000000) (((30:ℕ)):ℝ) (by positivity) hr30 (by norm_num)
  have hPR : (4340622487/10000000000) ≤ PRe 30 σ t ∧ PRe 30 σ t ≤ (7431493601/10000000000) := iadd (4340622487/10000000000) (7431493601/10000000000) (iadd (41743466827/10000000000) (43737401171/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-5416523197/1250000000) (-20982460689/5000000000) hT hS30 (by norm_num)
  have f2 := imul_py (-2684614479/2500000000) (-10129995733/10000000000) hM hI30 (by norm_num)
  have f3 := icmul (-940949343/250000000) (-3654174813/1000000000) (((30:ℕ)):ℝ) (by positivity) hi30 (by norm_num)
  have hPI : (3339558287/10000000000) ≤ PIm 30 σ t ∧ PIm 30 σ t ≤ (3205755129/5000000000) := isub (3339558287/10000000000) (3205755129/5000000000) (isub (-33202189843/10000000000) (-15613231731/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (4340622487/10000000000)^2 ≤ PRe 30 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3339558287/10000000000)^2 ≤ PIm 30 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 30 σ t (131/256) (33/64) (741/640) (1471701/8388608) (4340622487/10000000000) (3339558287/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp30.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx6 (σ t : ℝ) (h1 : (65/128) ≤ σ) (h2 : σ ≤ (131/256)) (h3 : (741/640) ≤ t) (h4 : t ≤ (93/80)) : ZC σ t := by
  refine ⟨38, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (741/640) ≤ t ∧ t ≤ (93/80) := ⟨h3, h4⟩
  have hM : (-63/128) ≤ σ - 1 ∧ σ - 1 ≤ (-125/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2941827/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11799217/16777216) := rpow_mid 2 (by norm_num) rp293 rp294 h1 h2
  have hx2 : (420759/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (422505/524288) := imul_nn (420759/524288) (422505/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1647/2048) (873/524288) (by norm_num) hx2
  have hc2 : (692487937/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (347443791/500000000) := cos_encl2 _ (1647/2048) (isub (692487937/1000000000) (347443791/500000000) (imul_nn (3468436393/5000000000) (1734220601/2500000000) pt242.1 hd2.1 (by norm_num)) (imul_px (-1499177/1250000000) (1499177/1250000000) pt242.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3595596559/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (288572181/400000000) := sin_encl2 _ (1647/2048) (iadd (3595596559/5000000000) (288572181/400000000) (imul_nn (1800685957/2500000000) (1440550763/2000000000) pt242.2 hd2.1 (by norm_num)) (imul_px (-1155071/1000000000) (1155071/1000000000) pt242.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2428507459/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4887061937/10000000000) := imul_nn (2428507459/5000000000) (4887061937/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (504380371/1000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1268433699/2500000000) := imul_nn (504380371/1000000000) (1268433699/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (7428507459/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14887061937/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (504380371/1000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1268433699/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4781211/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (300111/524288) := rpow_mid 3 (by norm_num) rp295 rp296 h1 h2
  have hx3 : (1333465/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1339175/1048576) := imul_nn (1333465/1048576) (1339175/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1305/1024) (2855/1048576) (by norm_num) hx3
  have hc3 : (2894570157/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (736665381/2500000000) := cos_encl2 _ (1305/1024) (isub (2894570157/10000000000) (736665381/2500000000) (imul_nn (2920610427/10000000000) (1460310627/5000000000) pt243.1 hd3.1 (by norm_num)) (imul_px (-2604027/1000000000) (2604027/1000000000) pt243.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4778002973/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (598246599/625000000) := sin_encl2 _ (1305/1024) (iadd (4778002973/5000000000) (598246599/625000000) (imul_nn (9563958039/10000000000) (9563993491/10000000000) pt243.2 hd3.1 (by norm_num)) (imul_px (-7952093/10000000000) (7952093/10000000000) pt243.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1649803003/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (105419819/625000000) := imul_nn (1649803003/10000000000) (105419819/625000000) hp3 hc3 (by norm_num)
  have hi3 : (5446586697/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5479137729/10000000000) := imul_nn (5446586697/10000000000) (5479137729/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (16506817921/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16573779041/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (10490390407/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (422114901/400000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2063357/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8298249/16777216) := rpow_mid 4 (by norm_num) rp297 rp298 h1 h2
  have hx4 : (420759/262144) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (422505/262144) := imul_nn (420759/262144) (422505/262144) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1647/1024) (873/262144) (by norm_num) hx4
  have hc4 : (-40921127/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-6853033/200000000) := cos_encl2 _ (1647/1024) (isub (-40921127/1000000000) (-6853033/200000000) (imul_py (-375932503/10000000000) (-375930417/10000000000) pt244.1 hd4.1 (by norm_num)) (imul_px (-33278767/10000000000) (33278767/10000000000) pt244.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (2497905971/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4997091591/5000000000) := sin_encl2 _ (1647/1024) (iadd (2497905971/2500000000) (4997091591/5000000000) (imul_nn (4996437913/5000000000) (249823281/250000000) pt244.2 hd4.1 (by norm_num)) (imul_nx (-625971/5000000000) (625971/5000000000) pt244.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-202401699/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-84282479/5000000000) := imul_px (-202401699/10000000000) (-84282479/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (307206617/625000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4943264759/10000000000) := imul_nn (307206617/625000000) (4943264759/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (8152208111/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (16405214083/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (15405696279/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3874034321/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1840703/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1852313/4194304) := rpow_mid 5 (by norm_num) rp299 rp300 h1 h2
  have hx5 : (15265/8192) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (15327/8192) := imul_nn (15265/8192) (15327/8192) hT hL5 (by norm_num)
  have hd5 := dtrig _ (239/128) (31/8192) (by norm_num) hx5
  have hc5 : (-2956898231/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2884493773/10000000000) := cos_encl2 _ (239/128) (isub (-2956898231/10000000000) (-2884493773/10000000000) (imul_py (-2920706459/10000000000) (-584137109/2000000000) pt245.1 hd5.1 (by norm_num)) (imul_px (-9047943/2500000000) (9047943/2500000000) pt245.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (597052907/625000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (191500399/200000000) := sin_encl2 _ (239/128) (iadd (597052907/625000000) (191500399/200000000) (imul_nn (9563898991/10000000000) (9563967471/10000000000) pt245.2 hd5.1 (by norm_num)) (imul_nx (-11052479/10000000000) (11052479/10000000000) pt245.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-652921323/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1265882573/10000000000) := imul_px (-652921323/5000000000) (-1265882573/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (524042643/1250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4228576167/10000000000) := imul_nn (524042643/1250000000) (4228576167/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (1874821697/1250000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1513933151/1000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (19598037423/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19724713451/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6706951/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6754063/16777216) := rpow_mid 6 (by norm_num) rp301 rp302 h1 h2
  have hx6 : (2175067/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2184101/1048576) := imul_nn (2175067/1048576) (2184101/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4257/2048) (4517/1048576) (by norm_num) hx6
  have hc6 : (-980069977/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-120625547/250000000) := cos_encl2 _ (4257/2048) (isub (-980069977/2000000000) (-120625547/250000000) (imul_py (-2431354221/5000000000) (-4862663323/10000000000) pt246.1 hd6.1 (by norm_num)) (imul_px (-37641443/10000000000) (37641443/10000000000) pt246.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (871705301/1000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4379514361/5000000000) := sin_encl2 _ (4257/2048) (iadd (871705301/1000000000) (4379514361/5000000000) (imul_nn (1092250041/1250000000) (2184520351/2500000000) pt246.2 hd6.1 (by norm_num)) (imul_nx (-10473659/5000000000) (10473659/5000000000) pt246.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-493187783/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-385775391/2000000000) := imul_px (-493187783/2500000000) (-385775391/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (3484776461/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3526153077/10000000000) := imul_nn (3484776461/10000000000) (3526153077/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (3256455611/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2642090911/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (5770703471/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (726589579/312500000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6198223/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3122761/8388608) := rpow_mid 7 (by norm_num) rp303 rp304 h1 h2
  have hx7 : (1180973/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1186003/524288) := imul_nn (1180973/524288) (1186003/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4623/2048) (2515/524288) (by norm_num) hx7
  have hc7 : (-6375657341/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1260275951/2000000000) := cos_encl2 _ (4623/2048) (isub (-6375657341/10000000000) (-1260275951/2000000000) (imul_py (-6338555013/10000000000) (-6338482083/10000000000) pt247.1 hd7.1 (by norm_num)) (imul_px (-4637791/1250000000) (4637791/1250000000) pt247.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (7704019951/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (776492081/1000000000) := sin_encl2 _ (4623/2048) (iadd (7704019951/10000000000) (776492081/1000000000) (imul_nn (1546885177/2000000000) (1933628719/2500000000) pt247.2 hd7.1 (by norm_num)) (imul_nx (-15202967/5000000000) (15202967/5000000000) pt247.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-59335393/250000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-465599977/2000000000) := imul_px (-59335393/250000000) (-465599977/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (2846195319/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (578117177/2000000000) := imul_nn (2846195319/10000000000) (578117177/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (2663101681/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1088245467/1000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (25929009203/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (26141452413/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5788841/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5836059/16777216) := rpow_mid 8 (by norm_num) rp305 rp306 h1 h2
  have hx8 : (2524555/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2535029/1048576) := imul_nn (2524555/1048576) (2535029/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4941/2048) (5237/1048576) (by norm_num) hx8
  have hc8 : (-936463873/1250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7425080627/10000000000) := cos_encl2 _ (4941/2048) (isub (-936463873/1250000000) (-7425080627/10000000000) (imul_py (-7458442317/10000000000) (-3729174647/5000000000) pt248.1 hd8.1 (by norm_num)) (imul_px (-33268667/10000000000) (33268667/10000000000) pt248.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (6623870493/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (6698454349/10000000000) := sin_encl2 _ (4941/2048) (iadd (6623870493/10000000000) (6698454349/10000000000) (imul_nn (6661120881/10000000000) (6661203961/10000000000) pt248.2 hd8.1 (by norm_num)) (imul_nx (-9312597/2500000000) (9312597/2500000000) pt248.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-651509573/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2561963269/10000000000) := imul_px (-651509573/2500000000) (-2561963269/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (2285512273/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1165049517/5000000000) := imul_nn (2285512273/10000000000) (1165049517/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (502898027/625000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (8320491401/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (7053630369/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (28471551447/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1362561/4194304) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5497229/16777216) := rpow_mid 9 (by norm_num) rp307 rp308 h1 h2
  have hx9 : (1333775/524288) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1339377/524288) := imul_nn (1333775/524288) (1339377/524288) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5221/2048) (2801/524288) (by norm_num) hx9
  have hc9 : (-1040818199/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8266778249/10000000000) := cos_encl2 _ (5221/2048) (isub (-1040818199/1250000000) (-8266778249/10000000000) (imul_py (-8296721123/10000000000) (-4148301359/5000000000) pt249.1 hd9.1 (by norm_num)) (imul_px (-29824469/10000000000) (29824469/10000000000) pt249.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (5538105299/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (5626835161/10000000000) := sin_encl2 _ (5221/2048) (iadd (5538105299/10000000000) (5626835161/10000000000) (imul_nn (1116486079/2000000000) (1116502013/2000000000) pt249.2 hd9.1 (by norm_num)) (imul_nx (-5540637/1250000000) (5540637/1250000000) pt249.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-682069777/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-671386101/2500000000) := imul_px (-682069777/2500000000) (-671386101/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (899554049/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (921845479/5000000000) := imul_nn (899554049/5000000000) (921845479/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (1329522331/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (5634946997/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (15006814787/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (6063048481/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5164175/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2605419/8388608) := rpow_mid 10 (by norm_num) rp309 rp310 h1 h2
  have hx10 : (2795463/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2806841/1048576) := imul_nn (2795463/1048576) (2806841/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5471/2048) (5689/1048576) (by norm_num) hx10
  have hc10 : (-4469665569/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8890037741/10000000000) := cos_encl2 _ (5471/2048) (isub (-4469665569/5000000000) (-8890037741/10000000000) (imul_py (-8914750043/10000000000) (-2228654709/2500000000) pt250.1 hd10.1 (by norm_num)) (imul_px (-4916219/2000000000) (4916219/2000000000) pt250.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (896453113/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (572383171/1250000000) := sin_encl2 _ (5471/2048) (iadd (896453113/2000000000) (572383171/1250000000) (imul_nn (36245057/80000000) (566337351/1250000000) pt250.2 hd10.1 (by norm_num)) (imul_nx (-302291/62500000) (302291/62500000) pt250.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2776468181/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-547286399/2000000000) := imul_px (-2776468181/10000000000) (-547286399/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (689840429/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1422212591/10000000000) := imul_nn (689840429/5000000000) (1422212591/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2541621143/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1449257501/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (981040951/312500000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (7934363749/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4918351/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4964641/16777216) := rpow_mid 11 (by norm_num) rp311 rp312 h1 h2
  have hx11 : (1455383/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1461481/524288) := imul_nn (1455383/524288) (1461481/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5697/2048) (3049/524288) (by norm_num) hx11
  have hc11 : (-37519839/40000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-9338844273/10000000000) := cos_encl2 _ (5697/2048) (isub (-37519839/40000000) (-9338844273/10000000000) (imul_py (-9359481147/10000000000) (-2339830719/2500000000) pt251.1 hd11.1 (by norm_num)) (imul_px (-20478603/10000000000) (20478603/10000000000) pt251.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (433361213/1250000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (357580949/1000000000) := sin_encl2 _ (5697/2048) (iadd (433361213/1250000000) (357580949/1000000000) (imul_nn (3521319823/10000000000) (3521379371/10000000000) pt251.2 hd11.1 (by norm_num)) (imul_nx (-54430119/10000000000) (54430119/10000000000) pt251.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2775677011/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2737743501/10000000000) := imul_px (-2775677011/10000000000) (-2737743501/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (508170737/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1058138037/10000000000) := imul_nn (508170737/5000000000) (1058138037/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (-58513967/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (160771501/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (16204825953/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (32795593033/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4704163/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1187513/4194304) := rpow_mid 12 (by norm_num) rp313 rp314 h1 h2
  have hx12 : (1508335/524288) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1514513/524288) := imul_nn (1508335/524288) (1514513/524288) hT hL12 (by norm_num)
  have hd12 := dtrig _ (369/128) (3089/524288) (by norm_num) hx12
  have hc12 : (-1936421157/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-301618237/312500000) := cos_encl2 _ (369/128) (isub (-1936421157/2000000000) (-301618237/312500000) (imul_py (-9667028579/10000000000) (-966686079/1000000000) pt252.1 hd12.1 (by norm_num)) (imul_px (-7538603/5000000000) (7538603/5000000000) pt252.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (62550363/250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (523194267/2000000000) := sin_encl2 _ (369/128) (iadd (62550363/250000000) (523194267/2000000000) (imul_nn (2558970719/10000000000) (79969223/312500000) pt252.2 hd12.1 (by norm_num)) (imul_nx (-56956199/10000000000) (56956199/10000000000) pt252.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2741247771/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2706263257/10000000000) := imul_px (-2741247771/10000000000) (-2706263257/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (350769881/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (740647309/10000000000) := imul_nn (350769881/5000000000) (740647309/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-2975303639/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-636372939/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (8277797917/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (16768120171/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (282211/1048576) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2280425/8388608) := rpow_mid 13 (by norm_num) rp315 rp316 h1 h2
  have hx13 : (778415/262144) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (781649/262144) := imul_nn (778415/262144) (781649/262144) hT hL13 (by norm_num)
  have hd13 := dtrig _ (3047/1024) (1617/262144) (by norm_num) hx13
  have hc13 : (-1974543587/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9852144437/10000000000) := cos_encl2 _ (3047/1024) (isub (-1974543587/2000000000) (-9852144437/10000000000) (imul_py (-9862525001/10000000000) (-9862337371/10000000000) pt253.1 hd13.1 (by norm_num)) (imul_px (-5096467/5000000000) (5096467/5000000000) pt253.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (397896453/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (214161071/1250000000) := sin_encl2 _ (3047/1024) (iadd (397896453/2500000000) (214161071/1250000000) (imul_nn (1652421471/10000000000) (1652452909/10000000000) pt253.2 hd13.1 (by norm_num)) (imul_nx (-60835659/10000000000) (60835659/10000000000) pt253.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2683877087/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-530316073/2000000000) := imul_px (-2683877087/10000000000) (-530316073/2000000000) hp13 hc13 (by norm_num)
  have hi13 : (428355239/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (116438451/2500000000) := imul_nn (428355239/10000000000) (116438451/2500000000) hp13 hs13 (by norm_num)
  have hS13 : (-2829590363/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-5197072121/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (33539546907/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (17000997073/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1086837/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4392401/16777216) := rpow_mid 14 (by norm_num) rp317 rp318 h1 h2
  have hx14 : (3203549/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3216931/1048576) := imul_nn (3203549/1048576) (3216931/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (3135/1024) (6691/1048576) (by norm_num) hx14
  have hc14 : (-4986532757/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9962655001/10000000000) := cos_encl2 _ (3135/1024) (isub (-4986532757/5000000000) (-9962655001/10000000000) (imul_py (-4983980863/5000000000) (-9967758789/10000000000) pt254.1 hd14.1 (by norm_num)) (imul_px (-1275947/2500000000) (1275947/2500000000) pt254.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (23006709/312500000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (863442797/10000000000) := sin_encl2 _ (3135/1024) (iadd (23006709/312500000) (863442797/10000000000) (imul_nn (3999103/50000000) (159967377/2000000000) pt254.2 hd14.1 (by norm_num)) (imul_nx (-7950739/1250000000) (7950739/1250000000) pt254.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-2611023363/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-80673263/312500000) := imul_px (-2611023363/10000000000) (-80673263/312500000) hp14 hc14 (by norm_num)
  have hi14 : (2384619/125000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (113027901/5000000000) := imul_nn (2384619/125000000) (113027901/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-8270204089/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-7778616537/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (33730316427/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (8557012487/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4196543/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (530147/2097152) := rpow_mid 15 (by norm_num) rp319 rp320 h1 h2
  have hx15 : (3287385/1048576) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (3301031/1048576) := imul_nn (3287385/1048576) (3301031/1048576) hT hL15 (by norm_num)
  have hd15 := dtrig _ (3217/1024) (6823/1048576) (by norm_num) hx15
  have hc15 : (-500000029/500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-4999893859/5000000000) := cos_encl2 _ (3217/1024) (isub (-500000029/500000000) (-4999893859/5000000000) (imul_py (-1) (-4999894149/5000000000) pt255.1 hd15.1 (by norm_num)) (imul_nx (-29/500000000) (29/500000000) pt255.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (-65158289/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (4061257/625000000) := sin_encl2 _ (3217/1024) (iadd (-65158289/10000000000) (4061257/625000000) (imul_py (-8909/1000000000) (-89087/10000000000) pt255.2 hd15.1 (by norm_num)) (imul_nx (-65069199/10000000000) (65069199/10000000000) pt255.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-631984509/2500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-2501281449/10000000000) := imul_px (-631984509/2500000000) (-2501281449/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-16471611/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (16426569/10000000000) := imul_px (-16471611/10000000000) (16426569/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (-86385137/80000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-5139948993/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (2107115301/625000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (34244476517/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4060213/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (4104431/16777216) := rpow_mid 16 (by norm_num) rp321 rp322 h1 h2
  have hx16 : (3366073/1048576) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3380039/1048576) := imul_nn (3366073/1048576) (3380039/1048576) hT hL16 (by norm_num)
  have hd16 := dtrig _ (1647/512) (6983/1048576) (by norm_num) hx16
  have hc16 : (-9976738463/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-9966510319/10000000000) := cos_encl2 _ (1647/512) (isub (-9976738463/10000000000) (-9966510319/10000000000) (imul_py (-9971734951/10000000000) (-9971513831/10000000000) pt256.1 hd16.1 (by norm_num)) (imul_nx (-625439/1250000000) (625439/1250000000) pt256.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-408870189/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-342455011/5000000000) := sin_encl2 _ (1647/512) (iadd (-408870189/5000000000) (-342455011/5000000000) (imul_py (-751333531/10000000000) (-751316869/10000000000) pt256.2 hd16.1 (by norm_num)) (imul_nx (-66406847/10000000000) (66406847/10000000000) pt256.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-1220370371/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-120598539/500000000) := imul_px (-1220370371/5000000000) (-120598539/500000000) hp16 hc16 (by norm_num)
  have hi16 : (-25006823/1250000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-82876699/5000000000) := imul_px (-25006823/1250000000) (-82876699/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (-13238882867/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-6345934383/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (4189223779/1250000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (34078723119/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (984047/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1989999/8388608) := rpow_mid 17 (by norm_num) rp323 rp324 h1 h2
  have hx17 : (3439675/1048576) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (3453893/1048576) := imul_nn (3439675/1048576) (3453893/1048576) hT hL17 (by norm_num)
  have hd17 := dtrig _ (1683/512) (7109/1048576) (by norm_num) hx17
  have hc17 : (-990414189/1000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-2471063237/2500000000) := cos_encl2 _ (1683/512) (isub (-990414189/1000000000) (-2471063237/2500000000) (imul_py (-1978862223/2000000000) (-9894083723/10000000000) pt257.1 hd17.1 (by norm_num)) (imul_nx (-393231/400000000) (393231/400000000) pt257.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-303423453/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-276584719/2000000000) := sin_encl2 _ (1683/512) (iadd (-303423453/2000000000) (-276584719/2000000000) (imul_py (-1450037093/10000000000) (-1450003767/10000000000) pt257.2 hd17.1 (by norm_num)) (imul_nx (-16770043/2500000000) (16770043/2500000000) pt257.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-2349523599/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-231899487/1000000000) := imul_px (-2349523599/10000000000) (-231899487/1000000000) hp17 hc17 (by norm_num)
  have hi17 : (-179950109/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-16222737/500000000) := imul_px (-179950109/5000000000) (-16222737/500000000) hp17 hs17 (by norm_num)
  have hS17 : (-7794203233/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-3752715909/2500000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (16576945007/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (33754268379/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (1911363/8388608) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (483267/2097152) := rpow_mid 18 (by norm_num) rp325 rp326 h1 h2
  have hx18 : (877267/262144) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (880941/262144) := imul_nn (877267/262144) (880941/262144) hT hL18 (by norm_num)
  have hd18 := dtrig _ (1717/512) (1837/262144) (by norm_num) hx18
  have hc18 : (-2447755561/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9761302601/10000000000) := cos_encl2 _ (1717/512) (isub (-2447755561/2500000000) (-9761302601/10000000000) (imul_py (-9776282443/10000000000) (-4888021201/5000000000) pt258.1 hd18.1 (by norm_num)) (imul_nx (-14739801/10000000000) (14739801/10000000000) pt258.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-1085955327/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-81393699/400000000) := sin_encl2 _ (1717/512) (iadd (-1085955327/5000000000) (-81393699/400000000) (imul_py (-525850597/2500000000) (-2103350741/10000000000) pt258.2 hd18.1 (by norm_num)) (imul_nx (-34254133/5000000000) (34254133/5000000000) pt258.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-1128119933/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-2224134519/10000000000) := imul_px (-1128119933/5000000000) (-2224134519/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (-12512359/250000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-231821693/5000000000) := imul_px (-12512359/250000000) (-231821693/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (-4461161583/2500000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-3446999631/2000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (16326697827/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (33290624993/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3718411/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3761431/16777216) := rpow_mid 19 (by norm_num) rp327 rp328 h1 h2
  have hx19 : (3574709/1048576) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (3589195/1048576) := imul_nn (3574709/1048576) (3589195/1048576) hT hL19 (by norm_num)
  have hd19 := dtrig _ (1749/512) (7243/1048576) (by norm_num) hx19
  have hc19 : (-9644535919/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9606868997/10000000000) := cos_encl2 _ (1749/512) (isub (-9644535919/10000000000) (-9606868997/10000000000) (imul_py (-4812908639/5000000000) (-4812793819/5000000000) pt259.1 hd19.1 (by norm_num)) (imul_nx (-18718641/10000000000) (18718641/10000000000) pt259.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-694101357/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2643360821/10000000000) := sin_encl2 _ (1749/512) (iadd (-694101357/2500000000) (-2643360821/10000000000) (imul_py (-54198309/200000000) (-2709850799/10000000000) pt259.2 hd19.1 (by norm_num)) (imul_nx (-33244989/5000000000) (33244989/5000000000) pt259.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-2162292981/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-266151781/1250000000) := imul_px (-2162292981/10000000000) (-266151781/1250000000) hp19 hc19 (by norm_num)
  have hi19 : (-622466651/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-58586013/1000000000) := imul_px (-622466651/10000000000) (-58586013/1000000000) hp19 hs19 (by norm_num)
  have hS19 : (-20006939313/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-19364212403/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (32030929003/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (32704764863/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3622081/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3664721/16777216) := rpow_mid 20 (by norm_num) rp329 rp330 h1 h2
  have hx20 : (3636981/1048576) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (3651851/1048576) := imul_nn (3636981/1048576) (3651851/1048576) hT hL20 (by norm_num)
  have hd20 := dtrig _ (3559/1024) (7435/1048576) (by norm_num) hx20
  have hc20 : (-9470652261/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-4711963207/5000000000) := cos_encl2 _ (3559/1024) (isub (-9470652261/10000000000) (-4711963207/5000000000) (imul_py (-9447408083/10000000000) (-295224081/312500000) pt260.1 hd20.1 (by norm_num)) (imul_nx (-11622089/5000000000) (11622089/5000000000) pt260.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-3345169999/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-16055563/50000000) := sin_encl2 _ (3559/1024) (iadd (-3345169999/10000000000) (-16055563/50000000) (imul_py (-409772813/1250000000) (-655620019/2000000000) pt260.2 hd20.1 (by norm_num)) (imul_nx (-13397499/2000000000) (13397499/2000000000) pt260.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-1034358091/5000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-254319793/1250000000) := imul_px (-1034358091/5000000000) (-254319793/1250000000) hp20 hc20 (by norm_num)
  have hi20 : (-36535009/500000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-138651251/2000000000) := imul_px (-36535009/500000000) (-138651251/2000000000) hp20 hs20 (by norm_num)
  have hS20 : (-4415131099/2000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-21398770747/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (31300228823/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (250089911/78125000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3532769/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1787519/8388608) := rpow_mid 21 (by norm_num) rp331 rp332 h1 h2
  have hx21 : (3696215/1048576) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (3711401/1048576) := imul_nn (3696215/1048576) (3711401/1048576) hT hL21 (by norm_num)
  have hd21 := dtrig _ (3617/1024) (7593/1048576) (by norm_num) hx21
  have hc21 : (-4637125767/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9218863423/10000000000) := cos_encl2 _ (3617/1024) (isub (-4637125767/5000000000) (-9218863423/10000000000) (imul_py (-9246678693/10000000000) (-1155804533/1250000000) pt261.1 hd21.1 (by norm_num)) (imul_nx (-27572841/10000000000) (27572841/10000000000) pt261.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-968675993/2500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-935172283/2500000000) := sin_encl2 _ (3617/1024) (iadd (-968675993/2500000000) (-935172283/2500000000) (imul_py (-951936617/2500000000) (-951911659/2500000000) pt261.2 hd21.1 (by norm_num)) (imul_nx (-1046211/156250000) (1046211/156250000) pt261.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-98811989/500000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-48530273/250000000) := imul_px (-98811989/500000000) (-48530273/250000000) hp21 hc21 (by norm_num)
  have hi21 : (-206414073/2500000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-39383741/500000000) := imul_px (-206414073/2500000000) (-39383741/500000000) hp21 hs21 (by norm_num)
  have hS21 : (-962075811/400000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-23339981667/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (30474572531/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (7805958447/2500000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3449663/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (1745787/8388608) := rpow_mid 22 (by norm_num) rp333 rp334 h1 h2
  have hx22 : (3752369/1048576) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (3767887/1048576) := imul_nn (3752369/1048576) (3767887/1048576) hT hL22 (by norm_num)
  have hd22 := dtrig _ (459/128) (7759/1048576) (by norm_num) hx22
  have hc22 : (-4530366549/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-281152171/312500000) := cos_encl2 _ (459/128) (isub (-4530366549/5000000000) (-281152171/312500000) (imul_py (-9028924877/10000000000) (-9028677693/10000000000) pt262.1 hd22.1 (by norm_num)) (imul_nx (-31808221/10000000000) (31808221/10000000000) pt262.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-4365474457/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-2115868323/5000000000) := sin_encl2 _ (459/128) (iadd (-4365474457/10000000000) (-2115868323/5000000000) (imul_py (-2149332197/5000000000) (-4298546709/10000000000) pt262.2 hd22.1 (by norm_num)) (imul_nx (-66810063/10000000000) (66810063/10000000000) pt262.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-942832831/5000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-231237469/1250000000) := imul_px (-942832831/5000000000) (-231237469/1250000000) hp22 hc22 (by norm_num)
  have hi22 : (-454258237/5000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-435056249/5000000000) := imul_px (-454258237/5000000000) (-435056249/5000000000) hp22 hs22 (by norm_num)
  have hS22 : (-25937560937/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-25189881419/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (29566056057/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (3035372129/1000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (210755/1048576) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (3413641/16777216) := rpow_mid 23 (by norm_num) rp335 rp336 h1 h2
  have hx23 : (951665/262144) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (955535/262144) := imul_nn (951665/262144) (955535/262144) hT hL23 (by norm_num)
  have hd23 := dtrig _ (3725/1024) (1935/262144) (by norm_num) hx23
  have hc23 : (-4414789773/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-8759068411/10000000000) := cos_encl2 _ (3725/1024) (isub (-4414789773/5000000000) (-8759068411/10000000000) (imul_py (-2198610943/2500000000) (-1758840837/2000000000) pt263.1 hd23.1 (by norm_num)) (imul_nx (-17567887/5000000000) (17567887/5000000000) pt263.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-482493233/1000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-2347485673/5000000000) := sin_encl2 _ (3725/1024) (iadd (-482493233/1000000000) (-2347485673/5000000000) (imul_py (-4760016677/10000000000) (-4759886999/10000000000) pt263.2 hd23.1 (by norm_num)) (imul_nx (-64915653/10000000000) (64915653/10000000000) pt263.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-898272239/5000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-880249721/5000000000) := imul_px (-898272239/5000000000) (-880249721/5000000000) hp23 hc23 (by norm_num)
  have hi23 : (-981723477/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-471824973/5000000000) := imul_px (-981723477/10000000000) (-471824973/5000000000) hp23 hs23 (by norm_num)
  have hS23 : (-5546821083/2000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-26950380861/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (1429216629/500000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (1838129459/625000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3299435/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (208791/1048576) := rpow_mid 24 (by norm_num) rp337 rp338 h1 h2
  have hx24 : (120571/32768) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (121061/32768) := imul_nn (120571/32768) (121061/32768) hT hL24 (by norm_num)
  have hd24 := dtrig _ (7551/2048) (245/32768) (by norm_num) hx24
  have hc24 : (-8587887557/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (-8510072779/10000000000) := cos_encl2 _ (7551/2048) (isub (-8587887557/10000000000) (-8510072779/10000000000) (imul_py (-66789841/78125000) (-534303793/625000000) pt264.1 hd24.1 (by norm_num)) (imul_nx (-38787909/10000000000) (38787909/10000000000) pt264.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24 : (-5251683957/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (-5123699019/10000000000) := sin_encl2 _ (7551/2048) (iadd (-5251683957/10000000000) (-5123699019/10000000000) (imul_py (-5187763991/10000000000) (-1037523797/2000000000) pt264.2 hd24.1 (by norm_num)) (imul_nx (-31959983/5000000000) (31959983/5000000000) pt264.1 hd24.2 (by norm_num)) (by norm_num))
  have hr24 : (-171000827/1000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (-1673604963/10000000000) := imul_px (-171000827/1000000000) (-1673604963/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (-4084797/39062500) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (-251908777/2500000000) := imul_px (-4084797/39062500) (-251908777/2500000000) hp24 hs24 (by norm_num)
  have hS24 : (-5888822737/2000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (-894499557/312500000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (6884656137/2500000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (7100609059/2500000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (3231227/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (3272117/16777216) := rpow_mid 25 (by norm_num) rp339 rp340 h1 h2
  have hx25 : (15265/4096) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (15327/4096) := imul_nn (15265/4096) (15327/4096) hT hL25 (by norm_num)
  have hd25 := dtrig _ (239/64) (31/4096) (by norm_num) hx25
  have hc25 : (-4168088487/5000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (-8251375001/10000000000) := cos_encl2 _ (239/64) (isub (-4168088487/5000000000) (-8251375001/10000000000) (imul_py (-8293894757/10000000000) (-4146828609/5000000000) pt265.1 hd25.1 (by norm_num)) (imul_nx (-42282217/10000000000) (42282217/10000000000) pt265.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25 : (-564947949/1000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (-5523777131/10000000000) := sin_encl2 _ (239/64) (iadd (-564947949/1000000000) (-5523777131/10000000000) (imul_py (-5586708313/10000000000) (-1396637077/2500000000) pt265.2 hd25.1 (by norm_num)) (imul_nx (-62771177/10000000000) (62771177/10000000000) pt265.1 hd25.2 (by norm_num)) (by norm_num))
  have hr25 : (-1625832701/10000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (-794591477/5000000000) := imul_px (-1625832701/10000000000) (-794591477/5000000000) hp25 hc25 (by norm_num)
  have hi25 : (-137729629/1250000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (-1063858139/10000000000) := imul_px (-137729629/1250000000) (-1063858139/10000000000) hp25 hs25 (by norm_num)
  have hS25 : (-15534973193/5000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (-15106584389/5000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (6609196879/2500000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (27338578097/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (3167023/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (400949/2097152) := rpow_mid 26 (by norm_num) rp341 rp342 h1 h2
  have hx26 : (3955263/1048576) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (3971521/1048576) := imul_nn (3955263/1048576) (3971521/1048576) hT hL26 (by norm_num)
  have hd26 := dtrig _ (7741/2048) (8129/1048576) (by norm_num) hx26
  have hc26 : (-1009740423/1250000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-7985312787/10000000000) := cos_encl2 _ (7741/2048) (isub (-1009740423/1250000000) (-7985312787/10000000000) (imul_py (-8031738763/10000000000) (-125492147/156250000) pt266.1 hd26.1 (by norm_num)) (imul_nx (-46184621/10000000000) (46184621/10000000000) pt266.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26 : (-376232013/625000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (-5895002383/10000000000) := sin_encl2 _ (7741/2048) (iadd (-376232013/625000000) (-5895002383/10000000000) (imul_py (-5957446807/10000000000) (-744658473/1250000000) pt266.2 hd26.1 (by norm_num)) (imul_nx (-62265401/10000000000) (62265401/10000000000) pt266.1 hd26.2 (by norm_num)) (by norm_num))
  have hr26 : (-772198511/5000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-188422719/1250000000) := imul_px (-772198511/5000000000) (-188422719/1250000000) hp26 hc26 (by norm_num)
  have hi26 : (-143861627/1250000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (-6954971/62500000) := imul_px (-143861627/1250000000) (-6954971/62500000) hp26 hs26 (by norm_num)
  have hS26 : (-2038396463/625000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (-3172055053/1000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (50571789/20000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (26225782737/10000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (1553223/8388608) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (196669/1048576) := rpow_mid 27 (by norm_num) rp343 rp344 h1 h2
  have hx27 : (4001325/1048576) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (4017619/1048576) := imul_nn (4001325/1048576) (4017619/1048576) hT hL27 (by norm_num)
  have hd27 := dtrig _ (7831/2048) (8147/1048576) (by norm_num) hx27
  have hc27 : (-3905625323/5000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-241032783/312500000) := cos_encl2 _ (7831/2048) (isub (-3905625323/5000000000) (-241032783/312500000) (imul_py (-7762266997/10000000000) (-1552406541/2000000000) pt267.1 hd27.1 (by norm_num)) (imul_nx (-48983649/10000000000) (48983649/10000000000) pt267.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27 : (-3182424259/5000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (-6244039043/10000000000) := sin_encl2 _ (7831/2048) (iadd (-3182424259/5000000000) (-6244039043/10000000000) (imul_py (-6304538927/10000000000) (-3152174317/5000000000) pt267.2 hd27.1 (by norm_num)) (imul_nx (-60309591/10000000000) (60309591/10000000000) pt267.1 hd27.2 (by norm_num)) (by norm_num))
  have hr27 : (-1465063909/10000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-357034361/2500000000) := imul_px (-1465063909/10000000000) (-357034361/2500000000) hp27 hc27 (by norm_num)
  have hi27 : (-1193779367/10000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (-144517199/1250000000) := imul_px (-1193779367/10000000000) (-144517199/1250000000) hp27 hs27 (by norm_num)
  have hS27 : (-34079407317/10000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (-16574343987/5000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (24092115133/10000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (5013929029/2000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (1524585/8388608) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (772281/4194304) := rpow_mid 28 (by norm_num) rp345 rp346 h1 h2
  have hx28 : (126411/32768) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (126933/32768) := imul_nn (126411/32768) (126933/32768) hT hL28 (by norm_num)
  have hd28 := dtrig _ (7917/2048) (261/32768) (by norm_num) hx28
  have hc28 : (-94294101/125000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-1859438899/2500000000) := cos_encl2 _ (7917/2048) (isub (-94294101/125000000) (-1859438899/2500000000) (imul_py (-7490760647/10000000000) (-7490523029/10000000000) pt268.1 hd28.1 (by norm_num)) (imul_nx (-52767433/10000000000) (52767433/10000000000) pt268.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28 : (-83556307/125000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (-1641241319/2500000000) := sin_encl2 _ (7917/2048) (iadd (-83556307/125000000) (-1641241319/2500000000) (imul_py (-6624839993/10000000000) (-6624629843/10000000000) pt268.2 hd28.1 (by norm_num)) (imul_nx (-59664567/10000000000) (59664567/10000000000) pt268.1 hd28.2 (by norm_num)) (by norm_num))
  have hr28 : (-694480349/5000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-67588631/500000000) := imul_px (-694480349/5000000000) (-67588631/500000000) hp28 hc28 (by norm_num)
  have hi28 : (-615396007/5000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (-1193147609/10000000000) := imul_px (-615396007/5000000000) (-1193147609/10000000000) hp28 hs28 (by norm_num)
  have hS28 : (-7093673603/2000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (-17250230297/5000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (22861323119/10000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (186535137/78125000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (2994905/16777216) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (758641/4194304) := rpow_mid 29 (by norm_num) rp347 rp348 h1 h2
  have hx29 : (255505/65536) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (256559/65536) := imul_nn (255505/65536) (256559/65536) hT hL29 (by norm_num)
  have hd29 := dtrig _ (8001/2048) (527/65536) (by norm_num) hx29
  have hc29 : (-1453702593/2000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-286275351/400000000) := cos_encl2 _ (8001/2048) (isub (-1453702593/2000000000) (-286275351/400000000) (imul_py (-7212814973/10000000000) (-7212581767/10000000000) pt269.1 hd29.1 (by norm_num)) (imul_nx (-6962249/1250000000) (6962249/1250000000) pt269.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29 : (-1396884289/2000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (-6868195499/10000000000) := sin_encl2 _ (8001/2048) (iadd (-1396884289/2000000000) (-6868195499/10000000000) (imul_py (-1385284089/2000000000) (-6926196499/10000000000) pt269.2 hd29.1 (by norm_num)) (imul_nx (-58001/10000000) (58001/10000000) pt269.1 hd29.2 (by norm_num)) (by norm_num))
  have hr29 : (-1314685809/10000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-638788551/5000000000) := imul_px (-1314685809/10000000000) (-638788551/5000000000) hp29 hc29 (by norm_num)
  have hi29 : (-78956313/625000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (-613021643/5000000000) := imul_px (-78956313/625000000) (-613021643/5000000000) hp29 hs29 (by norm_num)
  have hS29 : (-35920951/9765625) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (-559031839/156250000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (21598022111/10000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (90601817/40000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (2943397/16777216) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (2982769/16777216) := rpow_mid 30 (by norm_num) rp349 rp350 h1 h2
  have hx30 : (4128987/1048576) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (4145957/1048576) := imul_nn (4128987/1048576) (4145957/1048576) hT hL30 (by norm_num)
  have hd30 := dtrig _ (8081/2048) (8485/1048576) (by norm_num) hx30
  have hc30 : (-6995102891/10000000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-6878306469/10000000000) := cos_encl2 _ (8081/2048) (isub (-6995102891/10000000000) (-6878306469/10000000000) (imul_py (-1387363647/2000000000) (-55492729/80000000) pt270.1 hd30.1 (by norm_num)) (imul_nx (-3642791/625000000) (3642791/625000000) pt270.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30 : (-7258947839/10000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-1786611893/2500000000) := sin_encl2 _ (8081/2048) (iadd (-7258947839/10000000000) (-1786611893/2500000000) (imul_py (-1440563123/2000000000) (-1800644949/2500000000) pt270.2 hd30.1 (by norm_num)) (imul_nx (-438533/78125000) (438533/78125000) pt270.1 hd30.2 (by norm_num)) (by norm_num))
  have hr30 : (-621818783/5000000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-1206730999/10000000000) := imul_px (-621818783/5000000000) (-1206730999/10000000000) hp30 hc30 (by norm_num)
  have hi30 : (-1290545737/10000000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-1253773709/10000000000) := imul_px (-1290545737/10000000000) (-1253773709/10000000000) hp30 hs30 (by norm_num)
  have hS30 : (-3802669139/1000000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-7396953739/2000000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (10153738187/5000000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (21396680541/10000000000) := SI_step 29 hI29 hi30 (by norm_num)
  have hL31 := logb31
  have hp31 : (1447211/8388608) ≤ (((31:ℕ)):ℝ)^(-σ) ∧ (((31:ℕ)):ℝ)^(-σ) ≤ (1466757/8388608) := rpow_mid 31 (by norm_num) rp351 rp352 h1 h2
  have hx31 : (4168889/1048576) ≤ t * Real.log (((31:ℕ)):ℝ) ∧ t * Real.log (((31:ℕ)):ℝ) ≤ (4185927/1048576) := imul_nn (4168889/1048576) (4185927/1048576) hT hL31 (by norm_num)
  have hd31 := dtrig _ (8159/2048) (8519/1048576) (by norm_num) hx31
  have hc31 : (-3359074889/5000000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ≤ (-6596686729/10000000000) := cos_encl2 _ (8159/2048) (isub (-3359074889/5000000000) (-6596686729/10000000000) (imul_py (-416095507/625000000) (-1331461679/2000000000) pt271.1 hd31.1 (by norm_num)) (imul_nx (-30310833/5000000000) (30310833/5000000000) pt271.2 hd31.2 (by norm_num)) (by norm_num))
  have hs31 : (-1878952931/2500000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ≤ (-7407389269/10000000000) := sin_encl2 _ (8159/2048) (iadd (-1878952931/2500000000) (-7407389269/10000000000) (imul_py (-59693789/80000000) (-932684671/1250000000) pt271.2 hd31.1 (by norm_num)) (imul_nx (-54088099/10000000000) (54088099/10000000000) pt271.1 hd31.2 (by norm_num)) (by norm_num))
  have hr31 : (-117467561/1000000000) ≤ rr 31 σ t ∧ rr 31 σ t ≤ (-1138066959/10000000000) := imul_px (-117467561/1000000000) (-1138066959/10000000000) hp31 hc31 (by norm_num)
  have hi31 : (-1314147647/10000000000) ≤ ii 31 σ t ∧ ii 31 σ t ≤ (-159741271/1250000000) := imul_px (-1314147647/10000000000) (-159741271/1250000000) hp31 hs31 (by norm_num)
  have hS31 : (-39201367/10000000) ≤ SR 31 σ t ∧ SR 31 σ t ≤ (-19061417827/5000000000) := SR_step 30 hS30 hr31 (by norm_num)
  have hI31 : (18993328727/10000000000) ≤ SI 31 σ t ∧ SI 31 σ t ≤ (20118750373/10000000000) := SI_step 30 hI30 hi31 (by norm_num)
  have hL32 := logb32
  have hp32 : (2847777/16777216) ≤ (((32:ℕ)):ℝ)^(-σ) ∧ (((32:ℕ)):ℝ)^(-σ) ≤ (1443299/8388608) := rpow_mid 32 (by norm_num) rp353 rp354 h1 h2
  have hx32 : (4207591/1048576) ≤ t * Real.log (((32:ℕ)):ℝ) ∧ t * Real.log (((32:ℕ)):ℝ) ≤ (4225049/1048576) := imul_nn (4207591/1048576) (4225049/1048576) hT hL32 (by norm_num)
  have hd32 := dtrig _ (8235/2048) (8729/1048576) (by norm_num) hx32
  have hc32 : (-6440237681/10000000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ≤ (-6311757841/10000000000) := cos_encl2 _ (8235/2048) (isub (-6440237681/10000000000) (-6311757841/10000000000) (imul_py (-6376108227/10000000000) (-1275177459/2000000000) pt272.1 hd32.1 (by norm_num)) (imul_nx (-32064727/5000000000) (32064727/5000000000) pt272.2 hd32.2 (by norm_num)) (by norm_num))
  have hs32 : (-969583141/1250000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ≤ (-1912560201/2500000000) := sin_encl2 _ (8235/2048) (iadd (-969583141/1250000000) (-1912560201/2500000000) (imul_py (-770358643/1000000000) (-3851659751/5000000000) pt272.2 hd32.1 (by norm_num)) (imul_nx (-26539349/5000000000) (26539349/5000000000) pt272.1 hd32.2 (by norm_num)) (by norm_num))
  have hr32 : (-110807283/1000000000) ≤ rr 32 σ t ∧ rr 32 σ t ≤ (-133920303/1250000000) := imul_px (-110807283/1000000000) (-133920303/1250000000) hp32 hc32 (by norm_num)
  have hi32 : (-333642573/2500000000) ≤ ii 32 σ t ∧ ii 32 σ t ≤ (-324639377/2500000000) := imul_px (-333642573/2500000000) (-324639377/2500000000) hp32 hs32 (by norm_num)
  have hS32 : (-4030943983/1000000000) ≤ SR 32 σ t ∧ SR 32 σ t ≤ (-19597099039/5000000000) := SR_step 31 hS31 hr32 (by norm_num)
  have hI32 : (3531751687/2000000000) ≤ SI 32 σ t ∧ SI 32 σ t ≤ (3764038573/2000000000) := SI_step 31 hI31 hi32 (by norm_num)
  have hL33 := logb33
  have hp33 : (1401643/8388608) ≤ (((33:ℕ)):ℝ)^(-σ) ∧ (((33:ℕ)):ℝ)^(-σ) ≤ (1420921/8388608) := rpow_mid 33 (by norm_num) rp355 rp356 h1 h2
  have hx33 : (2122475/524288) ≤ t * Real.log (((33:ℕ)):ℝ) ∧ t * Real.log (((33:ℕ)):ℝ) ≤ (2131221/524288) := imul_nn (2122475/524288) (2131221/524288) hT hL33 (by norm_num)
  have hd33 := dtrig _ (2077/512) (4373/524288) (by norm_num) hx33
  have hc33 : (-6163634327/10000000000) ≤ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ≤ (-3015602329/5000000000) := cos_encl2 _ (2077/512) (isub (-6163634327/10000000000) (-3015602329/5000000000) (imul_py (-762190693/1250000000) (-6097313441/10000000000) pt273.1 hd33.1 (by norm_num)) (imul_nx (-66108783/10000000000) (66108783/10000000000) pt273.2 hd33.2 (by norm_num)) (by norm_num))
  have hs33 : (-7976776843/10000000000) ≤ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ≤ (-246087007/312500000) := sin_encl2 _ (2077/512) (iadd (-7976776843/10000000000) (-246087007/312500000) (imul_py (-1585183677/2000000000) (-3962821341/5000000000) pt273.2 hd33.1 (by norm_num)) (imul_nx (-25429229/5000000000) (25429229/5000000000) pt273.1 hd33.2 (by norm_num)) (by norm_num))
  have hr33 : (-1044039423/10000000000) ≤ rr 33 σ t ∧ rr 33 σ t ≤ (-251936787/2500000000) := imul_px (-1044039423/10000000000) (-251936787/2500000000) hp33 hc33 (by norm_num)
  have hi33 : (-1351162163/10000000000) ≤ ii 33 σ t ∧ ii 33 σ t ≤ (-1315788767/10000000000) := imul_px (-1351162163/10000000000) (-1315788767/10000000000) hp33 hs33 (by norm_num)
  have hS33 : (-41353479253/10000000000) ≤ SR 33 σ t ∧ SR 33 σ t ≤ (-20100972613/5000000000) := SR_step 32 hS32 hr33 (by norm_num)
  have hI33 : (1019224767/625000000) ≤ SI 33 σ t ∧ SI 33 σ t ≤ (8752202049/5000000000) := SI_step 32 hI32 hi33 (by norm_num)
  have hL34 := logb34
  have hp34 : (690197/4194304) ≤ (((34:ℕ)):ℝ)^(-σ) ∧ (((34:ℕ)):ℝ)^(-σ) ≤ (2799085/16777216) := rpow_mid 34 (by norm_num) rp357 rp358 h1 h2
  have hx34 : (4281193/1048576) ≤ t * Real.log (((34:ℕ)):ℝ) ∧ t * Real.log (((34:ℕ)):ℝ) ≤ (4298903/1048576) := imul_nn (4281193/1048576) (4298903/1048576) hT hL34 (by norm_num)
  have hd34 := dtrig _ (8379/2048) (8855/1048576) (by norm_num) hx34
  have hc34 : (-588781849/1000000000) ≤ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ≤ (-1437564127/2500000000) := cos_encl2 _ (8379/2048) (isub (-588781849/1000000000) (-1437564127/2500000000) (imul_py (-5819141247/10000000000) (-5818933751/10000000000) pt274.1 hd34.1 (by norm_num)) (imul_nx (-68677243/10000000000) (68677243/10000000000) pt274.2 hd34.2 (by norm_num)) (by norm_num))
  have hs34 : (-1636328759/2000000000) ≤ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ≤ (-1616614201/2000000000) := sin_encl2 _ (8379/2048) (iadd (-1636328759/2000000000) (-1616614201/2000000000) (imul_py (-1016562799/1250000000) (-1016526551/1250000000) pt274.2 hd34.1 (by norm_num)) (imul_nx (-49141403/10000000000) (49141403/10000000000) pt274.1 hd34.2 (by norm_num)) (by norm_num))
  have hr34 : (-245578653/2500000000) ≤ rr 34 σ t ∧ rr 34 σ t ≤ (-946237991/10000000000) := imul_px (-245578653/2500000000) (-946237991/10000000000) hp34 hc34 (by norm_num)
  have hi34 : (-136501291/1000000000) ≤ ii 34 σ t ∧ ii 34 σ t ≤ (-1330116119/10000000000) := imul_px (-136501291/1000000000) (-1330116119/10000000000) hp34 hs34 (by norm_num)
  have hS34 : (-8467158773/2000000000) ≤ SR 34 σ t ∧ SR 34 σ t ≤ (-41148183217/10000000000) := SR_step 33 hS33 hr34 (by norm_num)
  have hI34 : (7471291681/5000000000) ≤ SI 34 σ t ∧ SI 34 σ t ≤ (16174287979/10000000000) := SI_step 33 hI33 hi34 (by norm_num)
  have hL35 := logb35
  have hp35 : (1360069/8388608) ≤ (((35:ℕ)):ℝ)^(-σ) ∧ (((35:ℕ)):ℝ)^(-σ) ≤ (344773/2097152) := rpow_mid 35 (by norm_num) rp359 rp360 h1 h2
  have hx35 : (4316385/1048576) ≤ t * Real.log (((35:ℕ)):ℝ) ∧ t * Real.log (((35:ℕ)):ℝ) ≤ (4334367/1048576) := imul_nn (4316385/1048576) (4334367/1048576) hT hL35 (by norm_num)
  have hd35 := dtrig _ (33/8) (8991/1048576) (by norm_num) hx35
  have hc35 : (-701658559/1250000000) ≤ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ≤ (-5470318331/10000000000) := cos_encl2 _ (33/8) (isub (-701658559/1250000000) (-5470318331/10000000000) (imul_py (-1108379053/2000000000) (-2770845769/5000000000) pt275.1 hd35.1 (by norm_num)) (imul_nx (-71373207/10000000000) (71373207/10000000000) pt275.2 hd35.2 (by norm_num)) (by norm_num))
  have hs35 : (-8371424049/10000000000) ≤ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ≤ (-8276080247/10000000000) := sin_encl2 _ (33/8) (iadd (-8371424049/10000000000) (-8276080247/10000000000) (imul_py (-4161952573/5000000000) (-166471983/200000000) pt275.2 hd35.1 (by norm_num)) (imul_nx (-47518903/10000000000) (47518903/10000000000) pt275.1 hd35.2 (by norm_num)) (by norm_num))
  have hr35 : (-922824579/10000000000) ≤ rr 35 σ t ∧ rr 35 σ t ≤ (-886918351/10000000000) := imul_px (-922824579/10000000000) (-886918351/10000000000) hp35 hc35 (by norm_num)
  have hi35 : (-1376266949/10000000000) ≤ ii 35 σ t ∧ ii 35 σ t ≤ (-1341824553/10000000000) := imul_px (-1376266949/10000000000) (-1341824553/10000000000) hp35 hs35 (by norm_num)
  have hS35 : (-10814654611/2500000000) ≤ SR 35 σ t ∧ SR 35 σ t ≤ (-328399231/78125000) := SR_step 34 hS34 hr35 (by norm_num)
  have hI35 : (13566316413/10000000000) ≤ SI 35 σ t ∧ SI 35 σ t ≤ (7416231713/5000000000) := SI_step 34 hI34 hi35 (by norm_num)
  have hL36 := logb36
  have hp36 : (2681207/16777216) ≤ (((36:ℕ)):ℝ)^(-σ) ∧ (((36:ℕ)):ℝ)^(-σ) ≤ (84969/524288) := rpow_mid 36 (by norm_num) rp361 rp362 h1 h2
  have hx36 : (4350135/1048576) ≤ t * Real.log (((36:ℕ)):ℝ) ∧ t * Real.log (((36:ℕ)):ℝ) ≤ (4368201/1048576) := imul_nn (4350135/1048576) (4368201/1048576) hT hL36 (by norm_num)
  have hd36 := dtrig _ (4257/1024) (9033/1048576) (by norm_num) hx36
  have hc36 : (-1336005241/2500000000) ≤ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ≤ (-2598705053/5000000000) := cos_encl2 _ (4257/1024) (isub (-1336005241/2500000000) (-2598705053/5000000000) (imul_py (-5270813323/10000000000) (-5270617747/10000000000) pt276.1 hd36.1 (by norm_num)) (imul_nx (-73207641/10000000000) (73207641/10000000000) pt276.2 hd36.2 (by norm_num)) (by norm_num))
  have hs36 : (-4271777037/5000000000) ≤ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ≤ (-8452427481/10000000000) := sin_encl2 _ (4257/1024) (iadd (-4271777037/5000000000) (-8452427481/10000000000) (imul_py (-8498148441/10000000000) (-4248916557/5000000000) pt276.2 hd36.1 (by norm_num)) (imul_nx (-45405633/10000000000) (45405633/10000000000) pt276.1 hd36.2 (by norm_num)) (by norm_num))
  have hr36 : (-433040731/5000000000) ≤ rr 36 σ t ∧ rr 36 σ t ≤ (-166122107/2000000000) := imul_px (-433040731/5000000000) (-166122107/2000000000) hp36 hc36 (by norm_num)
  have hi36 : (-692307707/5000000000) ≤ ii 36 σ t ∧ ii 36 σ t ≤ (-1350802643/10000000000) := imul_px (-692307707/5000000000) (-1350802643/10000000000) hp36 hs36 (by norm_num)
  have hS36 : (-22062349953/5000000000) ≤ SR 36 σ t ∧ SR 36 σ t ≤ (-42865712103/10000000000) := SR_step 35 hS35 hr36 (by norm_num)
  have hI36 : (12181700999/10000000000) ≤ SI 36 σ t ∧ SI 36 σ t ≤ (13481660783/10000000000) := SI_step 35 hI35 hi36 (by norm_num)
  have hL37 := logb37
  have hp37 : (2643877/16777216) ≤ (((37:ℕ)):ℝ)^(-σ) ∧ (((37:ℕ)):ℝ)^(-σ) ≤ (2681439/16777216) := rpow_mid 37 (by norm_num) rp363 rp364 h1 h2
  have hx37 : (2191925/524288) ≤ t * Real.log (((37:ℕ)):ℝ) ∧ t * Real.log (((37:ℕ)):ℝ) ≤ (2201035/524288) := imul_nn (2191925/524288) (2201035/524288) hT hL37 (by norm_num)
  have hd37 := dtrig _ (2145/512) (4555/524288) (by norm_num) hx37
  have hc37 : (-126738167/250000000) ≤ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ≤ (-4918800523/10000000000) := cos_encl2 _ (2145/512) (isub (-126738167/250000000) (-4918800523/10000000000) (imul_py (-998851569/2000000000) (-2497034679/5000000000) pt277.1 hd37.1 (by norm_num)) (imul_nx (-15053767/2000000000) (15053767/2000000000) pt277.2 hd37.2 (by norm_num)) (by norm_num))
  have hs37 : (-4353478357/5000000000) ≤ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ≤ (-861984979/1000000000) := sin_encl2 _ (2145/512) (iadd (-4353478357/5000000000) (-861984979/1000000000) (imul_py (-541472921/625000000) (-1082904971/1250000000) pt277.2 hd37.1 (by norm_num)) (imul_nx (-21694989/5000000000) (21694989/5000000000) pt277.1 hd37.2 (by norm_num)) (by norm_num))
  have hr37 : (-405121641/5000000000) ≤ rr 37 σ t ∧ rr 37 σ t ≤ (-6055787/78125000) := imul_px (-405121641/5000000000) (-6055787/78125000) hp37 hc37 (by norm_num)
  have hi37 : (-347899993/2500000000) ≤ ii 37 σ t ∧ ii 37 σ t ≤ (-16979741/125000000) := imul_px (-347899993/2500000000) (-16979741/125000000) hp37 hs37 (by norm_num)
  have hS37 : (-11233735797/2500000000) ≤ SR 37 σ t ∧ SR 37 σ t ≤ (-43640852839/10000000000) := SR_step 36 hS36 hr37 (by norm_num)
  have hI37 : (10790101027/10000000000) ≤ SI 37 σ t ∧ SI 37 σ t ≤ (12123281503/10000000000) := SI_step 36 hI36 hi37 (by norm_num)
  have hL38 := logb38
  have hp38 : (1304021/8388608) ≤ (((38:ℕ)):ℝ)^(-σ) ∧ (((38:ℕ)):ℝ)^(-σ) ≤ (1322685/8388608) := rpow_mid 38 (by norm_num) rp423 rp424 h1 h2
  have hx38 : (4416227/1048576) ≤ t * Real.log (((38:ℕ)):ℝ) ∧ t * Real.log (((38:ℕ)):ℝ) ≤ (4434205/1048576) := imul_nn (4416227/1048576) (4434205/1048576) hT hL38 (by norm_num)
  have hd38 := dtrig _ (8643/2048) (8989/1048576) (by norm_num) hx38
  have hc38 : (-4800981649/10000000000) ≤ Real.cos (t * Real.log (((38:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((38:ℕ)):ℝ)) ≤ (-290606653/625000000) := cos_encl2 _ (8643/2048) (isub (-4800981649/10000000000) (-290606653/625000000) (imul_py (-2362715433/5000000000) (-4725257231/10000000000) pt278.1 hd38.1 (by norm_num)) (imul_nx (-75550783/10000000000) (75550783/10000000000) pt278.2 hd38.2 (by norm_num)) (by norm_num))
  have hs38 : (-4426792409/5000000000) ≤ Real.sin (t * Real.log (((38:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((38:ℕ)):ℝ)) ≤ (-877224273/1000000000) := sin_encl2 _ (8643/2048) (iadd (-4426792409/5000000000) (-877224273/1000000000) (imul_py (-8813075691/10000000000) (-8812751857/10000000000) pt278.2 hd38.1 (by norm_num)) (imul_nx (-40509127/10000000000) (40509127/10000000000) pt278.1 hd38.2 (by norm_num)) (by norm_num))
  have hr38 : (-757001211/10000000000) ≤ rr 38 σ t ∧ rr 38 σ t ≤ (-144560691/2000000000) := imul_px (-757001211/10000000000) (-144560691/2000000000) hp38 hc38 (by norm_num)
  have hi38 : (-1396000843/10000000000) ≤ ii 38 σ t ∧ ii 38 σ t ≤ (-681828781/5000000000) := imul_px (-1396000843/10000000000) (-681828781/5000000000) hp38 hs38 (by norm_num)
  have hS38 : (-45691944399/10000000000) ≤ SR 38 σ t ∧ SR 38 σ t ≤ (-22181828147/5000000000) := SR_step 37 hS37 hr38 (by norm_num)
  have hI38 : (1174262523/1250000000) ≤ SI 38 σ t ∧ SI 38 σ t ≤ (10759623941/10000000000) := SI_step 37 hI37 hi38 (by norm_num)
  have e1 := imul_nx (21661941549/10000000000) (5622250971/2500000000) hM hS38 (by norm_num)
  have e2 := imul_nn (10876606619/10000000000) (781753927/625000000) hT hI38 (by norm_num)
  have e3 := icmul (-14383023009/5000000000) (-2746653129/1000000000) (((38:ℕ)):ℝ) (by positivity) hr38 (by norm_num)
  have hPR : (75450043/200000000) ≤ PRe 38 σ t ∧ PRe 38 σ t ≤ (3765267713/5000000000) := iadd (75450043/200000000) (3765267713/5000000000) (iadd (4067318521/1250000000) (8749266679/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-13279221341/2500000000) (-25682397901/5000000000) hT hS38 (by norm_num)
  have f2 := imul_py (-5295752409/10000000000) (-229348149/500000000) hM hI38 (by norm_num)
  have f3 := icmul (-26524016017/5000000000) (-12954746839/2500000000) (((38:ℕ)):ℝ) (by positivity) hi38 (by norm_num)
  have hPI : (822266243/2500000000) ≤ PIm 38 σ t ∧ PIm 38 σ t ≤ (6978988641/10000000000) := isub (822266243/2500000000) (6978988641/10000000000) (isub (-3033120149/625000000) (-46069043393/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (75450043/200000000)^2 ≤ PRe 38 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (822266243/2500000000)^2 ≤ PIm 38 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 38 σ t (65/128) (131/256) (93/80) (1322685/8388608) (75450043/200000000) (822266243/2500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp38.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx7 (σ t : ℝ) (h1 : (131/256) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (741/640) ≤ t) (h4 : t ≤ (93/80)) : ZC σ t := by
  refine ⟨31, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (741/640) ≤ t ∧ t ≤ (93/80) := ⟨h3, h4⟩
  have hM : (-125/256) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11767313/16777216) := rpow_mid 2 (by norm_num) rp365 rp366 h1 h2
  have hx2 : (420759/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (422505/524288) := imul_nn (420759/524288) (422505/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1647/2048) (873/524288) (by norm_num) hx2
  have hc2 : (692487937/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (347443791/500000000) := cos_encl2 _ (1647/2048) (isub (692487937/1000000000) (347443791/500000000) (imul_nn (3468436393/5000000000) (1734220601/2500000000) pt242.1 hd2.1 (by norm_num)) (imul_px (-1499177/1250000000) (1499177/1250000000) pt242.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3595596559/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (288572181/400000000) := sin_encl2 _ (1647/2048) (iadd (3595596559/5000000000) (288572181/400000000) (imul_nn (1800685957/2500000000) (1440550763/2000000000) pt242.2 hd2.1 (by norm_num)) (imul_px (-1155071/1000000000) (1155071/1000000000) pt242.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4843881881/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (487384777/1000000000) := imul_nn (4843881881/10000000000) (487384777/1000000000) hp2 hc2 (by norm_num)
  have hi2 : (628770701/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (5060015883/10000000000) := imul_nn (628770701/1250000000) (5060015883/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (14843881881/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1487384777/1000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (628770701/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (5060015883/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9562427/16777216) := rpow_mid 3 (by norm_num) rp367 rp368 h1 h2
  have hx3 : (1333465/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1339175/1048576) := imul_nn (1333465/1048576) (1339175/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1305/1024) (2855/1048576) (by norm_num) hx3
  have hc3 : (2894570157/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (736665381/2500000000) := cos_encl2 _ (1305/1024) (isub (2894570157/10000000000) (736665381/2500000000) (imul_nn (2920610427/10000000000) (1460310627/5000000000) pt243.1 hd3.1 (by norm_num)) (imul_px (-2604027/1000000000) (2604027/1000000000) pt243.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4778002973/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (598246599/625000000) := sin_encl2 _ (1305/1024) (iadd (4778002973/5000000000) (598246599/625000000) (imul_nn (9563958039/10000000000) (9563993491/10000000000) pt243.2 hd3.1 (by norm_num)) (imul_px (-7952093/10000000000) (7952093/10000000000) pt243.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1642738079/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (839747063/5000000000) := imul_nn (1642738079/10000000000) (839747063/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (542326287/1000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5455674583/10000000000) := imul_nn (542326287/1000000000) (5455674583/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (412165499/250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (2069167737/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (5226714239/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (5257845233/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8253433/16777216) := rpow_mid 4 (by norm_num) rp369 rp370 h1 h2
  have hx4 : (420759/262144) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (422505/262144) := imul_nn (420759/262144) (422505/262144) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1647/1024) (873/262144) (by norm_num) hx4
  have hc4 : (-40921127/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-6853033/200000000) := cos_encl2 _ (1647/1024) (isub (-40921127/1000000000) (-6853033/200000000) (imul_py (-375932503/10000000000) (-375930417/10000000000) pt244.1 hd4.1 (by norm_num)) (imul_px (-33278767/10000000000) (33278767/10000000000) pt244.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (2497905971/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4997091591/5000000000) := sin_encl2 _ (1647/1024) (iadd (2497905971/2500000000) (4997091591/5000000000) (imul_nn (4996437913/5000000000) (249823281/250000000) pt244.2 hd4.1 (by norm_num)) (imul_nx (-625971/5000000000) (625971/5000000000) pt244.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-201308597/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-20956827/1250000000) := imul_px (-201308597/10000000000) (-20956827/1250000000) hp4 hc4 (by norm_num)
  have hi4 : (4888760547/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4916567879/10000000000) := imul_nn (4888760547/10000000000) (4916567879/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (16285311363/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (204821091/125000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (613687561/400000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3086451669/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7362817/16777216) := rpow_mid 5 (by norm_num) rp371 rp372 h1 h2
  have hx5 : (15265/8192) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (15327/8192) := imul_nn (15265/8192) (15327/8192) hT hL5 (by norm_num)
  have hd5 := dtrig _ (239/128) (31/8192) (by norm_num) hx5
  have hc5 : (-2956898231/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2884493773/10000000000) := cos_encl2 _ (239/128) (isub (-2956898231/10000000000) (-2884493773/10000000000) (imul_py (-2920706459/10000000000) (-584137109/2000000000) pt245.1 hd5.1 (by norm_num)) (imul_px (-9047943/2500000000) (9047943/2500000000) pt245.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (597052907/625000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (191500399/200000000) := sin_encl2 _ (239/128) (iadd (597052907/625000000) (191500399/200000000) (imul_nn (9563898991/10000000000) (9563967471/10000000000) pt245.2 hd5.1 (by norm_num)) (imul_nx (-11052479/10000000000) (11052479/10000000000) pt245.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-324414679/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1257949071/10000000000) := imul_px (-324414679/2500000000) (-1257949071/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (4166067027/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (840414997/2000000000) := imul_nn (4166067027/10000000000) (840414997/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (14987652647/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (15127738209/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (4877064013/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1963433333/1000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1676739/4194304) := rpow_mid 6 (by norm_num) rp373 rp374 h1 h2
  have hx6 : (2175067/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2184101/1048576) := imul_nn (2175067/1048576) (2184101/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4257/2048) (4517/1048576) (by norm_num) hx6
  have hc6 : (-980069977/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-120625547/250000000) := cos_encl2 _ (4257/2048) (isub (-980069977/2000000000) (-120625547/250000000) (imul_py (-2431354221/5000000000) (-4862663323/10000000000) pt246.1 hd6.1 (by norm_num)) (imul_px (-37641443/10000000000) (37641443/10000000000) pt246.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (871705301/1000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4379514361/5000000000) := sin_encl2 _ (4257/2048) (iadd (871705301/1000000000) (4379514361/5000000000) (imul_nn (1092250041/1250000000) (2184520351/2500000000) pt246.2 hd6.1 (by norm_num)) (imul_nx (-10473659/5000000000) (10473659/5000000000) pt246.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1958991949/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-239427987/1250000000) := imul_px (-1958991949/10000000000) (-239427987/1250000000) hp6 hc6 (by norm_num)
  have hi6 : (692094339/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3501559511/10000000000) := imul_nn (692094339/2000000000) (3501559511/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (6514330349/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (13212314313/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (22968727747/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (23135892841/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1549557/4194304) := rpow_mid 7 (by norm_num) rp375 rp376 h1 h2
  have hx7 : (1180973/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1186003/524288) := imul_nn (1180973/524288) (1186003/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4623/2048) (2515/524288) (by norm_num) hx7
  have hc7 : (-6375657341/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1260275951/2000000000) := cos_encl2 _ (4623/2048) (isub (-6375657341/10000000000) (-1260275951/2000000000) (imul_py (-6338555013/10000000000) (-6338482083/10000000000) pt247.1 hd7.1 (by norm_num)) (imul_px (-4637791/1250000000) (4637791/1250000000) pt247.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (7704019951/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (776492081/1000000000) := sin_encl2 _ (4623/2048) (iadd (7704019951/10000000000) (776492081/1000000000) (imul_nn (1546885177/2000000000) (1933628719/2500000000) pt247.2 hd7.1 (by norm_num)) (imul_nx (-15202967/5000000000) (15202967/5000000000) pt247.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-294430389/1250000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1155185749/5000000000) := imul_px (-294430389/1250000000) (-1155185749/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (353080373/1250000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2868697023/10000000000) := imul_nn (353080373/1250000000) (2868697023/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (5336608793/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2180388563/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (25793370731/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3250573733/1250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2894423/8388608) := rpow_mid 8 (by norm_num) rp377 rp378 h1 h2
  have hx8 : (2524555/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2535029/1048576) := imul_nn (2524555/1048576) (2535029/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4941/2048) (5237/1048576) (by norm_num) hx8
  have hc8 : (-936463873/1250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7425080627/10000000000) := cos_encl2 _ (4941/2048) (isub (-936463873/1250000000) (-7425080627/10000000000) (imul_py (-7458442317/10000000000) (-3729174647/5000000000) pt248.1 hd8.1 (by norm_num)) (imul_px (-33268667/10000000000) (33268667/10000000000) pt248.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (6623870493/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (6698454349/10000000000) := sin_encl2 _ (4941/2048) (iadd (6623870493/10000000000) (6698454349/10000000000) (imul_nn (6661120881/10000000000) (6661203961/10000000000) pt248.2 hd8.1 (by norm_num)) (imul_nx (-9312597/2500000000) (9312597/2500000000) pt248.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1292477881/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2541237307/10000000000) := imul_px (-1292477881/5000000000) (-2541237307/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (453404553/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2311248819/10000000000) := imul_nn (453404553/2000000000) (2311248819/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (126379091/156250000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (2090176377/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (3507549187/1250000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (28315838683/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5450249/16777216) := rpow_mid 9 (by norm_num) rp379 rp380 h1 h2
  have hx9 : (1333775/524288) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1339377/524288) := imul_nn (1333775/524288) (1339377/524288) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5221/2048) (2801/524288) (by norm_num) hx9
  have hc9 : (-1040818199/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8266778249/10000000000) := cos_encl2 _ (5221/2048) (isub (-1040818199/1250000000) (-8266778249/10000000000) (imul_py (-8296721123/10000000000) (-4148301359/5000000000) pt249.1 hd9.1 (by norm_num)) (imul_px (-29824469/10000000000) (29824469/10000000000) pt249.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (5538105299/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (5626835161/10000000000) := sin_encl2 _ (5221/2048) (iadd (5538105299/10000000000) (5626835161/10000000000) (imul_nn (1116486079/2000000000) (1116502013/2000000000) pt249.2 hd9.1 (by norm_num)) (imul_nx (-5540637/1250000000) (5540637/1250000000) pt249.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2704962897/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2662593143/10000000000) := imul_px (-2704962897/10000000000) (-2662593143/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (1783732519/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (913967273/5000000000) := imul_nn (1783732519/10000000000) (913967273/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (5383298927/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1139622473/2000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (5968825203/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (30143773229/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1291045/4194304) := rpow_mid 10 (by norm_num) rp381 rp382 h1 h2
  have hx10 : (2795463/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2806841/1048576) := imul_nn (2795463/1048576) (2806841/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5471/2048) (5689/1048576) (by norm_num) hx10
  have hc10 : (-4469665569/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8890037741/10000000000) := cos_encl2 _ (5471/2048) (isub (-4469665569/5000000000) (-8890037741/10000000000) (imul_py (-8914750043/10000000000) (-2228654709/2500000000) pt250.1 hd10.1 (by norm_num)) (imul_px (-4916219/2000000000) (4916219/2000000000) pt250.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (896453113/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (572383171/1250000000) := sin_encl2 _ (5471/2048) (iadd (896453113/2000000000) (572383171/1250000000) (imul_nn (36245057/80000000) (566337351/1250000000) pt250.2 hd10.1 (by norm_num)) (imul_nx (-302291/62500000) (302291/62500000) pt250.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-1375803801/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-542385893/2000000000) := imul_px (-1375803801/5000000000) (-542385893/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (273465387/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (176184757/1250000000) := imul_nn (273465387/2000000000) (176184757/1250000000) hp10 hs10 (by norm_num)
  have hS10 : (105267653/400000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (29861829/100000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (624229059/200000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (6310650257/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (1229589/4194304) := rpow_mid 11 (by norm_num) rp383 rp384 h1 h2
  have hx11 : (1455383/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1461481/524288) := imul_nn (1455383/524288) (1461481/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5697/2048) (3049/524288) (by norm_num) hx11
  have hc11 : (-37519839/40000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-9338844273/10000000000) := cos_encl2 _ (5697/2048) (isub (-37519839/40000000) (-9338844273/10000000000) (imul_py (-9359481147/10000000000) (-2339830719/2500000000) pt251.1 hd11.1 (by norm_num)) (imul_px (-20478603/10000000000) (20478603/10000000000) pt251.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (433361213/1250000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (357580949/1000000000) := sin_encl2 _ (5697/2048) (iadd (433361213/1250000000) (357580949/1000000000) (imul_nn (3521319823/10000000000) (3521379371/10000000000) pt251.2 hd11.1 (by norm_num)) (imul_nx (-54430119/10000000000) (54430119/10000000000) pt251.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2749799569/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2712219399/10000000000) := imul_px (-2749799569/10000000000) (-2712219399/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (503433039/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1048273091/10000000000) := imul_nn (503433039/5000000000) (1048273091/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (-29527061/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (273963501/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (8054579757/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4075190547/1250000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (588021/2097152) := rpow_mid 12 (by norm_num) rp385 rp386 h1 h2
  have hx12 : (1508335/524288) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1514513/524288) := imul_nn (1508335/524288) (1514513/524288) hT hL12 (by norm_num)
  have hd12 := dtrig _ (369/128) (3089/524288) (by norm_num) hx12
  have hc12 : (-1936421157/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-301618237/312500000) := cos_encl2 _ (369/128) (isub (-1936421157/2000000000) (-301618237/312500000) (imul_py (-9667028579/10000000000) (-966686079/1000000000) pt252.1 hd12.1 (by norm_num)) (imul_px (-7538603/5000000000) (7538603/5000000000) pt252.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (62550363/250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (523194267/2000000000) := sin_encl2 _ (369/128) (iadd (62550363/250000000) (523194267/2000000000) (imul_nn (2558970719/10000000000) (79969223/312500000) pt252.2 hd12.1 (by norm_num)) (imul_nx (-56956199/10000000000) (56956199/10000000000) pt252.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-339346023/1250000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-670030363/2500000000) := imul_px (-339346023/1250000000) (-670030363/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (694763069/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (73349289/1000000000) := imul_nn (694763069/10000000000) (73349289/1000000000) hp12 hs12 (by norm_num)
  have hS12 : (-708219107/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-2406157951/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (32913082097/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (16667508633/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4515381/16777216) := rpow_mid 13 (by norm_num) rp387 rp388 h1 h2
  have hx13 : (778415/262144) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (781649/262144) := imul_nn (778415/262144) (781649/262144) hT hL13 (by norm_num)
  have hd13 := dtrig _ (3047/1024) (1617/262144) (by norm_num) hx13
  have hc13 : (-1974543587/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9852144437/10000000000) := cos_encl2 _ (3047/1024) (isub (-1974543587/2000000000) (-9852144437/10000000000) (imul_py (-9862525001/10000000000) (-9862337371/10000000000) pt253.1 hd13.1 (by norm_num)) (imul_px (-5096467/5000000000) (5096467/5000000000) pt253.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (397896453/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (214161071/1250000000) := sin_encl2 _ (3047/1024) (iadd (397896453/2500000000) (214161071/1250000000) (imul_nn (1652421471/10000000000) (1652452909/10000000000) pt253.2 hd13.1 (by norm_num)) (imul_nx (-60835659/10000000000) (60835659/10000000000) pt253.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-1328560203/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1312573023/5000000000) := imul_px (-1328560203/5000000000) (-1312573023/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (8481697/200000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (28819407/625000000) := imul_nn (8481697/200000000) (28819407/625000000) hp13 hs13 (by norm_num)
  have hS13 : (-2744998417/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-5031303997/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (33337166947/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (16898063889/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4347353/16777216) := rpow_mid 14 (by norm_num) rp389 rp390 h1 h2
  have hx14 : (3203549/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3216931/1048576) := imul_nn (3203549/1048576) (3216931/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (3135/1024) (6691/1048576) (by norm_num) hx14
  have hc14 : (-4986532757/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9962655001/10000000000) := cos_encl2 _ (3135/1024) (isub (-4986532757/5000000000) (-9962655001/10000000000) (imul_py (-4983980863/5000000000) (-9967758789/10000000000) pt254.1 hd14.1 (by norm_num)) (imul_px (-1275947/2500000000) (1275947/2500000000) pt254.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (23006709/312500000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (863442797/10000000000) := sin_encl2 _ (3135/1024) (iadd (23006709/312500000) (863442797/10000000000) (imul_nn (3999103/50000000) (159967377/2000000000) pt254.2 hd14.1 (by norm_num)) (imul_nx (-7950739/1250000000) (7950739/1250000000) pt254.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-323030623/1250000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-2555068929/10000000000) := imul_px (-323030623/1250000000) (-2555068929/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (188813049/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (223737397/10000000000) := imul_nn (188813049/10000000000) (223737397/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-4037120909/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-3793186463/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (8381494999/2500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (1360794607/400000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1049137/4194304) := rpow_mid 15 (by norm_num) rp391 rp392 h1 h2
  have hx15 : (3287385/1048576) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (3301031/1048576) := imul_nn (3287385/1048576) (3301031/1048576) hT hL15 (by norm_num)
  have hd15 := dtrig _ (3217/1024) (6823/1048576) (by norm_num) hx15
  have hc15 : (-500000029/500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-4999893859/5000000000) := cos_encl2 _ (3217/1024) (isub (-500000029/500000000) (-4999893859/5000000000) (imul_py (-1) (-4999894149/5000000000) pt255.1 hd15.1 (by norm_num)) (imul_nx (-29/500000000) (29/500000000) pt255.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (-65158289/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (4061257/625000000) := sin_encl2 _ (3217/1024) (iadd (-65158289/10000000000) (4061257/625000000) (imul_py (-8909/1000000000) (-89087/10000000000) pt255.2 hd15.1 (by norm_num)) (imul_nx (-65069199/10000000000) (65069199/10000000000) pt255.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-1250668837/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-618740447/2500000000) := imul_px (-1250668837/5000000000) (-618740447/2500000000) hp15 hc15 (by norm_num)
  have hi15 : (-1018643/625000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (406343/250000000) := imul_px (-1018643/625000000) (406343/250000000) hp15 hs15 (by norm_num)
  have hS15 : (-2643894873/2500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-5030667357/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (8377420427/2500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (6807223779/2000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2030109/8388608) := rpow_mid 16 (by norm_num) rp393 rp394 h1 h2
  have hx16 : (3366073/1048576) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3380039/1048576) := imul_nn (3366073/1048576) (3380039/1048576) hT hL16 (by norm_num)
  have hd16 := dtrig _ (1647/512) (6983/1048576) (by norm_num) hx16
  have hc16 : (-9976738463/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-9966510319/10000000000) := cos_encl2 _ (1647/512) (isub (-9976738463/10000000000) (-9966510319/10000000000) (imul_py (-9971734951/10000000000) (-9971513831/10000000000) pt256.1 hd16.1 (by norm_num)) (imul_nx (-625439/1250000000) (625439/1250000000) pt256.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-408870189/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-342455011/5000000000) := sin_encl2 _ (1647/512) (iadd (-408870189/5000000000) (-342455011/5000000000) (imul_py (-751333531/10000000000) (-751316869/10000000000) pt256.2 hd16.1 (by norm_num)) (imul_nx (-66406847/10000000000) (66406847/10000000000) pt256.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-1207224521/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-477197879/2000000000) := imul_px (-1207224521/5000000000) (-477197879/2000000000) hp16 hc16 (by norm_num)
  have hi16 : (-197899593/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-20495991/1250000000) := imul_px (-197899593/10000000000) (-20495991/1250000000) hp16 hs16 (by norm_num)
  have hS16 : (-6495014267/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-12447324109/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (6662356423/2000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (33872150967/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3892865/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3936193/16777216) := rpow_mid 17 (by norm_num) rp395 rp396 h1 h2
  have hx17 : (3439675/1048576) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (3453893/1048576) := imul_nn (3439675/1048576) (3453893/1048576) hT hL17 (by norm_num)
  have hd17 := dtrig _ (1683/512) (7109/1048576) (by norm_num) hx17
  have hc17 : (-990414189/1000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-2471063237/2500000000) := cos_encl2 _ (1683/512) (isub (-990414189/1000000000) (-2471063237/2500000000) (imul_py (-1978862223/2000000000) (-9894083723/10000000000) pt257.1 hd17.1 (by norm_num)) (imul_nx (-393231/400000000) (393231/400000000) pt257.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-303423453/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-276584719/2000000000) := sin_encl2 _ (1683/512) (iadd (-303423453/2000000000) (-276584719/2000000000) (imul_py (-1450037093/10000000000) (-1450003767/10000000000) pt257.2 hd17.1 (by norm_num)) (imul_nx (-16770043/2500000000) (16770043/2500000000) pt257.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-580916017/2500000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-1146735619/5000000000) := imul_px (-580916017/2500000000) (-1146735619/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (-355939053/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-320883683/10000000000) := imul_px (-355939053/10000000000) (-320883683/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (-7656846301/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-14740795347/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (16477921531/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (8387816821/2500000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (118119/524288) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3822731/16777216) := rpow_mid 18 (by norm_num) rp397 rp398 h1 h2
  have hx18 : (877267/262144) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (880941/262144) := imul_nn (877267/262144) (880941/262144) hT hL18 (by norm_num)
  have hd18 := dtrig _ (1717/512) (1837/262144) (by norm_num) hx18
  have hc18 : (-2447755561/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9761302601/10000000000) := cos_encl2 _ (1717/512) (isub (-2447755561/2500000000) (-9761302601/10000000000) (imul_py (-9776282443/10000000000) (-4888021201/5000000000) pt258.1 hd18.1 (by norm_num)) (imul_nx (-14739801/10000000000) (14739801/10000000000) pt258.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-1085955327/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-81393699/400000000) := sin_encl2 _ (1717/512) (iadd (-1085955327/5000000000) (-81393699/400000000) (imul_py (-525850597/2500000000) (-2103350741/10000000000) pt258.2 hd18.1 (by norm_num)) (imul_nx (-34254133/5000000000) (34254133/5000000000) pt258.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-17847273/80000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-549791003/2500000000) := imul_px (-17847273/80000000) (-549791003/2500000000) hp18 hc18 (by norm_num)
  have hi18 : (-494875323/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-45843803/1000000000) := imul_px (-494875323/10000000000) (-45843803/1000000000) hp18 hs18 (by norm_num)
  have hS18 : (-17544601727/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-16939959359/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (32460967739/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (16546414627/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (229743/1048576) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (232401/1048576) := rpow_mid 19 (by norm_num) rp399 rp400 h1 h2
  have hx19 : (3574709/1048576) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (3589195/1048576) := imul_nn (3574709/1048576) (3589195/1048576) hT hL19 (by norm_num)
  have hd19 := dtrig _ (1749/512) (7243/1048576) (by norm_num) hx19
  have hc19 : (-9644535919/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9606868997/10000000000) := cos_encl2 _ (1749/512) (isub (-9644535919/10000000000) (-9606868997/10000000000) (imul_py (-4812908639/5000000000) (-4812793819/5000000000) pt259.1 hd19.1 (by norm_num)) (imul_nx (-18718641/10000000000) (18718641/10000000000) pt259.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-694101357/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2643360821/10000000000) := sin_encl2 _ (1749/512) (iadd (-694101357/2500000000) (-2643360821/10000000000) (imul_py (-54198309/200000000) (-2709850799/10000000000) pt259.2 hd19.1 (by norm_num)) (imul_nx (-33244989/5000000000) (33244989/5000000000) pt259.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-427513083/2000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1052432491/5000000000) := imul_px (-427513083/2000000000) (-1052432491/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (-307674121/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-579160351/10000000000) := imul_px (-307674121/5000000000) (-579160351/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-9841083571/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-19044824341/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (31845619497/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (32513668903/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (1789971/8388608) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1811043/8388608) := rpow_mid 20 (by norm_num) rp401 rp402 h1 h2
  have hx20 : (3636981/1048576) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (3651851/1048576) := imul_nn (3636981/1048576) (3651851/1048576) hT hL20 (by norm_num)
  have hd20 := dtrig _ (3559/1024) (7435/1048576) (by norm_num) hx20
  have hc20 : (-9470652261/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-4711963207/5000000000) := cos_encl2 _ (3559/1024) (isub (-9470652261/10000000000) (-4711963207/5000000000) (imul_py (-9447408083/10000000000) (-295224081/312500000) pt260.1 hd20.1 (by norm_num)) (imul_nx (-11622089/5000000000) (11622089/5000000000) pt260.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-3345169999/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-16055563/50000000) := sin_encl2 _ (3559/1024) (iadd (-3345169999/10000000000) (-16055563/50000000) (imul_py (-409772813/1250000000) (-655620019/2000000000) pt260.2 hd20.1 (by norm_num)) (imul_nx (-13397499/2000000000) (13397499/2000000000) pt260.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-127790559/625000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-402177691/2000000000) := imul_px (-127790559/625000000) (-402177691/2000000000) hp20 hc20 (by norm_num)
  have hi20 : (-722199287/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-685190967/10000000000) := imul_px (-722199287/10000000000) (-685190967/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-10863408043/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-5263928199/2500000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (3112342021/1000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1989279871/625000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3491003/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1766387/8388608) := rpow_mid 21 (by norm_num) rp403 rp404 h1 h2
  have hx21 : (3696215/1048576) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (3711401/1048576) := imul_nn (3696215/1048576) (3711401/1048576) hT hL21 (by norm_num)
  have hd21 := dtrig _ (3617/1024) (7593/1048576) (by norm_num) hx21
  have hc21 : (-4637125767/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9218863423/10000000000) := cos_encl2 _ (3617/1024) (isub (-4637125767/5000000000) (-9218863423/10000000000) (imul_py (-9246678693/10000000000) (-1155804533/1250000000) pt261.1 hd21.1 (by norm_num)) (imul_nx (-27572841/10000000000) (27572841/10000000000) pt261.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-968675993/2500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-935172283/2500000000) := sin_encl2 _ (3617/1024) (iadd (-968675993/2500000000) (-935172283/2500000000) (imul_py (-951936617/2500000000) (-951911659/2500000000) pt261.2 hd21.1 (by norm_num)) (imul_nx (-1046211/156250000) (1046211/156250000) pt261.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-1952876729/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-1918261043/10000000000) := imul_px (-1952876729/10000000000) (-1918261043/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-407947703/5000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-778362571/10000000000) := imul_px (-407947703/5000000000) (-778362571/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-4735938563/2000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-22973973839/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (7576881201/2500000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (6210023073/2000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3408261/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (862417/4194304) := rpow_mid 22 (by norm_num) rp405 rp406 h1 h2
  have hx22 : (3752369/1048576) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (3767887/1048576) := imul_nn (3752369/1048576) (3767887/1048576) hT hL22 (by norm_num)
  have hd22 := dtrig _ (459/128) (7759/1048576) (by norm_num) hx22
  have hc22 : (-4530366549/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-281152171/312500000) := cos_encl2 _ (459/128) (isub (-4530366549/5000000000) (-281152171/312500000) (imul_py (-9028924877/10000000000) (-9028677693/10000000000) pt262.1 hd22.1 (by norm_num)) (imul_nx (-31808221/10000000000) (31808221/10000000000) pt262.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-4365474457/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-2115868323/5000000000) := sin_encl2 _ (459/128) (iadd (-4365474457/10000000000) (-2115868323/5000000000) (imul_py (-2149332197/5000000000) (-4298546709/10000000000) pt262.2 hd22.1 (by norm_num)) (imul_nx (-66810063/10000000000) (66810063/10000000000) pt262.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-1863033833/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-913848857/5000000000) := imul_px (-1863033833/10000000000) (-913848857/5000000000) hp22 hc22 (by norm_num)
  have hi22 : (-448806213/5000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-107458703/1250000000) := imul_px (-448806213/5000000000) (-107458703/1250000000) hp22 hs22 (by norm_num)
  have hS22 : (-3192840831/1250000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-24801671553/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (14704956189/5000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (30190445741/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3331031/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (3372085/16777216) := rpow_mid 23 (by norm_num) rp407 rp408 h1 h2
  have hx23 : (951665/262144) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (955535/262144) := imul_nn (951665/262144) (955535/262144) hT hL23 (by norm_num)
  have hd23 := dtrig _ (3725/1024) (1935/262144) (by norm_num) hx23
  have hc23 : (-4414789773/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-8759068411/10000000000) := cos_encl2 _ (3725/1024) (isub (-4414789773/5000000000) (-8759068411/10000000000) (imul_py (-2198610943/2500000000) (-1758840837/2000000000) pt263.1 hd23.1 (by norm_num)) (imul_nx (-17567887/5000000000) (17567887/5000000000) pt263.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-482493233/1000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-2347485673/5000000000) := sin_encl2 _ (3725/1024) (iadd (-482493233/1000000000) (-2347485673/5000000000) (imul_py (-4760016677/10000000000) (-4759886999/10000000000) pt263.2 hd23.1 (by norm_num)) (imul_nx (-64915653/10000000000) (64915653/10000000000) pt263.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-887337111/5000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-434767133/2500000000) := imul_px (-887337111/5000000000) (-434767133/2500000000) hp23 hc23 (by norm_num)
  have hi23 : (-193954491/2000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-932162707/10000000000) := imul_px (-193954491/2000000000) (-932162707/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (-2731740087/1000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-5308148017/2000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (28440139923/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (14629141517/5000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (407341/2097152) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (206215/1048576) := rpow_mid 24 (by norm_num) rp409 rp410 h1 h2
  have hx24 : (120571/32768) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (121061/32768) := imul_nn (120571/32768) (121061/32768) hT hL24 (by norm_num)
  have hd24 := dtrig _ (7551/2048) (245/32768) (by norm_num) hx24
  have hc24 : (-8587887557/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (-8510072779/10000000000) := cos_encl2 _ (7551/2048) (isub (-8587887557/10000000000) (-8510072779/10000000000) (imul_py (-66789841/78125000) (-534303793/625000000) pt264.1 hd24.1 (by norm_num)) (imul_nx (-38787909/10000000000) (38787909/10000000000) pt264.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24 : (-5251683957/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (-5123699019/10000000000) := sin_encl2 _ (7551/2048) (iadd (-5251683957/10000000000) (-5123699019/10000000000) (imul_py (-5187763991/10000000000) (-1037523797/2000000000) pt264.2 hd24.1 (by norm_num)) (imul_nx (-31959983/5000000000) (31959983/5000000000) pt264.1 hd24.2 (by norm_num)) (by norm_num))
  have hr24 : (-1688910707/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (-6611827/40000000) := imul_px (-1688910707/10000000000) (-6611827/40000000) hp24 hc24 (by norm_num)
  have hi24 : (-258201601/2500000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (-995203343/10000000000) := imul_px (-258201601/2500000000) (-995203343/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (-29006311577/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (-5638739367/2000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (27407333519/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (28263079691/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (3190853/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (6311/32768) := rpow_mid 25 (by norm_num) rp411 rp412 h1 h2
  have hx25 : (15265/4096) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (15327/4096) := imul_nn (15265/4096) (15327/4096) hT hL25 (by norm_num)
  have hd25 := dtrig _ (239/64) (31/4096) (by norm_num) hx25
  have hc25 : (-4168088487/5000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (-8251375001/10000000000) := cos_encl2 _ (239/64) (isub (-4168088487/5000000000) (-8251375001/10000000000) (imul_py (-8293894757/10000000000) (-4146828609/5000000000) pt265.1 hd25.1 (by norm_num)) (imul_nx (-42282217/10000000000) (42282217/10000000000) pt265.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25 : (-564947949/1000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (-5523777131/10000000000) := sin_encl2 _ (239/64) (iadd (-564947949/1000000000) (-5523777131/10000000000) (imul_py (-5586708313/10000000000) (-1396637077/2500000000) pt265.2 hd25.1 (by norm_num)) (imul_nx (-62771177/10000000000) (62771177/10000000000) pt265.1 hd25.2 (by norm_num)) (by norm_num))
  have hr25 : (-401379493/2500000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (-784663101/5000000000) := imul_px (-401379493/2500000000) (-784663101/5000000000) hp25 hc25 (by norm_num)
  have hi25 : (-1088069613/10000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (-262641323/2500000000) := imul_px (-1088069613/10000000000) (-262641323/2500000000) hp25 hs25 (by norm_num)
  have hS25 : (-30611829549/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (-29763023037/10000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (13159631953/5000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (27212514399/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (3126971/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (791757/4194304) := rpow_mid 26 (by norm_num) rp413 rp414 h1 h2
  have hx26 : (3955263/1048576) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (3971521/1048576) := imul_nn (3955263/1048576) (3971521/1048576) hT hL26 (by norm_num)
  have hd26 := dtrig _ (7741/2048) (8129/1048576) (by norm_num) hx26
  have hc26 : (-1009740423/1250000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-7985312787/10000000000) := cos_encl2 _ (7741/2048) (isub (-1009740423/1250000000) (-7985312787/10000000000) (imul_py (-8031738763/10000000000) (-125492147/156250000) pt266.1 hd26.1 (by norm_num)) (imul_nx (-46184621/10000000000) (46184621/10000000000) pt266.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26 : (-376232013/625000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (-5895002383/10000000000) := sin_encl2 _ (7741/2048) (iadd (-376232013/625000000) (-5895002383/10000000000) (imul_py (-5957446807/10000000000) (-744658473/1250000000) pt266.2 hd26.1 (by norm_num)) (imul_nx (-62265401/10000000000) (62265401/10000000000) pt266.1 hd26.2 (by norm_num)) (by norm_num))
  have hr26 : (-381216549/2500000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-1488318533/10000000000) := imul_px (-381216549/2500000000) (-1488318533/10000000000) hp26 hc26 (by norm_num)
  have hi26 : (-1136338539/10000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (-274680577/2500000000) := imul_px (-1136338539/10000000000) (-274680577/2500000000) hp26 hs26 (by norm_num)
  have hS26 : (-6427339149/2000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (-3125134157/1000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (25182925367/10000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (26113792091/10000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (3066709/16777216) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (3106451/16777216) := rpow_mid 27 (by norm_num) rp415 rp416 h1 h2
  have hx27 : (4001325/1048576) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (4017619/1048576) := imul_nn (4001325/1048576) (4017619/1048576) hT hL27 (by norm_num)
  have hd27 := dtrig _ (7831/2048) (8147/1048576) (by norm_num) hx27
  have hc27 : (-3905625323/5000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-241032783/312500000) := cos_encl2 _ (7831/2048) (isub (-3905625323/5000000000) (-241032783/312500000) (imul_py (-7762266997/10000000000) (-1552406541/2000000000) pt267.1 hd27.1 (by norm_num)) (imul_nx (-48983649/10000000000) (48983649/10000000000) pt267.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27 : (-3182424259/5000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (-6244039043/10000000000) := sin_encl2 _ (7831/2048) (iadd (-3182424259/5000000000) (-6244039043/10000000000) (imul_py (-6304538927/10000000000) (-3152174317/5000000000) pt267.2 hd27.1 (by norm_num)) (imul_nx (-60309591/10000000000) (60309591/10000000000) pt267.1 hd27.2 (by norm_num)) (by norm_num))
  have hr27 : (-1446322643/10000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-352467253/2500000000) := imul_px (-1446322643/10000000000) (-352467253/2500000000) hp27 hc27 (by norm_num)
  have hi27 : (-294627101/2500000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (-285337131/2500000000) := imul_px (-294627101/2500000000) (-285337131/2500000000) hp27 hs27 (by norm_num)
  have hS27 : (-8395754597/2500000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (-16330605291/5000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (24004416963/10000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (24972443567/10000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (1504869/8388608) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (3049175/16777216) := rpow_mid 28 (by norm_num) rp417 rp418 h1 h2
  have hx28 : (126411/32768) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (126933/32768) := imul_nn (126411/32768) (126933/32768) hT hL28 (by norm_num)
  have hd28 := dtrig _ (7917/2048) (261/32768) (by norm_num) hx28
  have hc28 : (-94294101/125000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-1859438899/2500000000) := cos_encl2 _ (7917/2048) (isub (-94294101/125000000) (-1859438899/2500000000) (imul_py (-7490760647/10000000000) (-7490523029/10000000000) pt268.1 hd28.1 (by norm_num)) (imul_nx (-52767433/10000000000) (52767433/10000000000) pt268.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28 : (-83556307/125000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (-1641241319/2500000000) := sin_encl2 _ (7917/2048) (iadd (-83556307/125000000) (-1641241319/2500000000) (imul_py (-6624839993/10000000000) (-6624629843/10000000000) pt268.2 hd28.1 (by norm_num)) (imul_nx (-59664567/10000000000) (59664567/10000000000) pt268.1 hd28.2 (by norm_num)) (by norm_num))
  have hr28 : (-1370998457/10000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-1334291437/10000000000) := imul_px (-1370998457/10000000000) (-1334291437/10000000000) hp28 hc28 (by norm_num)
  have hi28 : (-1214875233/10000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (-294429443/2500000000) := imul_px (-1214875233/10000000000) (-294429443/2500000000) hp28 hs28 (by norm_num)
  have hS28 : (-6990803369/2000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (-33995502019/10000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (2278954173/1000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (4758945159/2000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (2955769/16777216) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (1497455/8388608) := rpow_mid 29 (by norm_num) rp419 rp420 h1 h2
  have hx29 : (255505/65536) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (256559/65536) := imul_nn (255505/65536) (256559/65536) hT hL29 (by norm_num)
  have hd29 := dtrig _ (8001/2048) (527/65536) (by norm_num) hx29
  have hc29 : (-1453702593/2000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-286275351/400000000) := cos_encl2 _ (8001/2048) (isub (-1453702593/2000000000) (-286275351/400000000) (imul_py (-7212814973/10000000000) (-7212581767/10000000000) pt269.1 hd29.1 (by norm_num)) (imul_nx (-6962249/1250000000) (6962249/1250000000) pt269.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29 : (-1396884289/2000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (-6868195499/10000000000) := sin_encl2 _ (8001/2048) (iadd (-1396884289/2000000000) (-6868195499/10000000000) (imul_py (-1385284089/2000000000) (-6926196499/10000000000) pt269.2 hd29.1 (by norm_num)) (imul_nx (-58001/10000000) (58001/10000000) pt269.1 hd29.2 (by norm_num)) (by norm_num))
  have hr29 : (-1297506223/10000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-1260882329/10000000000) := imul_px (-1297506223/10000000000) (-1260882329/10000000000) hp29 hc29 (by norm_num)
  have hi29 : (-1246792891/10000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (-1210021933/10000000000) := imul_px (-1246792891/10000000000) (-1210021933/10000000000) hp29 hs29 (by norm_num)
  have hS29 : (-9062880767/2500000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (-8814096087/2500000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (21542748839/10000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (11292351931/5000000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (1452275/8388608) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (1471701/8388608) := rpow_mid 30 (by norm_num) rp421 rp422 h1 h2
  have hx30 : (4128987/1048576) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (4145957/1048576) := imul_nn (4128987/1048576) (4145957/1048576) hT hL30 (by norm_num)
  have hd30 := dtrig _ (8081/2048) (8485/1048576) (by norm_num) hx30
  have hc30 : (-6995102891/10000000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-6878306469/10000000000) := cos_encl2 _ (8081/2048) (isub (-6995102891/10000000000) (-6878306469/10000000000) (imul_py (-1387363647/2000000000) (-55492729/80000000) pt270.1 hd30.1 (by norm_num)) (imul_nx (-3642791/625000000) (3642791/625000000) pt270.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30 : (-7258947839/10000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-1786611893/2500000000) := sin_encl2 _ (8081/2048) (iadd (-7258947839/10000000000) (-1786611893/2500000000) (imul_py (-1440563123/2000000000) (-1800644949/2500000000) pt270.2 hd30.1 (by norm_num)) (imul_nx (-438533/78125000) (438533/78125000) pt270.1 hd30.2 (by norm_num)) (by norm_num))
  have hr30 : (-153402983/1250000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-18606321/156250000) := imul_px (-153402983/1250000000) (-18606321/156250000) hp30 hc30 (by norm_num)
  have hi30 : (-254702587/2000000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-77326649/625000000) := imul_px (-254702587/2000000000) (-77326649/625000000) hp30 hs30 (by norm_num)
  have hS30 : (-9369686733/2500000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-9111797223/2500000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (316706811/156250000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (10673738739/5000000000) := SI_step 29 hI29 hi30 (by norm_num)
  have hL31 := logb31
  have hp31 : (2855855/16777216) ≤ (((31:ℕ)):ℝ)^(-σ) ∧ (((31:ℕ)):ℝ)^(-σ) ≤ (2894427/16777216) := rpow_mid 31 (by norm_num) rp425 rp426 h1 h2
  have hx31 : (4168889/1048576) ≤ t * Real.log (((31:ℕ)):ℝ) ∧ t * Real.log (((31:ℕ)):ℝ) ≤ (4185927/1048576) := imul_nn (4168889/1048576) (4185927/1048576) hT hL31 (by norm_num)
  have hd31 := dtrig _ (8159/2048) (8519/1048576) (by norm_num) hx31
  have hc31 : (-3359074889/5000000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ≤ (-6596686729/10000000000) := cos_encl2 _ (8159/2048) (isub (-3359074889/5000000000) (-6596686729/10000000000) (imul_py (-416095507/625000000) (-1331461679/2000000000) pt271.1 hd31.1 (by norm_num)) (imul_nx (-30310833/5000000000) (30310833/5000000000) pt271.2 hd31.2 (by norm_num)) (by norm_num))
  have hs31 : (-1878952931/2500000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ≤ (-7407389269/10000000000) := sin_encl2 _ (8159/2048) (iadd (-1878952931/2500000000) (-7407389269/10000000000) (imul_py (-59693789/80000000) (-932684671/1250000000) pt271.2 hd31.1 (by norm_num)) (imul_nx (-54088099/10000000000) (54088099/10000000000) pt271.1 hd31.2 (by norm_num)) (by norm_num))
  have hr31 : (-72438993/625000000) ≤ rr 31 σ t ∧ rr 31 σ t ≤ (-561451339/5000000000) := imul_px (-72438993/625000000) (-561451339/5000000000) hp31 hc31 (by norm_num)
  have hi31 : (-648318779/5000000000) ≤ ii 31 σ t ∧ ii 31 σ t ≤ (-630451133/5000000000) := imul_px (-648318779/5000000000) (-630451133/5000000000) hp31 hs31 (by norm_num)
  have hS31 : (-1931888541/500000000) ≤ SR 31 σ t ∧ SR 31 σ t ≤ (-3757009157/1000000000) := SR_step 30 hS30 hr31 (by norm_num)
  have hI31 : (9486299173/5000000000) ≤ SI 31 σ t ∧ SI 31 σ t ≤ (5021643803/2500000000) := SI_step 30 hI30 hi31 (by norm_num)
  have e1 := imul_nx (1137375819/625000000) (9433049517/5000000000) hM hS31 (by norm_num)
  have e2 := imul_nn (10983355761/5000000000) (5837660921/2500000000) hT hI31 (by norm_num)
  have e3 := icmul (-2245608783/625000000) (-17404991509/5000000000) (((31:ℕ)):ℝ) (by positivity) hr31 (by norm_num)
  have hPR : (2117492049/5000000000) ≤ PRe 31 σ t ∧ PRe 31 σ t ≤ (74067597/100000000) := iadd (2117492049/5000000000) (74067597/100000000) (iadd (20082362313/5000000000) (21108371359/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-44916408579/10000000000) (-8699824329/2000000000) hT hS31 (by norm_num)
  have f2 := imul_py (-9807898053/10000000000) (-9189852323/10000000000) hM hI31 (by norm_num)
  have f3 := icmul (-20097882149/5000000000) (-19543985123/5000000000) (((31:ℕ)):ℝ) (by positivity) hi31 (by norm_num)
  have hPI : (336141399/1000000000) ≤ PIm 31 σ t ∧ PIm 31 σ t ≤ (3252270353/5000000000) := isub (336141399/1000000000) (3252270353/5000000000) (isub (-1116454883/312500000) (-4211402949/1250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (2117492049/5000000000)^2 ≤ PRe 31 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (336141399/1000000000)^2 ≤ PIm 31 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 31 σ t (131/256) (33/64) (93/80) (2894427/16777216) (2117492049/5000000000) (336141399/1000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp31.2 hdR hdI (by norm_num)

theorem cover (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (369/320) ≤ t) (h4 : t ≤ (93/80)) : ZC σ t := by
  rcases le_total σ (65/128) with g1 | g1
  · 
    rcases le_total t (741/640) with g2 | g2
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
    rcases le_total t (741/640) with g5 | g5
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

theorem zeta_ne_zero_rect (s : ℂ) : (1/2) ≤ s.re → s.re ≤ (33/64) → (369/320) ≤ |s.im| → |s.im| ≤ (93/80) → riemannZeta s ≠ 0 := by
  intro h1 h2 h0 h3
  exact zeta_of_ZC s (by linarith) (by linarith) (cover s.re |s.im| h1 h2 h0 h3)

end RB_T120_c66
end EM

#print axioms EM.RB_T120_c66.zeta_ne_zero_rect
