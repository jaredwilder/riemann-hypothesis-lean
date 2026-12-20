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

namespace RB_T120_c68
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

theorem pt0 : ((6961460623/10000000000) ≤ Real.cos (205/256) ∧ Real.cos (205/256) ≤ (435091289/625000000)) ∧ ((358950087/500000000) ≤ Real.sin (205/256) ∧ Real.sin (205/256) ≤ (7179001741/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (11703757/16777216) ≤ (((2:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (133/256) 133 256 (11703757/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (11735495/16777216) :=
  rpow_hi 2 (by norm_num) (33/64) 132 256 (11735495/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((1483642719/5000000000) ≤ Real.cos (325/256) ∧ Real.cos (325/256) ≤ (2967285439/10000000000)) ∧ ((954961869/1000000000) ≤ Real.sin (325/256) ∧ Real.sin (325/256) ≤ (9549618691/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (9480699/16777216) ≤ (((3:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (133/256) 133 256 (9480699/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4760739/8388608) :=
  rpow_hi 3 (by norm_num) (33/64) 132 256 (4760739/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((-312493663/10000000000) ≤ Real.cos (3281/2048) ∧ Real.cos (3281/2048) ≤ (-156246831/5000000000)) ∧ ((312347381/312500000) ≤ Real.sin (3281/2048) ∧ Real.sin (3281/2048) ≤ (9995116193/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (4082261/8388608) ≤ (((4:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (133/256) 133 256 (4082261/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2052215/4194304) :=
  rpow_hi 4 (by norm_num) (33/64) 132 256 (2052215/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-712645039/2500000000) ≤ Real.cos (3809/2048) ∧ Real.cos (3809/2048) ≤ (-570116031/2000000000)) ∧ ((1198137831/1250000000) ≤ Real.sin (3809/2048) ∧ Real.sin (3809/2048) ≤ (9585102649/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (7270813/16777216) ≤ (((5:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (133/256) 133 256 (7270813/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (7316673/16777216) :=
  rpow_hi 5 (by norm_num) (33/64) 132 256 (7316673/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((-2395004423/5000000000) ≤ Real.cos (265/128) ∧ Real.cos (265/128) ≤ (-958001769/2000000000)) ∧ ((438907209/500000000) ≤ Real.sin (265/128) ∧ Real.sin (265/128) ≤ (8778144181/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (6613721/16777216) ≤ (((6:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (133/256) 133 256 (6613721/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3330089/8388608) :=
  rpow_hi 6 (by norm_num) (33/64) 132 256 (3330089/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-195947873/312500000) ≤ Real.cos (4605/2048) ∧ Real.cos (4605/2048) ≤ (-1254066387/2000000000)) ∧ ((7789925379/10000000000) ≤ Real.sin (4605/2048) ∧ Real.sin (4605/2048) ≤ (389496269/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (1526177/4194304) ≤ (((7:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (133/256) 133 256 (1526177/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (6151293/16777216) :=
  rpow_hi 7 (by norm_num) (33/64) 132 256 (6151293/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-924129611/1250000000) ≤ Real.cos (4921/2048) ∧ Real.cos (4921/2048) ≤ (-7393036887/10000000000)) ∧ ((269348861/400000000) ≤ Real.sin (4921/2048) ∧ Real.sin (4921/2048) ≤ (3366860763/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (5695557/16777216) ≤ (((8:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (133/256) 133 256 (5695557/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (5742015/16777216) :=
  rpow_hi 8 (by norm_num) (33/64) 132 256 (5742015/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((-329561737/400000000) ≤ Real.cos (325/128) ∧ Real.cos (325/128) ≤ (-257470107/312500000)) ∧ ((5667288897/10000000000) ≤ Real.sin (325/128) ∧ Real.sin (325/128) ≤ (2833644449/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (1339371/4194304) ≤ (((9:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (133/256) 133 256 (1339371/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2701835/8388608) :=
  rpow_hi 9 (by norm_num) (33/64) 132 256 (2701835/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((-8865567011/10000000000) ≤ Real.cos (5449/2048) ∧ Real.cos (5449/2048) ≤ (-886556701/1000000000)) ∧ ((185047979/400000000) ≤ Real.sin (5449/2048) ∧ Real.sin (5449/2048) ≤ (1156549869/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (5072107/16777216) ≤ (((10:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (133/256) 133 256 (5072107/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (5117939/16777216) :=
  rpow_hi 10 (by norm_num) (33/64) 132 256 (5117939/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-4659672509/5000000000) ≤ Real.cos (2837/1024) ∧ Real.cos (2837/1024) ≤ (-9319345017/10000000000)) ∧ ((3626266459/10000000000) ≤ Real.sin (2837/1024) ∧ Real.sin (2837/1024) ≤ (181313323/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (2413535/8388608) ≤ (((11:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (133/256) 133 256 (2413535/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2436251/8388608) :=
  rpow_hi 11 (by norm_num) (33/64) 132 256 (2436251/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-1204547129/1250000000) ≤ Real.cos (735/256) ∧ Real.cos (735/256) ≤ (-9636377031/10000000000)) ∧ ((1336061161/5000000000) ≤ Real.sin (735/256) ∧ Real.sin (735/256) ≤ (2672122323/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (576715/2097152) ≤ (((12:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (133/256) 133 256 (576715/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4658727/16777216) :=
  rpow_hi 12 (by norm_num) (33/64) 132 256 (4658727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-2460620891/2500000000) ≤ Real.cos (3035/1024) ∧ Real.cos (3035/1024) ≤ (-9842483563/10000000000)) ∧ ((110494579/625000000) ≤ Real.sin (3035/1024) ∧ Real.sin (3035/1024) ≤ (353582653/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (4425795/16777216) ≤ (((13:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (133/256) 133 256 (4425795/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2235183/8388608) :=
  rpow_hi 13 (by norm_num) (33/64) 132 256 (2235183/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((-9957455673/10000000000) ≤ Real.cos (6245/2048) ∧ Real.cos (6245/2048) ≤ (-1244681959/1250000000)) ∧ ((921453491/10000000000) ≤ Real.sin (6245/2048) ∧ Real.sin (6245/2048) ≤ (230363373/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (2129317/8388608) ≤ (((14:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 14 (by norm_num) (133/256) 133 256 (2129317/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (268923/1048576) :=
  rpow_hi 14 (by norm_num) (33/64) 132 256 (268923/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((-9999195287/10000000000) ≤ Real.cos (801/256) ∧ Real.cos (801/256) ≤ (-4999597643/5000000000)) ∧ ((15857579/1250000000) ≤ Real.sin (801/256) ∧ Real.sin (801/256) ≤ (126860633/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (4108691/16777216) ≤ (((15:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 15 (by norm_num) (133/256) 133 256 (4108691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2076195/8388608) :=
  rpow_hi 15 (by norm_num) (33/64) 132 256 (2076195/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((-9980773373/10000000000) ≤ Real.cos (6561/2048) ∧ Real.cos (6561/2048) ≤ (-2495193343/2500000000)) ∧ ((-77476093/1250000000) ≤ Real.sin (6561/2048) ∧ Real.sin (6561/2048) ≤ (-619808743/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (3973211/16777216) ≤ (((16:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 16 (by norm_num) (133/256) 133 256 (3973211/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((16:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2008241/8388608) :=
  rpow_hi 16 (by norm_num) (33/64) 132 256 (2008241/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((-9912567423/10000000000) ≤ Real.cos (6705/2048) ∧ Real.cos (6705/2048) ≤ (-4956283711/5000000000)) ∧ ((-659736141/5000000000) ≤ Real.sin (6705/2048) ∧ Real.sin (6705/2048) ≤ (-1319472281/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (962505/4194304) ≤ (((17:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 17 (by norm_num) (133/256) 133 256 (962505/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((17:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (1946435/8388608) :=
  rpow_hi 17 (by norm_num) (33/64) 132 256 (1946435/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((-2451031331/2500000000) ≤ Real.cos (855/256) ∧ Real.cos (855/256) ≤ (-9804125323/10000000000)) ∧ ((-1969549859/10000000000) ≤ Real.sin (855/256) ∧ Real.sin (855/256) ≤ (-984774929/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (934343/4194304) ≤ (((18:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 18 (by norm_num) (133/256) 133 256 (934343/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((18:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3779813/16777216) :=
  rpow_hi 18 (by norm_num) (33/64) 132 256 (3779813/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((-9661966133/10000000000) ≤ Real.cos (871/256) ∧ Real.cos (871/256) ≤ (-2415491533/2500000000)) ∧ ((-1289031657/5000000000) ≤ Real.sin (871/256) ∧ Real.sin (871/256) ≤ (-2578063313/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (3633851/16777216) ≤ (((19:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 19 (by norm_num) (133/256) 133 256 (3633851/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((19:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3675893/16777216) :=
  rpow_hi 19 (by norm_num) (33/64) 132 256 (3675893/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((-4746439487/5000000000) ≤ Real.cos (7089/2048) ∧ Real.cos (7089/2048) ≤ (-9492878973/10000000000)) ∧ ((-196505097/625000000) ≤ Real.sin (7089/2048) ∧ Real.sin (7089/2048) ≤ (-3144081551/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (3538293/16777216) ≤ (((20:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 20 (by norm_num) (133/256) 133 256 (3538293/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((20:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3579947/16777216) :=
  rpow_hi 20 (by norm_num) (33/64) 132 256 (3579947/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((-1859933633/2000000000) ≤ Real.cos (7205/2048) ∧ Real.cos (7205/2048) ≤ (-2324917041/2500000000)) ∧ ((-367643469/1000000000) ≤ Real.sin (7205/2048) ∧ Real.sin (7205/2048) ≤ (-3676434689/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp58 : (862433/4194304) ≤ (((21:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 21 (by norm_num) (133/256) 133 256 (862433/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((21:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (54547/262144) :=
  rpow_hi 21 (by norm_num) (33/64) 132 256 (54547/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt60 : ((-9088887423/10000000000) ≤ Real.cos (7315/2048) ∧ Real.cos (7315/2048) ≤ (-4544443711/5000000000)) ∧ ((-1042596681/2500000000) ≤ Real.sin (7315/2048) ∧ Real.sin (7315/2048) ≤ (-4170386723/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp61 : (841839/4194304) ≤ (((22:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 22 (by norm_num) (133/256) 133 256 (841839/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((22:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (1704133/8388608) :=
  rpow_hi 22 (by norm_num) (33/64) 132 256 (1704133/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt63 : ((-110790307/125000000) ≤ Real.cos (1855/512) ∧ Real.cos (1855/512) ≤ (-8863224559/10000000000)) ∧ ((-4630685739/10000000000) ≤ Real.sin (1855/512) ∧ Real.sin (1855/512) ≤ (-2315342869/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp64 : (3290481/16777216) ≤ (((23:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 23 (by norm_num) (133/256) 133 256 (3290481/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((23:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (832759/4194304) :=
  rpow_hi 23 (by norm_num) (33/64) 132 256 (832759/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt66 : ((-2156043091/2500000000) ≤ Real.cos (7521/2048) ∧ Real.cos (7521/2048) ≤ (-8624172363/10000000000)) ∧ ((-5061980941/10000000000) ≤ Real.sin (7521/2048) ∧ Real.sin (7521/2048) ≤ (-253099047/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp67 : (804631/4194304) ≤ (((24:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 24 (by norm_num) (133/256) 133 256 (804631/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((24:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3258733/16777216) :=
  rpow_hi 24 (by norm_num) (33/64) 132 256 (3258733/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp69 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (67/128) 134 256 (11672111/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp70 : (((2:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (5851881/8388608) :=
  rpow_hi 2 (by norm_num) (133/256) 133 256 (5851881/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (67/128) 134 256 (9440101/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp72 : (((3:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (18517/32768) :=
  rpow_hi 3 (by norm_num) (133/256) 133 256 (18517/32768) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp73 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (67/128) 134 256 (8120429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((4:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (8164527/16777216) :=
  rpow_hi 4 (by norm_num) (133/256) 133 256 (8164527/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp75 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (67/128) 134 256 (3612623/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp76 : (((5:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (3635409/8388608) :=
  rpow_hi 5 (by norm_num) (133/256) 133 256 (3635409/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (67/128) 134 256 (820949/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp78 : (((6:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (3306863/8388608) :=
  rpow_hi 6 (by norm_num) (133/256) 133 256 (3306863/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp79 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (67/128) 134 256 (378655/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (((7:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (6104713/16777216) :=
  rpow_hi 7 (by norm_num) (133/256) 133 256 (6104713/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp81 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (67/128) 134 256 (5649481/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp82 : (((8:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (2847781/8388608) :=
  rpow_hi 8 (by norm_num) (133/256) 133 256 (2847781/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (67/128) 134 256 (2655849/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp84 : (((9:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (5357489/16777216) :=
  rpow_hi 9 (by norm_num) (133/256) 133 256 (5357489/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp85 : (5026691/16777216) ≤ (((10:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (67/128) 134 256 (5026691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (((10:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (317007/1048576) :=
  rpow_hi 10 (by norm_num) (133/256) 133 256 (317007/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp87 : (4782067/16777216) ≤ (((11:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (67/128) 134 256 (4782067/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp88 : (((11:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (4827075/16777216) :=
  rpow_hi 11 (by norm_num) (133/256) 133 256 (4827075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (4569153/16777216) ≤ (((12:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (67/128) 134 256 (4569153/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp90 : (((12:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (4613725/16777216) :=
  rpow_hi 12 (by norm_num) (133/256) 133 256 (4613725/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp91 : (4381673/16777216) ≤ (((13:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (67/128) 134 256 (4381673/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (((13:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (553225/2097152) :=
  rpow_hi 13 (by norm_num) (133/256) 133 256 (553225/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp93 : (2107479/8388608) ≤ (((14:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (67/128) 134 256 (2107479/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp94 : (((14:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (4258639/16777216) :=
  rpow_hi 14 (by norm_num) (133/256) 133 256 (4258639/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (4065457/16777216) ≤ (((15:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (67/128) 134 256 (4065457/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp96 : (((15:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (513587/2097152) :=
  rpow_hi 15 (by norm_num) (133/256) 133 256 (513587/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp97 : (982603/4194304) ≤ (((16:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (67/128) 134 256 (982603/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (((16:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (124163/524288) :=
  rpow_hi 16 (by norm_num) (133/256) 133 256 (124163/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp99 : (3807645/16777216) ≤ (((17:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (67/128) 134 256 (3807645/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp100 : (((17:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (3850025/16777216) :=
  rpow_hi 17 (by norm_num) (133/256) 133 256 (3850025/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (923853/4194304) ≤ (((18:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 18 (by norm_num) (67/128) 134 256 (923853/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp102 : (((18:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (3737377/16777216) :=
  rpow_hi 18 (by norm_num) (133/256) 133 256 (3737377/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp103 : (3592295/16777216) ≤ (((19:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 19 (by norm_num) (67/128) 134 256 (3592295/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (((19:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (56779/262144) :=
  rpow_hi 19 (by norm_num) (133/256) 133 256 (56779/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp105 : (3497129/16777216) ≤ (((20:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 20 (by norm_num) (67/128) 134 256 (3497129/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp106 : (((20:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (1769149/8388608) :=
  rpow_hi 20 (by norm_num) (133/256) 133 256 (1769149/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt107 : ((6936882403/10000000000) ≤ Real.cos (1647/2048) ∧ Real.cos (1647/2048) ≤ (1734220601/2500000000)) ∧ ((3601376907/5000000000) ≤ Real.sin (1647/2048) ∧ Real.sin (1647/2048) ≤ (1440550763/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt108 : ((2920621253/10000000000) ≤ Real.cos (1305/1024) ∧ Real.cos (1305/1024) ≤ (1460310627/5000000000)) ∧ ((956399349/1000000000) ≤ Real.sin (1305/1024) ∧ Real.sin (1305/1024) ≤ (9563993491/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt109 : ((-375932503/10000000000) ≤ Real.cos (1647/1024) ∧ Real.cos (1647/1024) ≤ (-187966251/5000000000)) ∧ ((9992931239/10000000000) ≤ Real.sin (1647/1024) ∧ Real.sin (1647/1024) ≤ (249823281/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt110 : ((-2920706459/10000000000) ≤ Real.cos (239/128) ∧ Real.cos (239/128) ≤ (-1460353229/5000000000)) ∧ ((956396747/1000000000) ≤ Real.sin (239/128) ∧ Real.sin (239/128) ≤ (9563967471/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt111 : ((-2431354221/5000000000) ≤ Real.cos (4257/2048) ∧ Real.cos (4257/2048) ≤ (-4862708441/10000000000)) ∧ ((8738081403/10000000000) ≤ Real.sin (4257/2048) ∧ Real.sin (4257/2048) ≤ (2184520351/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt112 : ((-6338555013/10000000000) ≤ Real.cos (4623/2048) ∧ Real.cos (4623/2048) ≤ (-1584638753/2500000000)) ∧ ((61876119/80000000) ≤ Real.sin (4623/2048) ∧ Real.sin (4623/2048) ≤ (1933628719/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt113 : ((-7458442317/10000000000) ≤ Real.cos (4941/2048) ∧ Real.cos (4941/2048) ≤ (-1864610579/2500000000)) ∧ ((166530099/250000000) ≤ Real.sin (4941/2048) ∧ Real.sin (4941/2048) ≤ (6661203961/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt114 : ((-8296721123/10000000000) ≤ Real.cos (5221/2048) ∧ Real.cos (5221/2048) ≤ (-4148360561/5000000000)) ∧ ((348906879/625000000) ≤ Real.sin (5221/2048) ∧ Real.sin (5221/2048) ≤ (1116502013/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt115 : ((-8914750043/10000000000) ≤ Real.cos (5471/2048) ∧ Real.cos (5471/2048) ≤ (-4457375021/5000000000)) ∧ ((4530698807/10000000000) ≤ Real.sin (5471/2048) ∧ Real.sin (5471/2048) ≤ (566337351/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt116 : ((-9359481147/10000000000) ≤ Real.cos (5697/2048) ∧ Real.cos (5697/2048) ≤ (-4679740573/5000000000)) ∧ ((352137937/1000000000) ≤ Real.sin (5697/2048) ∧ Real.sin (5697/2048) ≤ (3521379371/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt117 : ((-9667028579/10000000000) ≤ Real.cos (369/128) ∧ Real.cos (369/128) ≤ (-4833514289/5000000000)) ∧ ((511803027/2000000000) ≤ Real.sin (369/128) ∧ Real.sin (369/128) ≤ (79969223/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt118 : ((-9862525001/10000000000) ≤ Real.cos (3047/1024) ∧ Real.cos (3047/1024) ≤ (-394501/400000)) ∧ ((413113227/2500000000) ≤ Real.sin (3047/1024) ∧ Real.sin (3047/1024) ≤ (1652452909/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt119 : ((-4983980863/5000000000) ≤ Real.cos (3135/1024) ∧ Real.cos (3135/1024) ≤ (-398718469/400000000)) ∧ ((199959221/2500000000) ≤ Real.sin (3135/1024) ∧ Real.sin (3135/1024) ≤ (159967377/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt120 : ((-1) ≤ Real.cos (3217/1024) ∧ Real.cos (3217/1024) ≤ (-9999999999/10000000000)) ∧ ((-8909/1000000000) ≤ Real.sin (3217/1024) ∧ Real.sin (3217/1024) ≤ (-89089/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt121 : ((-9971734951/10000000000) ≤ Real.cos (1647/512) ∧ Real.cos (1647/512) ≤ (-199434699/200000000)) ∧ ((-751333531/10000000000) ≤ Real.sin (1647/512) ∧ Real.sin (1647/512) ≤ (-75133353/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt122 : ((-1978862223/2000000000) ≤ Real.cos (1683/512) ∧ Real.cos (1683/512) ≤ (-4947155557/5000000000)) ∧ ((-1450037093/10000000000) ≤ Real.sin (1683/512) ∧ Real.sin (1683/512) ≤ (-362509273/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt123 : ((-9776282443/10000000000) ≤ Real.cos (1717/512) ∧ Real.cos (1717/512) ≤ (-4888141221/5000000000)) ∧ ((-525850597/2500000000) ≤ Real.sin (1717/512) ∧ Real.sin (1717/512) ≤ (-2103402387/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt124 : ((-4812908639/5000000000) ≤ Real.cos (1749/512) ∧ Real.cos (1749/512) ≤ (-9625817277/10000000000)) ∧ ((-54198309/200000000) ≤ Real.sin (1749/512) ∧ Real.sin (1749/512) ≤ (-2709915449/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt125 : ((-9447408083/10000000000) ≤ Real.cos (3559/1024) ∧ Real.cos (3559/1024) ≤ (-4723704041/5000000000)) ∧ ((-409772813/1250000000) ≤ Real.sin (3559/1024) ∧ Real.sin (3559/1024) ≤ (-3278182503/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt126 : ((-9246678693/10000000000) ≤ Real.cos (3617/1024) ∧ Real.cos (3617/1024) ≤ (-2311669673/2500000000)) ∧ ((-951936617/2500000000) ≤ Real.sin (3617/1024) ∧ Real.sin (3617/1024) ≤ (-3807746467/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt127 : ((-9028924877/10000000000) ≤ Real.cos (459/128) ∧ Real.cos (459/128) ≤ (-2257231219/2500000000)) ∧ ((-2149332197/5000000000) ≤ Real.sin (459/128) ∧ Real.sin (459/128) ≤ (-4298664393/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt128 : ((-2198610943/2500000000) ≤ Real.cos (3725/1024) ∧ Real.cos (3725/1024) ≤ (-8794443771/10000000000)) ∧ ((-4760016677/10000000000) ≤ Real.sin (3725/1024) ∧ Real.sin (3725/1024) ≤ (-1190004169/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt129 : ((-66789841/78125000) ≤ Real.cos (7551/2048) ∧ Real.cos (7551/2048) ≤ (-8549099647/10000000000)) ∧ ((-5187763991/10000000000) ≤ Real.sin (7551/2048) ∧ Real.sin (7551/2048) ≤ (-518776399/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt130 : ((-8293894757/10000000000) ≤ Real.cos (239/64) ∧ Real.cos (239/64) ≤ (-2073473689/2500000000)) ∧ ((-5586708313/10000000000) ≤ Real.sin (239/64) ∧ Real.sin (239/64) ≤ (-698338539/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp131 : (3150983/16777216) ≤ (((25:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 25 (by norm_num) (133/256) 133 256 (3150983/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp132 : (((25:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (1595429/8388608) :=
  rpow_hi 25 (by norm_num) (33/64) 132 256 (1595429/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt133 : ((-8031738763/10000000000) ≤ Real.cos (7741/2048) ∧ Real.cos (7741/2048) ≤ (-4015869381/5000000000)) ∧ ((-5957446807/10000000000) ≤ Real.sin (7741/2048) ∧ Real.sin (7741/2048) ≤ (-2978723403/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp134 : (3087427/16777216) ≤ (((26:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 26 (by norm_num) (133/256) 133 256 (3087427/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp135 : (((26:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (48859/262144) :=
  rpow_hi 26 (by norm_num) (33/64) 132 256 (48859/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp136 : (852237/4194304) ≤ (((21:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 21 (by norm_num) (67/128) 134 256 (852237/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp137 : (((21:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (3449737/16777216) :=
  rpow_hi 21 (by norm_num) (133/256) 133 256 (3449737/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp138 : (5820275/8388608) ≤ (((2:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (135/256) 135 256 (5820275/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp139 : (((2:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2918029/4194304) :=
  rpow_hi 2 (by norm_num) (67/128) 134 256 (2918029/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp140 : (2349919/4194304) ≤ (((3:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (135/256) 135 256 (2349919/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp141 : (((3:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (4720053/8388608) :=
  rpow_hi 3 (by norm_num) (67/128) 134 256 (4720053/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp142 : (4038287/8388608) ≤ (((4:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (135/256) 135 256 (4038287/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp143 : (((4:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (4060217/8388608) :=
  rpow_hi 4 (by norm_num) (67/128) 134 256 (4060217/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp144 : (1794991/4194304) ≤ (((5:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (135/256) 135 256 (1794991/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp145 : (((5:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (7225251/16777216) :=
  rpow_hi 5 (by norm_num) (67/128) 134 256 (7225251/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp146 : (3260893/8388608) ≤ (((6:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (135/256) 135 256 (3260893/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp147 : (((6:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (6567597/16777216) :=
  rpow_hi 6 (by norm_num) (67/128) 134 256 (6567597/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp148 : (6012603/16777216) ≤ (((7:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (135/256) 135 256 (6012603/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp149 : (((7:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (6058485/16777216) :=
  rpow_hi 7 (by norm_num) (67/128) 134 256 (6058485/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp150 : (5603777/16777216) ≤ (((8:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (135/256) 135 256 (5603777/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp151 : (((8:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2824743/8388608) :=
  rpow_hi 8 (by norm_num) (67/128) 134 256 (2824743/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp152 : (5266303/16777216) ≤ (((9:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (135/256) 135 256 (5266303/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp153 : (((9:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (5311703/16777216) :=
  rpow_hi 9 (by norm_num) (67/128) 134 256 (5311703/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp154 : (4981681/16777216) ≤ (((10:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (135/256) 135 256 (4981681/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp155 : (((10:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (628337/2097152) :=
  rpow_hi 10 (by norm_num) (67/128) 134 256 (628337/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp156 : (1184371/4194304) ≤ (((11:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (135/256) 135 256 (1184371/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp157 : (((11:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (597759/2097152) :=
  rpow_hi 11 (by norm_num) (67/128) 134 256 (597759/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp158 : (4525017/16777216) ≤ (((12:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (135/256) 135 256 (4525017/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp159 : (((12:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2284579/8388608) :=
  rpow_hi 12 (by norm_num) (67/128) 134 256 (2284579/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp160 : (2168995/8388608) ≤ (((13:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (135/256) 135 256 (2168995/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp161 : (((13:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2190839/8388608) :=
  rpow_hi 13 (by norm_num) (67/128) 134 256 (2190839/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp162 : (2085865/8388608) ≤ (((14:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 14 (by norm_num) (135/256) 135 256 (2085865/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp163 : (((14:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (4214963/16777216) :=
  rpow_hi 14 (by norm_num) (67/128) 134 256 (4214963/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp164 : (2011339/8388608) ≤ (((15:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 15 (by norm_num) (135/256) 135 256 (2011339/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp165 : (((15:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2032731/8388608) :=
  rpow_hi 15 (by norm_num) (67/128) 134 256 (2032731/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp166 : (1944037/8388608) ≤ (((16:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 16 (by norm_num) (135/256) 135 256 (1944037/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp167 : (((16:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (3930417/16777216) :=
  rpow_hi 16 (by norm_num) (67/128) 134 256 (3930417/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp168 : (1882869/8388608) ≤ (((17:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 17 (by norm_num) (135/256) 135 256 (1882869/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp169 : (((17:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (1903825/8388608) :=
  rpow_hi 17 (by norm_num) (67/128) 134 256 (1903825/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp170 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (17/32) 136 256 (11609075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp171 : (((2:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (11640555/16777216) :=
  rpow_hi 2 (by norm_num) (135/256) 135 256 (11640555/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp172 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (17/32) 136 256 (146241/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp173 : (((3:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (9399681/16777216) :=
  rpow_hi 3 (by norm_num) (135/256) 135 256 (9399681/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp174 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (17/32) 136 256 (2008239/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp175 : (((4:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (8076579/16777216) :=
  rpow_hi 4 (by norm_num) (135/256) 135 256 (8076579/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp176 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (17/32) 136 256 (3567483/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp177 : (((5:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (7179969/16777216) :=
  rpow_hi 5 (by norm_num) (135/256) 135 256 (7179969/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp178 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (17/32) 136 256 (6476299/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp179 : (((6:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (6521791/16777216) :=
  rpow_hi 6 (by norm_num) (135/256) 135 256 (6521791/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp180 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (17/32) 136 256 (5967073/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp181 : (((7:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (93947/262144) :=
  rpow_hi 7 (by norm_num) (135/256) 135 256 (93947/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp182 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (17/32) 136 256 (5558443/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp183 : (((8:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (2801891/8388608) :=
  rpow_hi 8 (by norm_num) (135/256) 135 256 (2801891/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp184 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (17/32) 136 256 (326331/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp185 : (((9:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (1316577/4194304) :=
  rpow_hi 9 (by norm_num) (135/256) 135 256 (1316577/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp186 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (17/32) 136 256 (2468537/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp187 : (((10:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (2490843/8388608) :=
  rpow_hi 10 (by norm_num) (135/256) 135 256 (2490843/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp188 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (17/32) 136 256 (1173329/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp189 : (((11:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (4737489/16777216) :=
  rpow_hi 11 (by norm_num) (135/256) 135 256 (4737489/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp190 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 12 (by norm_num) (17/32) 136 256 (2240653/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp191 : (((12:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (2262511/8388608) :=
  rpow_hi 12 (by norm_num) (135/256) 135 256 (2262511/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp192 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 13 (by norm_num) (17/32) 136 256 (536843/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp193 : (((13:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (4337995/16777216) :=
  rpow_hi 13 (by norm_num) (135/256) 135 256 (4337995/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp194 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 14 (by norm_num) (17/32) 136 256 (4128945/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp195 : (((14:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (4171735/16777216) :=
  rpow_hi 14 (by norm_num) (135/256) 135 256 (4171735/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp196 : (3980349/16777216) ≤ (((15:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 15 (by norm_num) (17/32) 136 256 (3980349/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp197 : (((15:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (4022683/16777216) :=
  rpow_hi 15 (by norm_num) (135/256) 135 256 (4022683/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp198 : (913481/4194304) ≤ (((18:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 18 (by norm_num) (135/256) 135 256 (913481/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp199 : (((18:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (3695417/16777216) :=
  rpow_hi 18 (by norm_num) (67/128) 134 256 (3695417/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (133/256)) (h3 : (369/320) ≤ t) (h4 : t ≤ (741/640)) : ZC σ t := by
  refine ⟨24, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (369/320) ≤ t ∧ t ≤ (741/640) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-123/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11703757/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (837841/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (841519/1048576) := imul_nn (837841/1048576) (841519/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (205/256) (1839/1048576) (by norm_num) hx2
  have hc2 : (1737214833/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (871756401/1250000000) := cos_encl2 _ (205/256) (isub (1737214833/2500000000) (871756401/1250000000) (imul_nn (1740362479/2500000000) (435091289/625000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-1573823/1250000000) (1573823/1250000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (179169541/250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (17978027/25000000) := sin_encl2 _ (205/256) (iadd (179169541/250000000) (17978027/25000000) (imul_nn (7178990699/10000000000) (7179001741/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-12209059/10000000000) (12209059/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4847512307/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (975655831/2000000000) := imul_nn (4847512307/10000000000) (975655831/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (2499767267/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (125754503/250000000) := imul_nn (2499767267/5000000000) (125754503/250000000) hp2 hs2 (by norm_num)
  have hS2 : (14847512307/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (2975655831/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2499767267/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (125754503/250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9480699/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1328375/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1334025/1048576) := imul_nn (1328375/1048576) (1334025/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (325/256) (2825/1048576) (by norm_num) hx3
  have hc3 : (588309351/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2993013353/10000000000) := cos_encl2 _ (325/256) (isub (588309351/2000000000) (2993013353/10000000000) (imul_nn (2967274669/10000000000) (2967285439/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-12863957/5000000000) (12863957/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9541589779/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (597350809/625000000) := sin_encl2 _ (325/256) (iadd (9541589779/10000000000) (597350809/625000000) (imul_nn (298424501/312500000) (9549618691/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-7994253/10000000000) (7994253/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (207781191/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (33972157/200000000) := imul_nn (207781191/1250000000) (33972157/200000000) hp3 hc3 (by norm_num)
  have hi3 : (1078378447/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5424177729/10000000000) := imul_nn (1078378447/2000000000) (5424177729/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (3301952367/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (3315377401/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (10391426769/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10454357849/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (4082261/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (838111/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (841761/524288) := imul_nn (838111/524288) (841761/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3281/2048) (1825/524288) (by norm_num) hx4
  have hc4 : (-21705361/625000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-55539931/2000000000) := cos_encl2 _ (3281/2048) (isub (-21705361/625000000) (-55539931/2000000000) (imul_py (-312493663/10000000000) (-39061471/1250000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-34792113/10000000000) (34792113/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4996983937/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2499050989/2500000000) := sin_encl2 _ (3281/2048) (iadd (4996983937/5000000000) (2499050989/2500000000) (imul_nn (9995055637/10000000000) (9995116193/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_nx (-1087763/10000000000) (1087763/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-169922133/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-135140713/10000000000) := imul_px (-169922133/10000000000) (-135140713/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4863498841/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1222751123/2500000000) := imul_nn (4863498841/10000000000) (1222751123/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (8169919851/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4110436573/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1525492561/1000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (15345362341/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7270813/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (973017/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (977191/524288) := imul_nn (973017/524288) (977191/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3809/2048) (2087/524288) (by norm_num) hx5
  have hc5 : (-2888734967/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2812402759/10000000000) := cos_encl2 _ (3809/2048) (isub (-2888734967/10000000000) (-2812402759/10000000000) (imul_py (-712645039/2500000000) (-285055757/1000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-38154811/10000000000) (38154811/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9573679583/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9596449773/10000000000) := sin_encl2 _ (3809/2048) (iadd (9573679583/10000000000) (9596449773/10000000000) (imul_nn (9585026707/10000000000) (9585102649/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-2836781/2500000000) (2836781/2500000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-1259799549/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1218822869/10000000000) := imul_px (-1259799549/10000000000) (-1218822869/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (207449299/500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (523135699/1250000000) := imul_nn (207449299/500000000) (523135699/1250000000) hp5 hs5 (by norm_num)
  have hS5 : (15080040153/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (15222923423/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1940391159/1000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19530447933/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6613721/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (1083233/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1087647/524288) := imul_nn (1083233/524288) (1087647/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (265/128) (2207/524288) (by norm_num) hx6
  have hc6 : (-2413480303/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-950602929/2000000000) := cos_encl2 _ (265/128) (isub (-2413480303/5000000000) (-950602929/2000000000) (imul_py (-2395004423/5000000000) (-957993281/2000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-461897/125000000) (461897/125000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4378951387/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (2199576953/2500000000) := sin_encl2 _ (265/128) (iadd (4378951387/5000000000) (2199576953/2500000000) (imul_nn (1755613281/2000000000) (8778144181/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-20163631/10000000000) (20163631/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-958097483/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-187367873/1000000000) := imul_px (-958097483/5000000000) (-187367873/1000000000) hp6 hc6 (by norm_num)
  have hi6 : (690487927/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1746365313/5000000000) := imul_nn (690487927/2000000000) (1746365313/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (13163845187/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (13349244693/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (914254049/400000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (23023178559/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1526177/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (588219/262144) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (590661/262144) := imul_nn (588219/262144) (590661/262144) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4605/2048) (1221/262144) (by norm_num) hx7
  have hc7 : (-252264617/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-6233980429/10000000000) := cos_encl2 _ (4605/2048) (isub (-252264617/400000000) (-6233980429/10000000000) (imul_py (-195947873/312500000) (-3135131959/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-36283489/10000000000) (36283489/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (7760635269/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (781913099/1000000000) := sin_encl2 _ (4605/2048) (iadd (7760635269/10000000000) (781913099/1000000000) (imul_nn (7789840879/10000000000) (389496269/500000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-2920561/1000000000) (2920561/1000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-578073253/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-567087981/2500000000) := imul_px (-578073253/2500000000) (-567087981/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (141192711/500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2866850241/10000000000) := imul_nn (141192711/500000000) (2866850241/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (434062087/400000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (11080892769/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (5136041089/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4045317/1562500) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5695557/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5742015/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (1257167/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1262385/524288) := imul_nn (1257167/524288) (1262385/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4921/2048) (2609/524288) (by norm_num) hx8
  have hc8 : (-3713272861/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1471887303/2000000000) := cos_encl2 _ (4921/2048) (isub (-3713272861/5000000000) (-1471887303/2000000000) (imul_py (-924129611/1250000000) (-7392945349/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-16754417/5000000000) (16754417/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (6696848383/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (6770511293/10000000000) := sin_encl2 _ (4921/2048) (iadd (6696848383/10000000000) (6770511293/10000000000) (imul_nn (134672763/200000000) (3366860763/5000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-36789767/10000000000) (36789767/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-50834819/200000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-39037401/156250000) := imul_px (-50834819/200000000) (-39037401/156250000) hp8 hc8 (by norm_num)
  have hi8 : (45469143/200000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1158606333/5000000000) := imul_nn (45469143/200000000) (1158606333/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (332392449/400000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1716499821/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (5590732519/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (14103620733/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1339371/4194304) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2701835/8388608) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (1328375/524288) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1334025/524288) := imul_nn (1328375/524288) (1334025/524288) hT hL9 (by norm_num)
  have hd9 := dtrig _ (325/128) (2825/524288) (by norm_num) hx9
  have hc9 : (-8269580251/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4104193497/5000000000) := cos_encl2 _ (325/128) (isub (-8269580251/10000000000) (-4104193497/5000000000) (imul_py (-329561737/400000000) (-411946191/500000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-15268413/5000000000) (15268413/5000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (2811406259/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (2855841503/5000000000) := sin_encl2 _ (325/128) (iadd (2811406259/5000000000) (2855841503/5000000000) (imul_nn (2833603313/5000000000) (2833644449/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-11098527/2500000000) (11098527/2500000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2663498087/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1310595929/5000000000) := imul_px (-2663498087/10000000000) (-1310595929/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (897768977/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (229955093/1250000000) := imul_nn (897768977/5000000000) (229955093/1250000000) hp9 hs9 (by norm_num)
  have hS9 : (2823156569/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (5961307247/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (29749200549/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (3004688221/1000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5072107/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5117939/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (2784145/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2795631/1048576) := imul_nn (2784145/1048576) (2795631/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5449/2048) (5743/1048576) (by norm_num) hx10
  have hc10 : (-4445452241/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-1105012071/1250000000) := cos_encl2 _ (5449/2048) (isub (-4445452241/5000000000) (-1105012071/1250000000) (imul_py (-8865567011/10000000000) (-8865434039/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-25337471/10000000000) (25337471/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (2288786903/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2337377879/5000000000) := sin_encl2 _ (5449/2048) (iadd (2288786903/5000000000) (2337377879/5000000000) (imul_nn (578266261/1250000000) (1156549869/2500000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-24278141/5000000000) (24278141/5000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2712196517/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-668137009/2500000000) := imul_px (-2712196517/10000000000) (-668137009/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (1383897313/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (142604797/1000000000) := imul_nn (1383897313/10000000000) (142604797/1000000000) hp10 hs10 (by norm_num)
  have hS10 : (2934116621/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3288759211/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (15566548931/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1573646509/500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2413535/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2436251/8388608) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (362375/131072) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (363897/131072) := imul_nn (362375/131072) (363897/131072) hT hL11 (by norm_num)
  have hd11 := dtrig _ (2837/1024) (761/131072) (by norm_num) hx11
  have hc11 : (-934039901/1000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-185962679/200000000) := cos_encl2 _ (2837/1024) (isub (-934039901/1000000000) (-185962679/200000000) (imul_py (-4659672509/5000000000) (-4659593971/5000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-2631749/1250000000) (2631749/1250000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (893024377/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (3680374291/10000000000) := sin_encl2 _ (2837/1024) (iadd (893024377/2500000000) (3680374291/10000000000) (imul_nn (3626205339/10000000000) (181313323/500000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-54107831/10000000000) (54107831/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-678168429/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2675219979/10000000000) := imul_px (-678168429/2500000000) (-2675219979/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (205549773/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1068868107/10000000000) := imul_nn (205549773/2000000000) (1068868107/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (44288581/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (19173101/312500000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (32160846727/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (32541798287/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (576715/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4658727/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (751077/262144) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (754203/262144) := imul_nn (751077/262144) (754203/262144) hT hL12 (by norm_num)
  have hd12 := dtrig _ (735/256) (1563/262144) (by norm_num) hx12
  have hc12 : (-9652309219/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9620273557/10000000000) := cos_encl2 _ (735/256) (isub (-9652309219/10000000000) (-9620273557/10000000000) (imul_py (-1204547129/1250000000) (-602262859/625000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-15932187/10000000000) (15932187/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (1307309581/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1364788993/5000000000) := sin_encl2 _ (735/256) (iadd (1307309581/5000000000) (1364788993/5000000000) (imul_nn (106882993/400000000) (2672122323/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-57455663/10000000000) (57455663/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2680270289/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2645566971/10000000000) := imul_px (-2680270289/10000000000) (-2645566971/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (28760721/400000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (757954041/10000000000) := imul_nn (28760721/400000000) (757954041/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-307353423/1250000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-2032027739/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2054991547/625000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (4162469041/1250000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4425795/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2235183/8388608) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (775345/262144) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (778575/262144) := imul_nn (775345/262144) (778575/262144) hT hL13 (by norm_num)
  have hd13 := dtrig _ (3035/1024) (1615/262144) (by norm_num) hx13
  have hc13 : (-2463343803/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-983140513/1000000000) := cos_encl2 _ (3035/1024) (isub (-2463343803/2500000000) (-983140513/1000000000) (imul_py (-2460620891/2500000000) (-4921148389/5000000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-85091/78125000) (85091/78125000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (1707242769/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (1828550209/10000000000) := sin_encl2 _ (3035/1024) (iadd (1707242769/10000000000) (1828550209/10000000000) (imul_nn (1767879713/10000000000) (353582653/2000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-3789809/625000000) (3789809/625000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2625476929/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2593504409/10000000000) := imul_px (-2625476929/10000000000) (-2593504409/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (450367123/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (243612787/5000000000) := imul_nn (450367123/10000000000) (243612787/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-5084304313/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1156383037/2500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (53328371/16000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (16893488951/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2129317/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (268923/1048576) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14 : (398865/131072) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (400495/131072) := imul_nn (398865/131072) (400495/131072) hT hL14 (by norm_num)
  have hd14 := dtrig _ (6245/2048) (815/131072) (by norm_num) hx14
  have hc14 : (-9963185231/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9951533621/10000000000) := cos_encl2 _ (6245/2048) (isub (-9963185231/10000000000) (-9951533621/10000000000) (imul_py (-9957455673/10000000000) (-9957263179/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_px (-2864779/5000000000) (2864779/5000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (17190413/200000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (983368519/10000000000) := sin_encl2 _ (6245/2048) (iadd (17190413/200000000) (983368519/10000000000) (imul_nn (921435677/10000000000) (230363373/2500000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-61915027/10000000000) (61915027/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-638801971/2500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-505208247/2000000000) := imul_px (-638801971/2500000000) (-505208247/2000000000) hp14 hc14 (by norm_num)
  have hi14 : (218175879/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (252199567/10000000000) := imul_nn (218175879/10000000000) (252199567/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-7639512197/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-7151573383/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (16774203877/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (34039177469/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4108691/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2076195/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15 : (3274071/1048576) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (3287721/1048576) := imul_nn (3274071/1048576) (3287721/1048576) hT hL15 (by norm_num)
  have hd15 := dtrig _ (801/256) (6825/1048576) (by norm_num) hx15
  have hc15 : (-10000021001/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-2499539441/2500000000) := cos_encl2 _ (801/256) (isub (-10000021001/10000000000) (-2499539441/2500000000) (imul_py (-9999195287/10000000000) (-4999491739/5000000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-412857/5000000000) (412857/5000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (61774909/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (47985917/2500000000) := sin_encl2 _ (801/256) (iadd (61774909/10000000000) (47985917/2500000000) (imul_nn (15857243/1250000000) (126860633/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_nx (-13016607/2000000000) (13016607/2000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-2475022507/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-2448519517/10000000000) := imul_px (-2475022507/10000000000) (-2448519517/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (7564247/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (47506391/10000000000) := imul_nn (7564247/5000000000) (47506391/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (-632158419/625000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-96000929/100000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (4195442031/1250000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (1704334193/500000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3973211/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16 : (1676195/524288) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (1683037/524288) := imul_nn (1676195/524288) (1683037/524288) hT hL16 (by norm_num)
  have hd16 := dtrig _ (6561/2048) (3421/524288) (by norm_num) hx16
  have hc16 : (-199696353/200000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-9976516623/10000000000) := cos_encl2 _ (6561/2048) (isub (-199696353/200000000) (-9976516623/10000000000) (imul_py (-9980773373/10000000000) (-99805609/100000000) pt42.1 hd16.1 (by norm_num)) (imul_nx (-4044277/10000000000) (4044277/10000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-684933687/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-110934121/2000000000) := sin_encl2 _ (6561/2048) (iadd (-684933687/10000000000) (-110934121/2000000000) (imul_py (-77476093/1250000000) (-154948887/2500000000) pt42.2 hd16.1 (by norm_num)) (imul_nx (-65124943/10000000000) (65124943/10000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-59759379/250000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-1181328463/5000000000) := imul_px (-59759379/250000000) (-1181328463/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (-81986899/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-131358107/10000000000) := imul_px (-81986899/5000000000) (-131358107/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (-1563113733/1250000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-5981374913/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (667991249/200000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (33955325753/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (962505/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1946435/8388608) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17 : (3425749/1048576) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (3440171/1048576) := imul_nn (3425749/1048576) (3440171/1048576) hT hL17 (by norm_num)
  have hd17 := dtrig _ (6705/2048) (7211/1048576) (by norm_num) hx17
  have hc17 : (-4960820681/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-618953693/625000000) := cos_encl2 _ (6705/2048) (isub (-4960820681/5000000000) (-618953693/625000000) (imul_py (-9912567423/10000000000) (-9912333027/10000000000) pt45.1 hd17.1 (by norm_num)) (imul_nx (-9073939/10000000000) (9073939/10000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-346910117/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-625636447/5000000000) := sin_encl2 _ (6705/2048) (iadd (-346910117/2500000000) (-625636447/5000000000) (imul_py (-659736141/5000000000) (-32986027/250000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-34084093/5000000000) (34084093/5000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-460429907/2000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-2272590729/10000000000) := imul_px (-460429907/2000000000) (-2272590729/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (-160989283/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-57428189/2000000000) := imul_px (-160989283/5000000000) (-57428189/2000000000) hp17 hs17 (by norm_num)
  have hS17 : (-14807059399/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-2847068111/2000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (8269395971/2500000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (4208523101/1250000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (934343/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3779813/16777216) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18 : (3494861/1048576) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (3509299/1048576) := imul_nn (3494861/1048576) (3509299/1048576) hT hL18 (by norm_num)
  have hd18 := dtrig _ (855/256) (7219/1048576) (by norm_num) hx18
  have hc18 : (-4908842419/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-1223791683/1250000000) := cos_encl2 _ (855/256) (isub (-4908842419/5000000000) (-1223791683/1250000000) (imul_py (-2451031331/2500000000) (-4901946489/5000000000) pt48.1 hd18.1 (by norm_num)) (imul_nx (-6779757/5000000000) (6779757/5000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-407409419/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-951002973/5000000000) := sin_encl2 _ (855/256) (iadd (-407409419/2000000000) (-951002973/5000000000) (imul_py (-1969549859/10000000000) (-984751591/5000000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-16874309/2500000000) (16874309/2500000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-88474781/400000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-436188199/2000000000) := imul_px (-88474781/400000000) (-436188199/2000000000) hp18 hc18 (by norm_num)
  have hi18 : (-229467663/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-423699841/10000000000) := imul_px (-229467663/5000000000) (-423699841/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (-4254732231/2500000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-328325631/200000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (16309324279/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (33244484967/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3633851/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3675893/16777216) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19 : (890059/262144) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (893749/262144) := imul_nn (890059/262144) (893749/262144) hT hL19 (by norm_num)
  have hd19 := dtrig _ (871/256) (1845/262144) (by norm_num) hx19
  have hc19 : (-9680110843/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4821791059/5000000000) := cos_encl2 _ (871/256) (isub (-9680110843/10000000000) (-4821791059/5000000000) (imul_py (-9661966133/10000000000) (-2415431707/2500000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-1814471/1000000000) (1814471/1000000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-2646065357/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2509997417/10000000000) := sin_encl2 _ (871/256) (iadd (-2646065357/10000000000) (-2509997417/10000000000) (imul_py (-1289031657/5000000000) (-128899973/500000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-68002043/10000000000) (68002043/10000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-530228789/2500000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-2088745863/10000000000) := imul_px (-530228789/2500000000) (-2088745863/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-115950741/2000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-543651379/10000000000) := imul_px (-115950741/2000000000) (-543651379/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-239248051/125000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-18505027413/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (32038894853/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (8175208397/2500000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3538293/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3579947/16777216) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20 : (1811077/524288) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (1818491/524288) := imul_nn (1811077/524288) (1818491/524288) hT hL20 (by norm_num)
  have hd20 := dtrig _ (7089/2048) (3707/524288) (by norm_num) hx20
  have hc20 : (-9515109333/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-9470411327/10000000000) := cos_encl2 _ (7089/2048) (isub (-9515109333/10000000000) (-9470411327/10000000000) (imul_py (-4746439487/5000000000) (-4746320843/5000000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-22230359/10000000000) (22230359/10000000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-1605600673/5000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-1538441583/5000000000) := sin_encl2 _ (7089/2048) (iadd (-1605600673/5000000000) (-1538441583/5000000000) (imul_py (-196505097/625000000) (-39300037/125000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-33559897/5000000000) (33559897/5000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-203034801/1000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-499324353/2500000000) := imul_px (-203034801/1000000000) (-499324353/2500000000) hp20 hc20 (by norm_num)
  have hi20 : (-342605431/5000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-648910651/10000000000) := imul_px (-342605431/5000000000) (-648910651/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-2117019209/1000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-820092993/400000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (31353683991/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (32051922937/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (862433/4194304) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (54547/262144) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21 : (3681251/1048576) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (3696669/1048576) := imul_nn (3681251/1048576) (3696669/1048576) hT hL21 (by norm_num)
  have hd21 := dtrig _ (7205/2048) (7709/1048576) (by norm_num) hx21
  have hc21 : (-1865339371/2000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-185447763/200000000) := cos_encl2 _ (7205/2048) (isub (-1865339371/2000000000) (-185447763/200000000) (imul_py (-1859933633/2000000000) (-232485421/250000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-2702869/1000000000) (2702869/1000000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-3744804691/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-901991333/2500000000) := sin_encl2 _ (7205/2048) (iadd (-3744804691/10000000000) (-901991333/2500000000) (imul_py (-367643469/1000000000) (-3676335333/10000000000) pt57.2 hd21.1 (by norm_num)) (imul_nx (-68370001/10000000000) (68370001/10000000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-1940701803/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-1906588919/10000000000) := imul_px (-1940701803/10000000000) (-1906588919/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-779220053/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-741870013/10000000000) := imul_px (-779220053/10000000000) (-741870013/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-23110893893/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-1400557109/625000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (15287231969/5000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (7827513231/2500000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (841839/4194304) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (1704133/8388608) := rpow_mid 22 (by norm_num) rp61 rp62 h1 h2
  have hx22 : (934375/262144) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (938265/262144) := imul_nn (934375/262144) (938265/262144) hT hL22 (by norm_num)
  have hd22 := dtrig _ (7315/2048) (1945/262144) (by norm_num) hx22
  have hc22 : (-9119829967/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-1811538941/2000000000) := cos_encl2 _ (7315/2048) (isub (-9119829967/10000000000) (-1811538941/2000000000) (imul_py (-9088887423/10000000000) (-9088637249/10000000000) pt60.1 hd22.1 (by norm_num)) (imul_nx (-1933909/625000000) (1933909/625000000) pt60.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-1059455627/2500000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-1025709037/2500000000) := sin_encl2 _ (7315/2048) (iadd (-1059455627/2500000000) (-1025709037/2500000000) (imul_py (-1042596681/2500000000) (-1042567983/2500000000) pt60.2 hd22.1 (by norm_num)) (imul_nx (-8429473/1250000000) (8429473/1250000000) pt60.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-370535927/2000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-1817970431/10000000000) := imul_px (-370535927/2000000000) (-1817970431/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-860907219/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-411740241/5000000000) := imul_px (-860907219/10000000000) (-411740241/5000000000) hp22 hs22 (by norm_num)
  have hS22 : (-3120446691/1250000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-969075367/400000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (29713556719/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (15243286221/5000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3290481/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (832759/4194304) := rpow_mid 23 (by norm_num) rp64 rp65 h1 h2
  have hx23 : (236953/65536) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (237927/65536) := imul_nn (236953/65536) (237927/65536) hT hL23 (by norm_num)
  have hd23 := dtrig _ (1855/512) (487/65536) (by norm_num) hx23
  have hc23 : (-4448817663/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-4414284539/5000000000) := cos_encl2 _ (1855/512) (isub (-4448817663/5000000000) (-4414284539/5000000000) (imul_py (-110790307/125000000) (-2215744961/2500000000) pt63.1 hd23.1 (by norm_num)) (imul_nx (-17205383/5000000000) (17205383/5000000000) pt63.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-469654863/1000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-4564694993/10000000000) := sin_encl2 _ (1855/512) (iadd (-469654863/1000000000) (-4564694993/10000000000) (imul_py (-4630685739/10000000000) (-1157639471/2500000000) pt63.2 hd23.1 (by norm_num)) (imul_nx (-65862891/10000000000) (65862891/10000000000) pt63.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-883291471/5000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-432882291/2500000000) := imul_px (-883291471/5000000000) (-432882291/2500000000) hp23 hc23 (by norm_num)
  have hi23 : (-93247727/1000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-223816069/2500000000) := imul_px (-93247727/1000000000) (-223816069/2500000000) hp23 hs23 (by norm_num)
  have hS23 : (-2673015647/1000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-25958413339/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (28781079449/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (14795654083/5000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (804631/4194304) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (3258733/16777216) := rpow_mid 24 (by norm_num) rp67 rp68 h1 h2
  have hx24 : (3842709/1048576) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (3858795/1048576) := imul_nn (3842709/1048576) (3858795/1048576) hT hL24 (by norm_num)
  have hd24 := dtrig _ (7521/2048) (8043/1048576) (by norm_num) hx24
  have hc24 : (-2165749949/2500000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (-8585091229/10000000000) := cos_encl2 _ (7521/2048) (isub (-2165749949/2500000000) (-8585091229/10000000000) (imul_py (-2156043091/2500000000) (-8623918661/10000000000) pt66.1 hd24.1 (by norm_num)) (imul_nx (-4853429/1250000000) (4853429/1250000000) pt66.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24 : (-1025626363/2000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (-2497840577/5000000000) := sin_encl2 _ (7521/2048) (iadd (-1025626363/2000000000) (-2497840577/5000000000) (imul_py (-5061980941/10000000000) (-1265458007/2500000000) pt66.2 hd24.1 (by norm_num)) (imul_nx (-33075437/5000000000) (33075437/5000000000) pt66.1 hd24.2 (by norm_num)) (by norm_num))
  have hr24 : (-841331581/5000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (-823477571/5000000000) := imul_px (-841331581/5000000000) (-823477571/5000000000) hp24 hc24 (by norm_num)
  have hi24 : (-498032939/5000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (-7666931/80000000) := imul_px (-498032939/5000000000) (-7666931/80000000) hp24 hs24 (by norm_num)
  have hS24 : (-1775801227/625000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (-27605368481/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (27785013571/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (28632941791/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have e1 := imul_nx (13263516887/10000000000) (1376245951/1000000000) hM hS24 (by norm_num)
  have e2 := imul_nn (16019796887/5000000000) (16575788959/5000000000) hT hI24 (by norm_num)
  have e3 := icmul (-2523994743/625000000) (-2470432713/625000000) (((24:ℕ)):ℝ) (by positivity) hr24 (by norm_num)
  have hPR : (4919194773/10000000000) ≤ PRe 24 σ t ∧ PRe 24 σ t ≤ (369355701/500000000) := iadd (4919194773/10000000000) (369355701/500000000) (iadd (45303110661/10000000000) (11728509357/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-32896717731/10000000000) (-31832440529/10000000000) hT hS24 (by norm_num)
  have f2 := imul_py (-13869081181/10000000000) (-13349830739/10000000000) hM hI24 (by norm_num)
  have f3 := icmul (-1494098817/625000000) (-23000793/10000000) (((24:ℕ)):ℝ) (by positivity) hi24 (by norm_num)
  have hPI : (431738251/1250000000) ≤ PIm 24 σ t ∧ PIm 24 σ t ≤ (1485555431/2500000000) := isub (431738251/1250000000) (1485555431/2500000000) (isub (-1221680437/625000000) (-4490839837/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (4919194773/10000000000)^2 ≤ PRe 24 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (431738251/1250000000)^2 ≤ PIm 24 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 24 σ t (33/64) (133/256) (741/640) (3258733/16777216) (4919194773/10000000000) (431738251/1250000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp24.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx1 (σ t : ℝ) (h1 : (133/256) ≤ σ) (h2 : σ ≤ (67/128)) (h3 : (369/320) ≤ t) (h4 : t ≤ (741/640)) : ZC σ t := by
  refine ⟨20, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (369/320) ≤ t ∧ t ≤ (741/640) := ⟨h3, h4⟩
  have hM : (-123/256) ≤ σ - 1 ∧ σ - 1 ≤ (-61/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5851881/8388608) := rpow_mid 2 (by norm_num) rp69 rp70 h1 h2
  have hx2 : (837841/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (841519/1048576) := imul_nn (837841/1048576) (841519/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (205/256) (1839/1048576) (by norm_num) hx2
  have hc2 : (1737214833/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (871756401/1250000000) := cos_encl2 _ (205/256) (isub (1737214833/2500000000) (871756401/1250000000) (imul_nn (1740362479/2500000000) (435091289/625000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-1573823/1250000000) (1573823/1250000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (179169541/250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (17978027/25000000) := sin_encl2 _ (205/256) (iadd (179169541/250000000) (17978027/25000000) (imul_nn (7178990699/10000000000) (7179001741/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-12209059/10000000000) (12209059/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4834405031/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1216272049/2500000000) := imul_nn (4834405031/10000000000) (1216272049/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (2493008101/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2508289209/5000000000) := imul_nn (2493008101/5000000000) (2508289209/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (14834405031/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3716272049/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2493008101/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2508289209/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (18517/32768) := rpow_mid 3 (by norm_num) rp71 rp72 h1 h2
  have hx3 : (1328375/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1334025/1048576) := imul_nn (1328375/1048576) (1334025/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (325/256) (2825/1048576) (by norm_num) hx3
  have hc3 : (588309351/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2993013353/10000000000) := cos_encl2 _ (325/256) (isub (588309351/2000000000) (2993013353/10000000000) (imul_nn (2967274669/10000000000) (2967285439/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-12863957/5000000000) (12863957/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9541589779/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (597350809/625000000) := sin_encl2 _ (325/256) (iadd (9541589779/10000000000) (597350809/625000000) (imul_nn (298424501/312500000) (9549618691/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-7994253/10000000000) (7994253/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (827565743/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1691333871/10000000000) := imul_nn (827565743/5000000000) (1691333871/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1073760643/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5400949673/10000000000) := imul_nn (1073760643/2000000000) (5400949673/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (16489536517/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16556422067/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (10354819417/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10417528091/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8164527/16777216) := rpow_mid 4 (by norm_num) rp73 rp74 h1 h2
  have hx4 : (838111/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (841761/524288) := imul_nn (838111/524288) (841761/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3281/2048) (1825/524288) (by norm_num) hx4
  have hc4 : (-21705361/625000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-55539931/2000000000) := cos_encl2 _ (3281/2048) (isub (-21705361/625000000) (-55539931/2000000000) (imul_py (-312493663/10000000000) (-39061471/1250000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-34792113/10000000000) (34792113/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4996983937/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2499050989/2500000000) := sin_encl2 _ (3281/2048) (iadd (4996983937/5000000000) (2499050989/2500000000) (imul_nn (9995055637/10000000000) (9995116193/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_nx (-1087763/10000000000) (1087763/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-84502223/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-134410877/10000000000) := imul_px (-84502223/5000000000) (-134410877/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (2418616609/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (972917999/2000000000) := imul_nn (2418616609/5000000000) (972917999/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (16320532071/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1642201119/1000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3038410527/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7641059043/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3635409/8388608) := rpow_mid 5 (by norm_num) rp75 rp76 h1 h2
  have hx5 : (973017/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (977191/524288) := imul_nn (973017/524288) (977191/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3809/2048) (2087/524288) (by norm_num) hx5
  have hc5 : (-2888734967/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2812402759/10000000000) := cos_encl2 _ (3809/2048) (isub (-2888734967/10000000000) (-2812402759/10000000000) (imul_py (-712645039/2500000000) (-285055757/1000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-38154811/10000000000) (38154811/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9573679583/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9596449773/10000000000) := sin_encl2 _ (3809/2048) (iadd (9573679583/10000000000) (9596449773/10000000000) (imul_nn (9585026707/10000000000) (9585102649/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-2836781/2500000000) (2836781/2500000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-625952071/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1211184369/10000000000) := imul_px (-625952071/5000000000) (-1211184369/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (4122983819/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2079428427/5000000000) := imul_nn (4122983819/10000000000) (2079428427/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (15068627929/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (15210826821/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (9657518227/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (972048747/500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3306863/8388608) := rpow_mid 6 (by norm_num) rp77 rp78 h1 h2
  have hx6 : (1083233/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1087647/524288) := imul_nn (1083233/524288) (1087647/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (265/128) (2207/524288) (by norm_num) hx6
  have hc6 : (-2413480303/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-950602929/2000000000) := cos_encl2 _ (265/128) (isub (-2413480303/5000000000) (-950602929/2000000000) (imul_py (-2395004423/5000000000) (-957993281/2000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-461897/125000000) (461897/125000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4378951387/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (2199576953/2500000000) := sin_encl2 _ (265/128) (iadd (4378951387/5000000000) (2199576953/2500000000) (imul_nn (1755613281/2000000000) (8778144181/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-20163631/10000000000) (20163631/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-380566059/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1860610303/10000000000) := imul_px (-380566059/2000000000) (-1860610303/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (1714179879/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3468370267/10000000000) := imul_nn (1714179879/5000000000) (3468370267/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (6582898817/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (6675108259/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (5685849053/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22909345207/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6104713/16777216) := rpow_mid 7 (by norm_num) rp79 rp80 h1 h2
  have hx7 : (588219/262144) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (590661/262144) := imul_nn (588219/262144) (590661/262144) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4605/2048) (1221/262144) (by norm_num) hx7
  have hc7 : (-252264617/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-6233980429/10000000000) := cos_encl2 _ (4605/2048) (isub (-252264617/400000000) (-6233980429/10000000000) (imul_py (-195947873/312500000) (-3135131959/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-36283489/10000000000) (36283489/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (7760635269/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (781913099/1000000000) := sin_encl2 _ (4605/2048) (iadd (7760635269/10000000000) (781913099/1000000000) (imul_nn (7789840879/10000000000) (389496269/500000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-2920561/1000000000) (2920561/1000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-35855991/156250000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-281396849/1250000000) := imul_px (-35855991/156250000) (-281396849/1250000000) hp7 hc7 (by norm_num)
  have hi7 : (1401235269/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (177821333/625000000) := imul_nn (1401235269/5000000000) (177821333/625000000) hp7 hs7 (by norm_num)
  have hS7 : (1087101421/1000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (5549520863/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (102183467/40000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (5150897307/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2847781/8388608) := rpow_mid 8 (by norm_num) rp81 rp82 h1 h2
  have hx8 : (1257167/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1262385/524288) := imul_nn (1257167/524288) (1262385/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4921/2048) (2609/524288) (by norm_num) hx8
  have hc8 : (-3713272861/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1471887303/2000000000) := cos_encl2 _ (4921/2048) (isub (-3713272861/5000000000) (-1471887303/2000000000) (imul_py (-924129611/1250000000) (-7392945349/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-16754417/5000000000) (16754417/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (6696848383/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (6770511293/10000000000) := sin_encl2 _ (4921/2048) (iadd (6696848383/10000000000) (6770511293/10000000000) (imul_nn (134672763/200000000) (3366860763/5000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-36789767/10000000000) (36789767/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2521178223/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1239091061/5000000000) := imul_px (-2521178223/10000000000) (-1239091061/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (281883163/1250000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (18387731/80000000) := imul_nn (281883163/1250000000) (18387731/80000000) hp8 hs8 (by norm_num)
  have hS8 : (8349835987/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (2155214901/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (13900466027/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2805295291/1000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5357489/16777216) := rpow_mid 9 (by norm_num) rp83 rp84 h1 h2
  have hx9 : (1328375/524288) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1334025/524288) := imul_nn (1328375/524288) (1334025/524288) hT hL9 (by norm_num)
  have hd9 := dtrig _ (325/128) (2825/524288) (by norm_num) hx9
  have hc9 : (-8269580251/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4104193497/5000000000) := cos_encl2 _ (325/128) (isub (-8269580251/10000000000) (-4104193497/5000000000) (imul_py (-329561737/400000000) (-411946191/500000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-15268413/5000000000) (15268413/5000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (2811406259/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (2855841503/5000000000) := sin_encl2 _ (325/128) (iadd (2811406259/5000000000) (2855841503/5000000000) (imul_nn (2833603313/5000000000) (2833644449/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-11098527/2500000000) (11098527/2500000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2640735223/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-649697673/2500000000) := imul_px (-2640735223/10000000000) (-649697673/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (1780192971/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1823918753/10000000000) := imul_nn (1780192971/10000000000) (1823918753/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (1427275191/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (376379307/625000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (1183245001/400000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (29876871663/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5026691/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (317007/1048576) := rpow_mid 10 (by norm_num) rp85 rp86 h1 h2
  have hx10 : (2784145/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2795631/1048576) := imul_nn (2784145/1048576) (2795631/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5449/2048) (5743/1048576) (by norm_num) hx10
  have hc10 : (-4445452241/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-1105012071/1250000000) := cos_encl2 _ (5449/2048) (isub (-4445452241/5000000000) (-1105012071/1250000000) (imul_py (-8865567011/10000000000) (-8865434039/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-25337471/10000000000) (25337471/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (2288786903/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2337377879/5000000000) := sin_encl2 _ (5449/2048) (iadd (2288786903/5000000000) (2337377879/5000000000) (imul_nn (578266261/1250000000) (1156549869/2500000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-24278141/5000000000) (24278141/5000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2687910993/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-529723571/2000000000) := imul_px (-2687910993/10000000000) (-529723571/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (6857529/50000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (282655773/2000000000) := imul_nn (6857529/50000000) (282655773/2000000000) hp10 hs10 (by norm_num)
  have hS10 : (3021189771/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3373451057/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (1238105233/400000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (244454301/78125000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4782067/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4827075/16777216) := rpow_mid 11 (by norm_num) rp87 rp88 h1 h2
  have hx11 : (362375/131072) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (363897/131072) := imul_nn (362375/131072) (363897/131072) hT hL11 (by norm_num)
  have hd11 := dtrig _ (2837/1024) (761/131072) (by norm_num) hx11
  have hc11 : (-934039901/1000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-185962679/200000000) := cos_encl2 _ (2837/1024) (isub (-934039901/1000000000) (-185962679/200000000) (imul_py (-4659672509/5000000000) (-4659593971/5000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-2631749/1250000000) (2631749/1250000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (893024377/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (3680374291/10000000000) := sin_encl2 _ (2837/1024) (iadd (893024377/2500000000) (3680374291/10000000000) (imul_nn (3626205339/10000000000) (181313323/500000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-54107831/10000000000) (54107831/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2687383089/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1325139389/5000000000) := imul_px (-2687383089/10000000000) (-1325139389/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (203633423/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (132362863/1250000000) := imul_nn (203633423/2000000000) (132362863/1250000000) hp11 hs11 (by norm_num)
  have hS11 : (166903341/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (723172279/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1598539897/500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4043631679/1250000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4569153/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4613725/16777216) := rpow_mid 12 (by norm_num) rp89 rp90 h1 h2
  have hx12 : (751077/262144) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (754203/262144) := imul_nn (751077/262144) (754203/262144) hT hL12 (by norm_num)
  have hd12 := dtrig _ (735/256) (1563/262144) (by norm_num) hx12
  have hc12 : (-9652309219/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9620273557/10000000000) := cos_encl2 _ (735/256) (isub (-9652309219/10000000000) (-9620273557/10000000000) (imul_py (-1204547129/1250000000) (-602262859/625000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-15932187/10000000000) (15932187/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (1307309581/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1364788993/5000000000) := sin_encl2 _ (735/256) (iadd (1307309581/5000000000) (1364788993/5000000000) (imul_nn (106882993/400000000) (2672122323/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-57455663/10000000000) (57455663/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-663594907/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1310005837/5000000000) := imul_px (-663594907/2500000000) (-1310005837/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (14241451/200000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (750632417/10000000000) := imul_nn (14241451/200000000) (750632417/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-1160286473/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-379367879/2000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3268287049/1000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (33099685849/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4381673/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (553225/2097152) := rpow_mid 13 (by norm_num) rp91 rp92 h1 h2
  have hx13 : (775345/262144) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (778575/262144) := imul_nn (775345/262144) (778575/262144) hT hL13 (by norm_num)
  have hd13 := dtrig _ (3035/1024) (1615/262144) (by norm_num) hx13
  have hc13 : (-2463343803/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-983140513/1000000000) := cos_encl2 _ (3035/1024) (isub (-2463343803/2500000000) (-983140513/1000000000) (imul_py (-2460620891/2500000000) (-4921148389/5000000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-85091/78125000) (85091/78125000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (1707242769/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (1828550209/10000000000) := sin_encl2 _ (3035/1024) (iadd (1707242769/10000000000) (1828550209/10000000000) (imul_nn (1767879713/10000000000) (353582653/2000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-3789809/625000000) (3789809/625000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-81228219/312500000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2567649031/10000000000) := imul_px (-81228219/312500000) (-2567649031/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (222938643/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (241184161/5000000000) := imul_nn (222938643/5000000000) (241184161/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-2459937977/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-2232244213/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (129409171/39062500) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (33582054171/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2107479/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4258639/16777216) := rpow_mid 14 (by norm_num) rp93 rp94 h1 h2
  have hx14 : (398865/131072) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (400495/131072) := imul_nn (398865/131072) (400495/131072) hT hL14 (by norm_num)
  have hd14 := dtrig _ (6245/2048) (815/131072) (by norm_num) hx14
  have hc14 : (-9963185231/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9951533621/10000000000) := cos_encl2 _ (6245/2048) (isub (-9963185231/10000000000) (-9951533621/10000000000) (imul_py (-9957455673/10000000000) (-9957263179/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_px (-2864779/5000000000) (2864779/5000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (17190413/200000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (983368519/10000000000) := sin_encl2 _ (6245/2048) (iadd (17190413/200000000) (983368519/10000000000) (imul_nn (921435677/10000000000) (230363373/2500000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-61915027/10000000000) (61915027/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-316125223/1250000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-1250067241/5000000000) := imul_px (-316125223/1250000000) (-1250067241/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (26992287/1250000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (249613019/10000000000) := imul_nn (26992287/1250000000) (249613019/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-3724438869/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-1741155727/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (4168085759/1250000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (3383166719/1000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4065457/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (513587/2097152) := rpow_mid 15 (by norm_num) rp95 rp96 h1 h2
  have hx15 : (3274071/1048576) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (3287721/1048576) := imul_nn (3274071/1048576) (3287721/1048576) hT hL15 (by norm_num)
  have hd15 := dtrig _ (801/256) (6825/1048576) (by norm_num) hx15
  have hc15 : (-10000021001/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-2499539441/2500000000) := cos_encl2 _ (801/256) (isub (-10000021001/10000000000) (-2499539441/2500000000) (imul_py (-9999195287/10000000000) (-4999491739/5000000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-412857/5000000000) (412857/5000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (61774909/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (47985917/2500000000) := sin_encl2 _ (801/256) (iadd (61774909/10000000000) (47985917/2500000000) (imul_nn (15857243/1250000000) (126860633/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_nx (-13016607/2000000000) (13016607/2000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-2448978799/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-302844349/1250000000) := imul_px (-2448978799/10000000000) (-302844349/1250000000) hp15 hc15 (by norm_num)
  have hi15 : (14969303/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (47006499/10000000000) := imul_nn (14969303/10000000000) (47006499/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (-9897856537/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-93873777/100000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (266877243/80000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (33878673689/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (982603/4194304) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (124163/524288) := rpow_mid 16 (by norm_num) rp97 rp98 h1 h2
  have hx16 : (1676195/524288) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (1683037/524288) := imul_nn (1676195/524288) (1683037/524288) hT hL16 (by norm_num)
  have hd16 := dtrig _ (6561/2048) (3421/524288) (by norm_num) hx16
  have hc16 : (-199696353/200000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-9976516623/10000000000) := cos_encl2 _ (6561/2048) (isub (-199696353/200000000) (-9976516623/10000000000) (imul_py (-9980773373/10000000000) (-99805609/100000000) pt42.1 hd16.1 (by norm_num)) (imul_nx (-4044277/10000000000) (4044277/10000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-684933687/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-110934121/2000000000) := sin_encl2 _ (6561/2048) (iadd (-684933687/10000000000) (-110934121/2000000000) (imul_py (-77476093/1250000000) (-154948887/2500000000) pt42.2 hd16.1 (by norm_num)) (imul_nx (-65124943/10000000000) (65124943/10000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-2364625767/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-2337206641/10000000000) := imul_px (-2364625767/10000000000) (-2337206641/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (-81103727/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-32485783/2500000000) := imul_px (-81103727/5000000000) (-32485783/2500000000) hp16 hs16 (by norm_num)
  have hS16 : (-95800643/78125000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-11724584341/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (33197447921/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (33748730557/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3807645/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3850025/16777216) := rpow_mid 17 (by norm_num) rp99 rp100 h1 h2
  have hx17 : (3425749/1048576) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (3440171/1048576) := imul_nn (3425749/1048576) (3440171/1048576) hT hL17 (by norm_num)
  have hd17 := dtrig _ (6705/2048) (7211/1048576) (by norm_num) hx17
  have hc17 : (-4960820681/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-618953693/625000000) := cos_encl2 _ (6705/2048) (isub (-4960820681/5000000000) (-618953693/625000000) (imul_py (-9912567423/10000000000) (-9912333027/10000000000) pt45.1 hd17.1 (by norm_num)) (imul_nx (-9073939/10000000000) (9073939/10000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-346910117/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-625636447/5000000000) := sin_encl2 _ (6705/2048) (iadd (-346910117/2500000000) (-625636447/5000000000) (imul_py (-659736141/5000000000) (-32986027/250000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-34084093/5000000000) (34084093/5000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-1138406017/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-561894401/2500000000) := imul_px (-1138406017/5000000000) (-561894401/2500000000) hp17 hc17 (by norm_num)
  have hi17 : (-19902179/625000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-283980547/10000000000) := imul_px (-19902179/625000000) (-283980547/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (-7269647169/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-2794432389/2000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (32879013057/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3346475001/1000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (923853/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3737377/16777216) := rpow_mid 18 (by norm_num) rp101 rp102 h1 h2
  have hx18 : (3494861/1048576) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (3509299/1048576) := imul_nn (3494861/1048576) (3509299/1048576) hT hL18 (by norm_num)
  have hd18 := dtrig _ (855/256) (7219/1048576) (by norm_num) hx18
  have hc18 : (-4908842419/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-1223791683/1250000000) := cos_encl2 _ (855/256) (isub (-4908842419/5000000000) (-1223791683/1250000000) (imul_py (-2451031331/2500000000) (-4901946489/5000000000) pt48.1 hd18.1 (by norm_num)) (imul_nx (-6779757/5000000000) (6779757/5000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-407409419/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-951002973/5000000000) := sin_encl2 _ (855/256) (iadd (-407409419/2000000000) (-951002973/5000000000) (imul_py (-1969549859/10000000000) (-984751591/5000000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-16874309/2500000000) (16874309/2500000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-2187036843/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-67389227/312500000) := imul_px (-2187036843/10000000000) (-67389227/312500000) hp18 hc18 (by norm_num)
  have hi18 : (-90756571/2000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-52367863/1250000000) := imul_px (-90756571/2000000000) (-52367863/1250000000) hp18 hs18 (by norm_num)
  have hS18 : (-16726331181/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-16128617209/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (16212615101/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (16522903553/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3592295/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (56779/262144) := rpow_mid 19 (by norm_num) rp103 rp104 h1 h2
  have hx19 : (890059/262144) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (893749/262144) := imul_nn (890059/262144) (893749/262144) hT hL19 (by norm_num)
  have hd19 := dtrig _ (871/256) (1845/262144) (by norm_num) hx19
  have hc19 : (-9680110843/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4821791059/5000000000) := cos_encl2 _ (871/256) (isub (-9680110843/10000000000) (-4821791059/5000000000) (imul_py (-9661966133/10000000000) (-2415431707/2500000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-1814471/1000000000) (1814471/1000000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-2646065357/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2509997417/10000000000) := sin_encl2 _ (871/256) (iadd (-2646065357/10000000000) (-2509997417/10000000000) (imul_py (-1289031657/5000000000) (-128899973/500000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-68002043/10000000000) (68002043/10000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-1048330333/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-2064859379/10000000000) := imul_px (-1048330333/5000000000) (-2064859379/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-286561861/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-53743429/1000000000) := imul_px (-286561861/5000000000) (-53743429/1000000000) hp19 hs19 (by norm_num)
  have hS19 : (-18822991847/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-4548369147/2500000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (398151331/125000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (2031773301/625000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3497129/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1769149/8388608) := rpow_mid 20 (by norm_num) rp105 rp106 h1 h2
  have hx20 : (1811077/524288) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (1818491/524288) := imul_nn (1811077/524288) (1818491/524288) hT hL20 (by norm_num)
  have hd20 := dtrig _ (7089/2048) (3707/524288) (by norm_num) hx20
  have hc20 : (-9515109333/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-9470411327/10000000000) := cos_encl2 _ (7089/2048) (isub (-9515109333/10000000000) (-9470411327/10000000000) (imul_py (-4746439487/5000000000) (-4746320843/5000000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-22230359/10000000000) (22230359/10000000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-1605600673/5000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-1538441583/5000000000) := sin_encl2 _ (7089/2048) (iadd (-1605600673/5000000000) (-1538441583/5000000000) (imul_py (-196505097/625000000) (-39300037/125000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-33559897/5000000000) (33559897/5000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-2006727/10000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1974061137/10000000000) := imul_px (-2006727/10000000) (-1974061137/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-338619569/5000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-641361317/10000000000) := imul_px (-338619569/5000000000) (-641361317/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-20829718847/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-806701509/400000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (15587433671/5000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (31867011499/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have e1 := imul_nx (9611092197/10000000000) (5004014489/5000000000) hM hS20 (by norm_num)
  have e2 := imul_nn (35948518903/10000000000) (9224006063/2500000000) hT hI20 (by norm_num)
  have e3 := icmul (-2006727/500000) (-1974061137/500000000) (((20:ℕ)):ℝ) (by positivity) hr20 (by norm_num)
  have hPR : (54250711/100000000) ≤ PRe 20 σ t ∧ PRe 20 σ t ≤ (742283049/1000000000) := iadd (54250711/100000000) (742283049/1000000000) (iadd (455596111/100000000) (4690405323/1000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-24116908853/10000000000) (-23255691939/10000000000) hT hS20 (by norm_num)
  have f2 := imul_py (-7655551591/5000000000) (-14856772717/10000000000) hM hI20 (by norm_num)
  have f3 := icmul (-338619569/250000000) (-641361317/500000000) (((20:ℕ)):ℝ) (by positivity) hi20 (by norm_num)
  have hPI : (891772551/2500000000) ≤ PIm 20 σ t ∧ PIm 20 σ t ≤ (5600194003/10000000000) := isub (891772551/2500000000) (5600194003/10000000000) (isub (-1157517017/1250000000) (-7944588757/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (54250711/100000000)^2 ≤ PRe 20 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (891772551/2500000000)^2 ≤ PIm 20 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 20 σ t (133/256) (67/128) (741/640) (1769149/8388608) (54250711/100000000) (891772551/2500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp20.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx2 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (133/256)) (h3 : (741/640) ≤ t) (h4 : t ≤ (93/80)) : ZC σ t := by
  refine ⟨26, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (741/640) ≤ t ∧ t ≤ (93/80) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-123/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11703757/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (420759/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (422505/524288) := imul_nn (420759/524288) (422505/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1647/2048) (873/524288) (by norm_num) hx2
  have hc2 : (692487937/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (347443791/500000000) := cos_encl2 _ (1647/2048) (isub (692487937/1000000000) (347443791/500000000) (imul_nn (3468436393/5000000000) (1734220601/2500000000) pt107.1 hd2.1 (by norm_num)) (imul_px (-1499177/1250000000) (1499177/1250000000) pt107.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3595596559/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (288572181/400000000) := sin_encl2 _ (1647/2048) (iadd (3595596559/5000000000) (288572181/400000000) (imul_nn (1800685957/2500000000) (1440550763/2000000000) pt107.2 hd2.1 (by norm_num)) (imul_px (-1155071/1000000000) (1155071/1000000000) pt107.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4830783927/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2430334611/5000000000) := imul_nn (4830783927/10000000000) (2430334611/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (5016563939/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (100926679/200000000) := imul_nn (5016563939/10000000000) (100926679/200000000) hp2 hs2 (by norm_num)
  have hS2 : (14830783927/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7430334611/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (5016563939/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (100926679/200000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9480699/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1333465/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1339175/1048576) := imul_nn (1333465/1048576) (1339175/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1305/1024) (2855/1048576) (by norm_num) hx3
  have hc3 : (2894570157/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (736665381/2500000000) := cos_encl2 _ (1305/1024) (isub (2894570157/10000000000) (736665381/2500000000) (imul_nn (2920610427/10000000000) (1460310627/5000000000) pt108.1 hd3.1 (by norm_num)) (imul_px (-2604027/1000000000) (2604027/1000000000) pt108.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4778002973/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (598246599/625000000) := sin_encl2 _ (1305/1024) (iadd (4778002973/5000000000) (598246599/625000000) (imul_nn (9563958039/10000000000) (9563993491/10000000000) pt108.2 hd3.1 (by norm_num)) (imul_px (-7952093/10000000000) (7952093/10000000000) pt108.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (408925837/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (83615103/500000000) := imul_nn (408925837/2500000000) (83615103/500000000) hp3 hc3 (by norm_num)
  have hi3 : (16875121/31250000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5432311851/10000000000) := imul_nn (16875121/31250000) (5432311851/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (658659491/400000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8266485641/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (10416602659/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10478645801/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (4082261/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (420759/262144) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (422505/262144) := imul_nn (420759/262144) (422505/262144) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1647/1024) (873/262144) (by norm_num) hx4
  have hc4 : (-40921127/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-6853033/200000000) := cos_encl2 _ (1647/1024) (isub (-40921127/1000000000) (-6853033/200000000) (imul_py (-375932503/10000000000) (-375930417/10000000000) pt109.1 hd4.1 (by norm_num)) (imul_px (-33278767/10000000000) (33278767/10000000000) pt109.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (2497905971/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4997091591/5000000000) := sin_encl2 _ (1647/1024) (iadd (2497905971/2500000000) (4997091591/5000000000) (imul_nn (4996437913/5000000000) (249823281/250000000) pt109.2 hd4.1 (by norm_num)) (imul_nx (-625971/5000000000) (625971/5000000000) pt109.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-200221421/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-6669967/400000000) := imul_px (-200221421/10000000000) (-6669967/400000000) hp4 hc4 (by norm_num)
  have hi4 : (4862358153/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (978003151/2000000000) := imul_nn (4862358153/10000000000) (978003151/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (8133132927/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (16366222107/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3819740203/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3842165389/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7270813/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (15265/8192) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (15327/8192) := imul_nn (15265/8192) (15327/8192) hT hL5 (by norm_num)
  have hd5 := dtrig _ (239/128) (31/8192) (by norm_num) hx5
  have hc5 : (-2956898231/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2884493773/10000000000) := cos_encl2 _ (239/128) (isub (-2956898231/10000000000) (-2884493773/10000000000) (imul_py (-2920706459/10000000000) (-584137109/2000000000) pt110.1 hd5.1 (by norm_num)) (imul_px (-9047943/2500000000) (9047943/2500000000) pt110.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (597052907/625000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (191500399/200000000) := sin_encl2 _ (239/128) (iadd (597052907/625000000) (191500399/200000000) (imul_nn (9563898991/10000000000) (9563967471/10000000000) pt110.2 hd5.1 (by norm_num)) (imul_nx (-11052479/10000000000) (11052479/10000000000) pt110.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-1289526073/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-156258157/1250000000) := imul_px (-1289526073/10000000000) (-156258157/1250000000) hp5 hc5 (by norm_num)
  have hi5 : (517494683/1250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4175739881/10000000000) := imul_nn (517494683/1250000000) (4175739881/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (14976739781/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (15116156851/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (4854729569/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19544401437/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6613721/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (2175067/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2184101/1048576) := imul_nn (2175067/1048576) (2184101/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4257/2048) (4517/1048576) (by norm_num) hx6
  have hc6 : (-980069977/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-120625547/250000000) := cos_encl2 _ (4257/2048) (isub (-980069977/2000000000) (-120625547/250000000) (imul_py (-2431354221/5000000000) (-4862663323/10000000000) pt111.1 hd6.1 (by norm_num)) (imul_px (-37641443/10000000000) (37641443/10000000000) pt111.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (871705301/1000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4379514361/5000000000) := sin_encl2 _ (4257/2048) (iadd (871705301/1000000000) (4379514361/5000000000) (imul_nn (1092250041/1250000000) (2184520351/2500000000) pt111.2 hd6.1 (by norm_num)) (imul_nx (-10473659/5000000000) (10473659/5000000000) pt111.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-972664431/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1902064593/10000000000) := imul_px (-972664431/5000000000) (-1902064593/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (3436336311/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3477137709/10000000000) := imul_nn (3436336311/10000000000) (3477137709/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (13031410919/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (6607046129/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (22855254587/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (11510769573/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1526177/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (1180973/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1186003/524288) := imul_nn (1180973/524288) (1186003/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4623/2048) (2515/524288) (by norm_num) hx7
  have hc7 : (-6375657341/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1260275951/2000000000) := cos_encl2 _ (4623/2048) (isub (-6375657341/10000000000) (-1260275951/2000000000) (imul_py (-6338555013/10000000000) (-6338482083/10000000000) pt112.1 hd7.1 (by norm_num)) (imul_px (-4637791/1250000000) (4637791/1250000000) pt112.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (7704019951/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (776492081/1000000000) := sin_encl2 _ (4623/2048) (iadd (7704019951/10000000000) (776492081/1000000000) (imul_nn (1546885177/2000000000) (1933628719/2500000000) pt112.2 hd7.1 (by norm_num)) (imul_nx (-15202967/5000000000) (15202967/5000000000) pt112.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-233760693/1000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1146438223/5000000000) := imul_px (-233760693/1000000000) (-1146438223/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (87601677/312500000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (569394863/2000000000) := imul_nn (87601677/312500000) (569394863/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (10693803989/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2730303953/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (25658508251/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (25868513461/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5695557/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5742015/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (2524555/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2535029/1048576) := imul_nn (2524555/1048576) (2535029/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4941/2048) (5237/1048576) (by norm_num) hx8
  have hc8 : (-936463873/1250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7425080627/10000000000) := cos_encl2 _ (4941/2048) (isub (-936463873/1250000000) (-7425080627/10000000000) (imul_py (-7458442317/10000000000) (-3729174647/5000000000) pt113.1 hd8.1 (by norm_num)) (imul_px (-33268667/10000000000) (33268667/10000000000) pt113.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (6623870493/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (6698454349/10000000000) := sin_encl2 _ (4941/2048) (iadd (6623870493/10000000000) (6698454349/10000000000) (imul_nn (6661120881/10000000000) (6661203961/10000000000) pt113.2 hd8.1 (by norm_num)) (imul_nx (-9312597/2500000000) (9312597/2500000000) pt113.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2564043811/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-504135727/2000000000) := imul_px (-2564043811/10000000000) (-504135727/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (2195979/9765625) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1146275561/5000000000) := imul_nn (2195979/9765625) (1146275561/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (4064880089/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (8400537177/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (27907190747/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (28161064583/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1339371/4194304) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2701835/8388608) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (1333775/524288) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1339377/524288) := imul_nn (1333775/524288) (1339377/524288) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5221/2048) (2801/524288) (by norm_num) hx9
  have hc9 : (-1040818199/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8266778249/10000000000) := cos_encl2 _ (5221/2048) (isub (-1040818199/1250000000) (-8266778249/10000000000) (imul_py (-8296721123/10000000000) (-4148301359/5000000000) pt114.1 hd9.1 (by norm_num)) (imul_px (-29824469/10000000000) (29824469/10000000000) pt114.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (5538105299/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (5626835161/10000000000) := sin_encl2 _ (5221/2048) (iadd (5538105299/10000000000) (5626835161/10000000000) (imul_nn (1116486079/2000000000) (1116502013/2000000000) pt114.2 hd9.1 (by norm_num)) (imul_nx (-5540637/1250000000) (5540637/1250000000) pt114.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-1340922851/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-329979749/1250000000) := imul_px (-1340922851/5000000000) (-329979749/1250000000) hp9 hc9 (by norm_num)
  have hi9 : (1768488319/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (14498501/80000000) := imul_nn (1768488319/10000000000) (14498501/80000000) hp9 hs9 (by norm_num)
  have hS9 : (1361978619/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1152139837/2000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (14837839533/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (3746672151/1250000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5072107/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5117939/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (2795463/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2806841/1048576) := imul_nn (2795463/1048576) (2806841/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5471/2048) (5689/1048576) (by norm_num) hx10
  have hc10 : (-4469665569/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8890037741/10000000000) := cos_encl2 _ (5471/2048) (isub (-4469665569/5000000000) (-8890037741/10000000000) (imul_py (-8914750043/10000000000) (-2228654709/2500000000) pt115.1 hd10.1 (by norm_num)) (imul_px (-4916219/2000000000) (4916219/2000000000) pt115.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (896453113/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (572383171/1250000000) := sin_encl2 _ (5471/2048) (iadd (896453113/2000000000) (572383171/1250000000) (imul_nn (36245057/80000000) (566337351/1250000000) pt115.2 hd10.1 (by norm_num)) (imul_nx (-302291/62500000) (302291/62500000) pt115.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2726969211/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-671911577/2500000000) := imul_px (-2726969211/10000000000) (-671911577/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (1355083617/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (279371467/2000000000) := imul_nn (1355083617/10000000000) (279371467/2000000000) hp10 hs10 (by norm_num)
  have hS10 : (544189053/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3073052877/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (31030762683/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (31370234543/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2413535/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2436251/8388608) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (1455383/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1461481/524288) := imul_nn (1455383/524288) (1461481/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5697/2048) (3049/524288) (by norm_num) hx11
  have hc11 : (-37519839/40000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-9338844273/10000000000) := cos_encl2 _ (5697/2048) (isub (-37519839/40000000) (-9338844273/10000000000) (imul_py (-9359481147/10000000000) (-2339830719/2500000000) pt116.1 hd11.1 (by norm_num)) (imul_px (-20478603/10000000000) (20478603/10000000000) pt116.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (433361213/1250000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (357580949/1000000000) := sin_encl2 _ (5697/2048) (iadd (433361213/1250000000) (357580949/1000000000) (imul_nn (3521319823/10000000000) (3521379371/10000000000) pt116.2 hd11.1 (by norm_num)) (imul_nx (-54430119/10000000000) (54430119/10000000000) pt116.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-1362081547/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1343466491/5000000000) := imul_px (-1362081547/5000000000) (-1343466491/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (997478919/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (207700001/2000000000) := imul_nn (997478919/10000000000) (207700001/2000000000) hp11 hs11 (by norm_num)
  have hS11 : (-3217829/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (77223979/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (16014120801/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (8102183637/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (576715/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4658727/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (1508335/524288) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1514513/524288) := imul_nn (1508335/524288) (1514513/524288) hT hL12 (by norm_num)
  have hd12 := dtrig _ (369/128) (3089/524288) (by norm_num) hx12
  have hc12 : (-1936421157/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-301618237/312500000) := cos_encl2 _ (369/128) (isub (-1936421157/2000000000) (-301618237/312500000) (imul_py (-9667028579/10000000000) (-966686079/1000000000) pt117.1 hd12.1 (by norm_num)) (imul_px (-7538603/5000000000) (7538603/5000000000) pt117.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (62550363/250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (523194267/2000000000) := sin_encl2 _ (369/128) (iadd (62550363/250000000) (523194267/2000000000) (imul_nn (2558970719/10000000000) (79969223/312500000) pt117.2 hd12.1 (by norm_num)) (imul_nx (-56956199/10000000000) (56956199/10000000000) pt117.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-672136063/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2654232201/10000000000) := imul_px (-672136063/2500000000) (-2654232201/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (137610369/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (363203773/5000000000) := imul_nn (137610369/2000000000) (363203773/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-2691762081/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-1134056153/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (32716293447/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (16567571047/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4425795/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2235183/8388608) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (778415/262144) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (781649/262144) := imul_nn (778415/262144) (781649/262144) hT hL13 (by norm_num)
  have hd13 := dtrig _ (3047/1024) (1617/262144) (by norm_num) hx13
  have hc13 : (-1974543587/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9852144437/10000000000) := cos_encl2 _ (3047/1024) (isub (-1974543587/2000000000) (-9852144437/10000000000) (imul_py (-9862525001/10000000000) (-9862337371/10000000000) pt118.1 hd13.1 (by norm_num)) (imul_px (-5096467/5000000000) (5096467/5000000000) pt118.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (397896453/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (214161071/1250000000) := sin_encl2 _ (3047/1024) (iadd (397896453/2500000000) (214161071/1250000000) (imul_nn (1652421471/10000000000) (1652452909/10000000000) pt118.2 hd13.1 (by norm_num)) (imul_nx (-60835659/10000000000) (60835659/10000000000) pt118.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-1315315443/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-519795079/2000000000) := imul_px (-1315315443/5000000000) (-519795079/2000000000) hp13 hc13 (by norm_num)
  have hi13 : (13120533/312500000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (228256791/5000000000) := imul_nn (13120533/312500000) (228256791/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-5322392967/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-4867087701/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (33136150503/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (8397913919/2500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2129317/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (268923/1048576) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14 : (3203549/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3216931/1048576) := imul_nn (3203549/1048576) (3216931/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (3135/1024) (6691/1048576) (by norm_num) hx14
  have hc14 : (-4986532757/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9962655001/10000000000) := cos_encl2 _ (3135/1024) (isub (-4986532757/5000000000) (-9962655001/10000000000) (imul_py (-4983980863/5000000000) (-9967758789/10000000000) pt119.1 hd14.1 (by norm_num)) (imul_px (-1275947/2500000000) (1275947/2500000000) pt119.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (23006709/312500000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (863442797/10000000000) := sin_encl2 _ (3135/1024) (iadd (23006709/312500000) (863442797/10000000000) (imul_nn (3999103/50000000) (159967377/2000000000) pt119.2 hd14.1 (by norm_num)) (imul_nx (-7950739/1250000000) (7950739/1250000000) pt119.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-2557741831/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-2528864223/10000000000) := imul_px (-2557741831/10000000000) (-2528864223/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (186876589/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (221442821/10000000000) := imul_nn (186876589/10000000000) (221442821/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-3940067399/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-1848987981/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (8330756773/2500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (33813098497/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4108691/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2076195/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15 : (3287385/1048576) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (3301031/1048576) := imul_nn (3287385/1048576) (3301031/1048576) hT hL15 (by norm_num)
  have hd15 := dtrig _ (3217/1024) (6823/1048576) (by norm_num) hx15
  have hc15 : (-500000029/500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-4999893859/5000000000) := cos_encl2 _ (3217/1024) (isub (-500000029/500000000) (-4999893859/5000000000) (imul_py (-1) (-4999894149/5000000000) pt120.1 hd15.1 (by norm_num)) (imul_nx (-29/500000000) (29/500000000) pt120.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (-65158289/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (4061257/625000000) := sin_encl2 _ (3217/1024) (iadd (-65158289/10000000000) (4061257/625000000) (imul_py (-8909/1000000000) (-89087/10000000000) pt120.2 hd15.1 (by norm_num)) (imul_nx (-65069199/10000000000) (65069199/10000000000) pt120.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-2475017453/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-76528709/312500000) := imul_px (-2475017453/10000000000) (-76528709/312500000) hp15 hc15 (by norm_num)
  have hi15 : (-1612679/1000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (16082691/10000000000) := imul_px (-1612679/1000000000) (16082691/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (-10355152251/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-2461217653/2500000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (16653450151/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (8457295297/2500000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3973211/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16 : (3366073/1048576) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3380039/1048576) := imul_nn (3366073/1048576) (3380039/1048576) hT hL16 (by norm_num)
  have hd16 := dtrig _ (1647/512) (6983/1048576) (by norm_num) hx16
  have hc16 : (-9976738463/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-9966510319/10000000000) := cos_encl2 _ (1647/512) (isub (-9976738463/10000000000) (-9966510319/10000000000) (imul_py (-9971734951/10000000000) (-9971513831/10000000000) pt121.1 hd16.1 (by norm_num)) (imul_nx (-625439/1250000000) (625439/1250000000) pt121.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-408870189/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-342455011/5000000000) := sin_encl2 _ (1647/512) (iadd (-408870189/5000000000) (-342455011/5000000000) (imul_py (-751333531/10000000000) (-751316869/10000000000) pt121.2 hd16.1 (by norm_num)) (imul_nx (-66406847/10000000000) (66406847/10000000000) pt121.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-1194220497/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-472057443/2000000000) := imul_px (-1194220497/5000000000) (-472057443/2000000000) hp16 hc16 (by norm_num)
  have hi16 : (-195767851/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-40550411/2500000000) := imul_px (-195767851/10000000000) (-40550411/2500000000) hp16 hs16 (by norm_num)
  have hS16 : (-2548718649/2000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-12205157827/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (33111132451/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (4208372443/1250000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (962505/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1946435/8388608) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17 : (3439675/1048576) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (3453893/1048576) := imul_nn (3439675/1048576) (3453893/1048576) hT hL17 (by norm_num)
  have hd17 := dtrig _ (1683/512) (7109/1048576) (by norm_num) hx17
  have hc17 : (-990414189/1000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-2471063237/2500000000) := cos_encl2 _ (1683/512) (isub (-990414189/1000000000) (-2471063237/2500000000) (imul_py (-1978862223/2000000000) (-9894083723/10000000000) pt122.1 hd17.1 (by norm_num)) (imul_nx (-393231/400000000) (393231/400000000) pt122.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-303423453/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-276584719/2000000000) := sin_encl2 _ (1683/512) (iadd (-303423453/2000000000) (-276584719/2000000000) (imul_py (-1450037093/10000000000) (-1450003767/10000000000) pt122.2 hd17.1 (by norm_num)) (imul_nx (-16770043/2500000000) (16770043/2500000000) pt122.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-1149044539/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-1134114609/5000000000) := imul_px (-1149044539/5000000000) (-1134114609/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (-352021473/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-158676013/5000000000) := imul_px (-352021473/10000000000) (-158676013/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (-15041682323/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-2894677409/2000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (16379555489/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (16674813759/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (934343/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3779813/16777216) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18 : (877267/262144) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (880941/262144) := imul_nn (877267/262144) (880941/262144) hT hL18 (by norm_num)
  have hd18 := dtrig _ (1717/512) (1837/262144) (by norm_num) hx18
  have hc18 : (-2447755561/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9761302601/10000000000) := cos_encl2 _ (1717/512) (isub (-2447755561/2500000000) (-9761302601/10000000000) (imul_py (-9776282443/10000000000) (-4888021201/5000000000) pt123.1 hd18.1 (by norm_num)) (imul_nx (-14739801/10000000000) (14739801/10000000000) pt123.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-1085955327/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-81393699/400000000) := sin_encl2 _ (1717/512) (iadd (-1085955327/5000000000) (-81393699/400000000) (imul_py (-525850597/2500000000) (-2103350741/10000000000) pt123.2 hd18.1 (by norm_num)) (imul_nx (-34254133/5000000000) (34254133/5000000000) pt123.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-34466603/156250000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1087236971/5000000000) := imul_px (-34466603/156250000) (-1087236971/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (-122329833/2500000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-90658227/2000000000) := imul_px (-122329833/2500000000) (-90658227/2000000000) hp18 hs18 (by norm_num)
  have hS18 : (-3449508983/2000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-16647860987/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (16134895823/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (32896336383/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3633851/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3675893/16777216) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19 : (3574709/1048576) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (3589195/1048576) := imul_nn (3574709/1048576) (3589195/1048576) hT hL19 (by norm_num)
  have hd19 := dtrig _ (1749/512) (7243/1048576) (by norm_num) hx19
  have hc19 : (-9644535919/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9606868997/10000000000) := cos_encl2 _ (1749/512) (isub (-9644535919/10000000000) (-9606868997/10000000000) (imul_py (-4812908639/5000000000) (-4812793819/5000000000) pt124.1 hd19.1 (by norm_num)) (imul_nx (-18718641/10000000000) (18718641/10000000000) pt124.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-694101357/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2643360821/10000000000) := sin_encl2 _ (1749/512) (iadd (-694101357/2500000000) (-2643360821/10000000000) (imul_py (-54198309/200000000) (-2709850799/10000000000) pt124.2 hd19.1 (by norm_num)) (imul_nx (-33244989/5000000000) (33244989/5000000000) pt124.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-52828017/250000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-2080794007/10000000000) := imul_px (-52828017/250000000) (-2080794007/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-608311253/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-114507429/2000000000) := imul_px (-608311253/10000000000) (-114507429/2000000000) hp19 hs19 (by norm_num)
  have hS19 : (-3872133119/2000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-9364327497/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (31661480393/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (16161899619/5000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3538293/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3579947/16777216) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20 : (3636981/1048576) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (3651851/1048576) := imul_nn (3636981/1048576) (3651851/1048576) hT hL20 (by norm_num)
  have hd20 := dtrig _ (3559/1024) (7435/1048576) (by norm_num) hx20
  have hc20 : (-9470652261/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-4711963207/5000000000) := cos_encl2 _ (3559/1024) (isub (-9470652261/10000000000) (-4711963207/5000000000) (imul_py (-9447408083/10000000000) (-295224081/312500000) pt125.1 hd20.1 (by norm_num)) (imul_nx (-11622089/5000000000) (11622089/5000000000) pt125.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-3345169999/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-16055563/50000000) := sin_encl2 _ (3559/1024) (iadd (-3345169999/10000000000) (-16055563/50000000) (imul_py (-409772813/1250000000) (-655620019/2000000000) pt125.2 hd20.1 (by norm_num)) (imul_nx (-13397499/2000000000) (13397499/2000000000) pt125.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-404172339/2000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-496873451/2500000000) := imul_px (-404172339/2000000000) (-496873451/2500000000) hp20 hc20 (by norm_num)
  have hi20 : (-71379729/1000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-84652433/1250000000) := imul_px (-71379729/1000000000) (-84652433/1250000000) hp20 hs20 (by norm_num)
  have hS20 : (-2138152729/1000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-10358074399/5000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (30947683103/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (15823289887/5000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (862433/4194304) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (54547/262144) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21 : (3696215/1048576) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (3711401/1048576) := imul_nn (3696215/1048576) (3711401/1048576) hT hL21 (by norm_num)
  have hd21 := dtrig _ (3617/1024) (7593/1048576) (by norm_num) hx21
  have hc21 : (-4637125767/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9218863423/10000000000) := cos_encl2 _ (3617/1024) (isub (-4637125767/5000000000) (-9218863423/10000000000) (imul_py (-9246678693/10000000000) (-1155804533/1250000000) pt126.1 hd21.1 (by norm_num)) (imul_nx (-27572841/10000000000) (27572841/10000000000) pt126.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-968675993/2500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-935172283/2500000000) := sin_encl2 _ (3617/1024) (iadd (-968675993/2500000000) (-935172283/2500000000) (imul_py (-951936617/2500000000) (-951911659/2500000000) pt126.2 hd21.1 (by norm_num)) (imul_nx (-1046211/156250000) (1046211/156250000) pt126.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-385957793/2000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-1895583161/10000000000) := imul_px (-385957793/2000000000) (-1895583161/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-806249533/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-769160687/10000000000) := imul_px (-806249533/10000000000) (-769160687/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-4662263251/2000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-22611731959/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (3014143357/1000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (30877419087/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (841839/4194304) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (1704133/8388608) := rpow_mid 22 (by norm_num) rp61 rp62 h1 h2
  have hx22 : (3752369/1048576) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (3767887/1048576) := imul_nn (3752369/1048576) (3767887/1048576) hT hL22 (by norm_num)
  have hd22 := dtrig _ (459/128) (7759/1048576) (by norm_num) hx22
  have hc22 : (-4530366549/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-281152171/312500000) := cos_encl2 _ (459/128) (isub (-4530366549/5000000000) (-281152171/312500000) (imul_py (-9028924877/10000000000) (-9028677693/10000000000) pt127.1 hd22.1 (by norm_num)) (imul_nx (-31808221/10000000000) (31808221/10000000000) pt127.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-4365474457/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-2115868323/5000000000) := sin_encl2 _ (459/128) (iadd (-4365474457/10000000000) (-2115868323/5000000000) (imul_py (-2149332197/5000000000) (-4298546709/10000000000) pt127.2 hd22.1 (by norm_num)) (imul_nx (-66810063/10000000000) (66810063/10000000000) pt127.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-368134839/2000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-361152439/2000000000) := imul_px (-368134839/2000000000) (-361152439/2000000000) hp22 hc22 (by norm_num)
  have hi22 : (-886839519/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-212338027/2500000000) := imul_px (-886839519/10000000000) (-212338027/2500000000) hp22 hs22 (by norm_num)
  have hS22 : (-503039809/200000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-12208747077/5000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (29254594051/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (30028066979/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3290481/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (832759/4194304) := rpow_mid 23 (by norm_num) rp64 rp65 h1 h2
  have hx23 : (951665/262144) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (955535/262144) := imul_nn (951665/262144) (955535/262144) hT hL23 (by norm_num)
  have hd23 := dtrig _ (3725/1024) (1935/262144) (by norm_num) hx23
  have hc23 : (-4414789773/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-8759068411/10000000000) := cos_encl2 _ (3725/1024) (isub (-4414789773/5000000000) (-8759068411/10000000000) (imul_py (-2198610943/2500000000) (-1758840837/2000000000) pt128.1 hd23.1 (by norm_num)) (imul_nx (-17567887/5000000000) (17567887/5000000000) pt128.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-482493233/1000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-2347485673/5000000000) := sin_encl2 _ (3725/1024) (iadd (-482493233/1000000000) (-2347485673/5000000000) (imul_py (-4760016677/10000000000) (-4759886999/10000000000) pt128.2 hd23.1 (by norm_num)) (imul_nx (-64915653/10000000000) (64915653/10000000000) pt128.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-219133849/1250000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-1717898141/10000000000) := imul_px (-219133849/1250000000) (-1717898141/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-957967239/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-92081511/1000000000) := imul_px (-957967239/10000000000) (-92081511/1000000000) hp23 hs23 (by norm_num)
  have hS23 : (-13452530621/5000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-5227078459/2000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (7074156703/2500000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (29107251869/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (804631/4194304) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (3258733/16777216) := rpow_mid 24 (by norm_num) rp67 rp68 h1 h2
  have hx24 : (120571/32768) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (121061/32768) := imul_nn (120571/32768) (121061/32768) hT hL24 (by norm_num)
  have hd24 := dtrig _ (7551/2048) (245/32768) (by norm_num) hx24
  have hc24 : (-8587887557/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (-8510072779/10000000000) := cos_encl2 _ (7551/2048) (isub (-8587887557/10000000000) (-8510072779/10000000000) (imul_py (-66789841/78125000) (-534303793/625000000) pt129.1 hd24.1 (by norm_num)) (imul_nx (-38787909/10000000000) (38787909/10000000000) pt129.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24 : (-5251683957/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (-5123699019/10000000000) := sin_encl2 _ (7551/2048) (iadd (-5251683957/10000000000) (-5123699019/10000000000) (imul_py (-5187763991/10000000000) (-1037523797/2000000000) pt129.2 hd24.1 (by norm_num)) (imul_nx (-31959983/5000000000) (31959983/5000000000) pt129.1 hd24.2 (by norm_num)) (by norm_num))
  have hr24 : (-1668073689/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (-1632563679/10000000000) := imul_px (-1668073689/10000000000) (-1632563679/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (-204012821/2000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (-122865649/1250000000) := imul_px (-204012821/2000000000) (-122865649/1250000000) hp24 hs24 (by norm_num)
  have hS24 : (-28573134931/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (-13883977987/5000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (27276562707/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (28124326677/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (3150983/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (1595429/8388608) := rpow_mid 25 (by norm_num) rp131 rp132 h1 h2
  have hx25 : (15265/4096) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (15327/4096) := imul_nn (15265/4096) (15327/4096) hT hL25 (by norm_num)
  have hd25 := dtrig _ (239/64) (31/4096) (by norm_num) hx25
  have hc25 : (-4168088487/5000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (-8251375001/10000000000) := cos_encl2 _ (239/64) (isub (-4168088487/5000000000) (-8251375001/10000000000) (imul_py (-8293894757/10000000000) (-4146828609/5000000000) pt130.1 hd25.1 (by norm_num)) (imul_nx (-42282217/10000000000) (42282217/10000000000) pt130.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25 : (-564947949/1000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (-5523777131/10000000000) := sin_encl2 _ (239/64) (iadd (-564947949/1000000000) (-5523777131/10000000000) (imul_py (-5586708313/10000000000) (-1396637077/2500000000) pt130.2 hd25.1 (by norm_num)) (imul_nx (-62771177/10000000000) (62771177/10000000000) pt130.1 hd25.2 (by norm_num)) (by norm_num))
  have hr25 : (-792728573/5000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (-96857333/625000000) := imul_px (-792728573/5000000000) (-96857333/625000000) hp25 hc25 (by norm_num)
  have hi25 : (-214894853/2000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (-518719191/5000000000) := imul_px (-214894853/2000000000) (-518719191/5000000000) hp25 hs25 (by norm_num)
  have hS25 : (-30158592077/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (-14658836651/5000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (13101044221/5000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (5417377659/2000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (3087427/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (48859/262144) := rpow_mid 26 (by norm_num) rp134 rp135 h1 h2
  have hx26 : (3955263/1048576) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (3971521/1048576) := imul_nn (3955263/1048576) (3971521/1048576) hT hL26 (by norm_num)
  have hd26 := dtrig _ (7741/2048) (8129/1048576) (by norm_num) hx26
  have hc26 : (-1009740423/1250000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-7985312787/10000000000) := cos_encl2 _ (7741/2048) (isub (-1009740423/1250000000) (-7985312787/10000000000) (imul_py (-8031738763/10000000000) (-125492147/156250000) pt133.1 hd26.1 (by norm_num)) (imul_nx (-46184621/10000000000) (46184621/10000000000) pt133.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26 : (-376232013/625000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (-5895002383/10000000000) := sin_encl2 _ (7741/2048) (iadd (-376232013/625000000) (-5895002383/10000000000) (imul_py (-5957446807/10000000000) (-744658473/1250000000) pt133.2 hd26.1 (by norm_num)) (imul_nx (-62265401/10000000000) (62265401/10000000000) pt133.1 hd26.2 (by norm_num)) (by norm_num))
  have hr26 : (-1505581889/10000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-734748551/5000000000) := imul_px (-1505581889/10000000000) (-734748551/5000000000) hp26 hc26 (by norm_num)
  have hi26 : (-1121967769/10000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (-135603469/1250000000) := imul_px (-1121967769/10000000000) (-135603469/1250000000) hp26 hs26 (by norm_num)
  have hS26 : (-15832086983/5000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (-7696792601/2500000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (25080120673/10000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (26002060543/10000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have e1 := imul_nx (23112927/15625000) (3067466853/2000000000) hM hS26 (by norm_num)
  have e2 := imul_nn (907439913/312500000) (15113697691/5000000000) hT hI26 (by norm_num)
  have e3 := icmul (-19572564557/5000000000) (-9551731163/2500000000) (((26:ℕ)):ℝ) (by positivity) hr26 (by norm_num)
  have hPR : (2342610691/5000000000) ≤ PRe 26 σ t ∧ PRe 26 σ t ≤ (1471560999/2000000000) := iadd (2342610691/5000000000) (1471560999/2000000000) (iadd (1369698453/312500000) (45564729647/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-9202400559/2500000000) (-35645770733/10000000000) hT hS26 (by norm_num)
  have f2 := imul_py (-3148687019/2500000000) (-12050214229/10000000000) hM hI26 (by norm_num)
  have f3 := icmul (-14585580997/5000000000) (-1762845097/625000000) (((26:ℕ)):ℝ) (by positivity) hi26 (by norm_num)
  have hPI : (689226709/2000000000) ≤ PIm 26 σ t ∧ PIm 26 σ t ≤ (6120139337/10000000000) := isub (689226709/2000000000) (6120139337/10000000000) (isub (-24759388007/10000000000) (-23051022657/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (2342610691/5000000000)^2 ≤ PRe 26 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (689226709/2000000000)^2 ≤ PIm 26 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 26 σ t (33/64) (133/256) (93/80) (48859/262144) (2342610691/5000000000) (689226709/2000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp26.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx3 (σ t : ℝ) (h1 : (133/256) ≤ σ) (h2 : σ ≤ (67/128)) (h3 : (741/640) ≤ t) (h4 : t ≤ (93/80)) : ZC σ t := by
  refine ⟨21, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (741/640) ≤ t ∧ t ≤ (93/80) := ⟨h3, h4⟩
  have hM : (-123/256) ≤ σ - 1 ∧ σ - 1 ≤ (-61/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5851881/8388608) := rpow_mid 2 (by norm_num) rp69 rp70 h1 h2
  have hx2 : (420759/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (422505/524288) := imul_nn (420759/524288) (422505/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1647/2048) (873/524288) (by norm_num) hx2
  have hc2 : (692487937/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (347443791/500000000) := cos_encl2 _ (1647/2048) (isub (692487937/1000000000) (347443791/500000000) (imul_nn (3468436393/5000000000) (1734220601/2500000000) pt107.1 hd2.1 (by norm_num)) (imul_px (-1499177/1250000000) (1499177/1250000000) pt107.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3595596559/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (288572181/400000000) := sin_encl2 _ (1647/2048) (iadd (3595596559/5000000000) (288572181/400000000) (imul_nn (1800685957/2500000000) (1440550763/2000000000) pt107.2 hd2.1 (by norm_num)) (imul_px (-1155071/1000000000) (1155071/1000000000) pt107.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4817721883/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4847525881/10000000000) := imul_nn (4817721883/10000000000) (4847525881/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (5002999561/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (629086071/1250000000) := imul_nn (5002999561/10000000000) (629086071/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (14817721883/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14847525881/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (5002999561/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (629086071/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (18517/32768) := rpow_mid 3 (by norm_num) rp71 rp72 h1 h2
  have hx3 : (1333465/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1339175/1048576) := imul_nn (1333465/1048576) (1339175/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1305/1024) (2855/1048576) (by norm_num) hx3
  have hc3 : (2894570157/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (736665381/2500000000) := cos_encl2 _ (1305/1024) (isub (2894570157/10000000000) (736665381/2500000000) (imul_nn (2920610427/10000000000) (1460310627/5000000000) pt108.1 hd3.1 (by norm_num)) (imul_px (-2604027/1000000000) (2604027/1000000000) pt108.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4778002973/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (598246599/625000000) := sin_encl2 _ (1305/1024) (iadd (4778002973/5000000000) (598246599/625000000) (imul_nn (9563958039/10000000000) (9563993491/10000000000) pt108.2 hd3.1 (by norm_num)) (imul_px (-7952093/10000000000) (7952093/10000000000) pt108.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (814349491/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (166514073/1000000000) := imul_nn (814349491/5000000000) (166514073/1000000000) hp3 hc3 (by norm_num)
  have hi3 : (42007147/78125000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2704524481/5000000000) := imul_nn (42007147/78125000) (2704524481/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (3289284173/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16512666611/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (10379914377/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1044173753/1000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8164527/16777216) := rpow_mid 4 (by norm_num) rp73 rp74 h1 h2
  have hx4 : (420759/262144) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (422505/262144) := imul_nn (420759/262144) (422505/262144) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1647/1024) (873/262144) (by norm_num) hx4
  have hc4 : (-40921127/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-6853033/200000000) := cos_encl2 _ (1647/1024) (isub (-40921127/1000000000) (-6853033/200000000) (imul_py (-375932503/10000000000) (-375930417/10000000000) pt109.1 hd4.1 (by norm_num)) (imul_px (-33278767/10000000000) (33278767/10000000000) pt109.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (2497905971/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4997091591/5000000000) := sin_encl2 _ (1647/1024) (iadd (2497905971/2500000000) (4997091591/5000000000) (imul_nn (4996437913/5000000000) (249823281/250000000) pt109.2 hd4.1 (by norm_num)) (imul_nx (-625971/5000000000) (625971/5000000000) pt109.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-1991401/100000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-41462159/2500000000) := imul_px (-1991401/100000000) (-41462159/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (4836098691/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2431803299/5000000000) := imul_nn (4836098691/10000000000) (2431803299/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (3249456153/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (653872719/400000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3804003267/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (119573001/78125000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3635409/8388608) := rpow_mid 5 (by norm_num) rp75 rp76 h1 h2
  have hx5 : (15265/8192) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (15327/8192) := imul_nn (15265/8192) (15327/8192) hT hL5 (by norm_num)
  have hd5 := dtrig _ (239/128) (31/8192) (by norm_num) hx5
  have hc5 : (-2956898231/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2884493773/10000000000) := cos_encl2 _ (239/128) (isub (-2956898231/10000000000) (-2884493773/10000000000) (imul_py (-2920706459/10000000000) (-584137109/2000000000) pt110.1 hd5.1 (by norm_num)) (imul_px (-9047943/2500000000) (9047943/2500000000) pt110.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (597052907/625000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (191500399/200000000) := sin_encl2 _ (239/128) (iadd (597052907/625000000) (191500399/200000000) (imul_nn (9563898991/10000000000) (9563967471/10000000000) pt110.2 hd5.1 (by norm_num)) (imul_nx (-11052479/10000000000) (11052479/10000000000) pt110.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-320361091/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1242230957/10000000000) := imul_px (-320361091/2500000000) (-1242230957/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (2057005943/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (829913943/2000000000) := imul_nn (2057005943/5000000000) (829913943/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (14965836401/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (7552293509/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (9665012477/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19454913843/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3306863/8388608) := rpow_mid 6 (by norm_num) rp77 rp78 h1 h2
  have hx6 : (2175067/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2184101/1048576) := imul_nn (2175067/1048576) (2184101/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4257/2048) (4517/1048576) (by norm_num) hx6
  have hc6 : (-980069977/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-120625547/250000000) := cos_encl2 _ (4257/2048) (isub (-980069977/2000000000) (-120625547/250000000) (imul_py (-2431354221/5000000000) (-4862663323/10000000000) pt111.1 hd6.1 (by norm_num)) (imul_px (-37641443/10000000000) (37641443/10000000000) pt111.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (871705301/1000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4379514361/5000000000) := sin_encl2 _ (4257/2048) (iadd (871705301/1000000000) (4379514361/5000000000) (imul_nn (1092250041/1250000000) (2184520351/2500000000) pt111.2 hd6.1 (by norm_num)) (imul_nx (-10473659/5000000000) (10473659/5000000000) pt111.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-965880497/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1888798183/10000000000) := imul_px (-965880497/5000000000) (-1888798183/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (3412368751/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (690577221/2000000000) := imul_nn (3412368751/10000000000) (690577221/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (13034075407/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2643157767/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (4548478741/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (5726949987/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6104713/16777216) := rpow_mid 7 (by norm_num) rp79 rp80 h1 h2
  have hx7 : (1180973/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1186003/524288) := imul_nn (1180973/524288) (1186003/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4623/2048) (2515/524288) (by norm_num) hx7
  have hc7 : (-6375657341/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1260275951/2000000000) := cos_encl2 _ (4623/2048) (isub (-6375657341/10000000000) (-1260275951/2000000000) (imul_py (-6338555013/10000000000) (-6338482083/10000000000) pt112.1 hd7.1 (by norm_num)) (imul_px (-4637791/1250000000) (4637791/1250000000) pt112.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (7704019951/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (776492081/1000000000) := sin_encl2 _ (4623/2048) (iadd (7704019951/10000000000) (776492081/1000000000) (imul_nn (1546885177/2000000000) (1933628719/2500000000) pt112.2 hd7.1 (by norm_num)) (imul_nx (-15202967/5000000000) (15202967/5000000000) pt112.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1159952827/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1137756801/5000000000) := imul_px (-1159952827/5000000000) (-1137756801/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (139101299/500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2825415911/10000000000) := imul_nn (139101299/500000000) (2825415911/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (10714169753/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (10940275233/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (5104883937/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (25733215859/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2847781/8388608) := rpow_mid 8 (by norm_num) rp81 rp82 h1 h2
  have hx8 : (2524555/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2535029/1048576) := imul_nn (2524555/1048576) (2535029/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4941/2048) (5237/1048576) (by norm_num) hx8
  have hc8 : (-936463873/1250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7425080627/10000000000) := cos_encl2 _ (4941/2048) (isub (-936463873/1250000000) (-7425080627/10000000000) (imul_py (-7458442317/10000000000) (-3729174647/5000000000) pt113.1 hd8.1 (by norm_num)) (imul_px (-33268667/10000000000) (33268667/10000000000) pt113.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (6623870493/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (6698454349/10000000000) := sin_encl2 _ (4941/2048) (iadd (6623870493/10000000000) (6698454349/10000000000) (imul_nn (6661120881/10000000000) (6661203961/10000000000) pt113.2 hd8.1 (by norm_num)) (imul_nx (-9312597/2500000000) (9312597/2500000000) pt113.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2543300653/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2500286813/10000000000) := imul_px (-2543300653/10000000000) (-2500286813/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (2230491071/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (284250543/1250000000) := imul_nn (2230491071/10000000000) (284250543/1250000000) hp8 hs8 (by norm_num)
  have hS8 : (81708691/100000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (421999421/500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (6938727689/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (28007220203/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5357489/16777216) := rpow_mid 9 (by norm_num) rp83 rp84 h1 h2
  have hx9 : (1333775/524288) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1339377/524288) := imul_nn (1333775/524288) (1339377/524288) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5221/2048) (2801/524288) (by norm_num) hx9
  have hc9 : (-1040818199/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8266778249/10000000000) := cos_encl2 _ (5221/2048) (isub (-1040818199/1250000000) (-8266778249/10000000000) (imul_py (-8296721123/10000000000) (-4148301359/5000000000) pt114.1 hd9.1 (by norm_num)) (imul_px (-29824469/10000000000) (29824469/10000000000) pt114.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (5538105299/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (5626835161/10000000000) := sin_encl2 _ (5221/2048) (iadd (5538105299/10000000000) (5626835161/10000000000) (imul_nn (1116486079/2000000000) (1116502013/2000000000) pt114.2 hd9.1 (by norm_num)) (imul_nx (-5540637/1250000000) (5540637/1250000000) pt114.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-531785207/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-81789921/312500000) := imul_px (-531785207/2000000000) (-81789921/312500000) hp9 hc9 (by norm_num)
  have hi9 : (1753374507/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (898412093/5000000000) := imul_nn (1753374507/10000000000) (898412093/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (1102388613/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1455677737/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (29508285263/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (29804044389/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5026691/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (317007/1048576) := rpow_mid 10 (by norm_num) rp85 rp86 h1 h2
  have hx10 : (2795463/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2806841/1048576) := imul_nn (2795463/1048576) (2806841/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5471/2048) (5689/1048576) (by norm_num) hx10
  have hc10 : (-4469665569/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8890037741/10000000000) := cos_encl2 _ (5471/2048) (isub (-4469665569/5000000000) (-8890037741/10000000000) (imul_py (-8914750043/10000000000) (-2228654709/2500000000) pt115.1 hd10.1 (by norm_num)) (imul_px (-4916219/2000000000) (4916219/2000000000) pt115.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (896453113/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (572383171/1250000000) := sin_encl2 _ (5471/2048) (iadd (896453113/2000000000) (572383171/1250000000) (imul_nn (36245057/80000000) (566337351/1250000000) pt115.2 hd10.1 (by norm_num)) (imul_nx (-302291/62500000) (302291/62500000) pt115.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2702551409/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-332947617/1250000000) := imul_px (-2702551409/10000000000) (-332947617/1250000000) hp10 hc10 (by norm_num)
  have hi10 : (167868763/1250000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1384349609/10000000000) := imul_nn (167868763/1250000000) (1384349609/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (351173957/1250000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (789782503/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (30851235367/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (15594196999/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4782067/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4827075/16777216) := rpow_mid 11 (by norm_num) rp87 rp88 h1 h2
  have hx11 : (1455383/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1461481/524288) := imul_nn (1455383/524288) (1461481/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5697/2048) (3049/524288) (by norm_num) hx11
  have hc11 : (-37519839/40000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-9338844273/10000000000) := cos_encl2 _ (5697/2048) (isub (-37519839/40000000) (-9338844273/10000000000) (imul_py (-9359481147/10000000000) (-2339830719/2500000000) pt116.1 hd11.1 (by norm_num)) (imul_px (-20478603/10000000000) (20478603/10000000000) pt116.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (433361213/1250000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (357580949/1000000000) := sin_encl2 _ (5697/2048) (iadd (433361213/1250000000) (357580949/1000000000) (imul_nn (3521319823/10000000000) (3521379371/10000000000) pt116.2 hd11.1 (by norm_num)) (imul_nx (-54430119/10000000000) (54430119/10000000000) pt116.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-53975307/200000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-133094129/500000000) := imul_px (-53975307/200000000) (-133094129/500000000) hp11 hc11 (by norm_num)
  have hi11 : (61761211/625000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (128602241/1250000000) := imul_nn (61761211/625000000) (128602241/1250000000) hp11 hs11 (by norm_num)
  have hS11 : (55313153/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (62155929/1250000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (31839414743/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (16108605963/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4569153/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4613725/16777216) := rpow_mid 12 (by norm_num) rp89 rp90 h1 h2
  have hx12 : (1508335/524288) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1514513/524288) := imul_nn (1508335/524288) (1514513/524288) hT hL12 (by norm_num)
  have hd12 := dtrig _ (369/128) (3089/524288) (by norm_num) hx12
  have hc12 : (-1936421157/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-301618237/312500000) := cos_encl2 _ (369/128) (isub (-1936421157/2000000000) (-301618237/312500000) (imul_py (-9667028579/10000000000) (-966686079/1000000000) pt117.1 hd12.1 (by norm_num)) (imul_px (-7538603/5000000000) (7538603/5000000000) pt117.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (62550363/250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (523194267/2000000000) := sin_encl2 _ (369/128) (iadd (62550363/250000000) (523194267/2000000000) (imul_nn (2558970719/10000000000) (79969223/312500000) pt117.2 hd12.1 (by norm_num)) (imul_nx (-56956199/10000000000) (56956199/10000000000) pt117.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2662573667/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2628593201/10000000000) := imul_px (-2662573667/10000000000) (-2628593201/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (681405493/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (179847663/2500000000) := imul_nn (681405493/10000000000) (179847663/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (-2551947361/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-2131345769/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (8130205059/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (16468301289/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4381673/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (553225/2097152) := rpow_mid 13 (by norm_num) rp91 rp92 h1 h2
  have hx13 : (778415/262144) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (781649/262144) := imul_nn (778415/262144) (781649/262144) hT hL13 (by norm_num)
  have hd13 := dtrig _ (3047/1024) (1617/262144) (by norm_num) hx13
  have hc13 : (-1974543587/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9852144437/10000000000) := cos_encl2 _ (3047/1024) (isub (-1974543587/2000000000) (-9852144437/10000000000) (imul_py (-9862525001/10000000000) (-9862337371/10000000000) pt118.1 hd13.1 (by norm_num)) (imul_px (-5096467/5000000000) (5096467/5000000000) pt118.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (397896453/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (214161071/1250000000) := sin_encl2 _ (3047/1024) (iadd (397896453/2500000000) (214161071/1250000000) (imul_nn (1652421471/10000000000) (1652452909/10000000000) pt118.2 hd13.1 (by norm_num)) (imul_nx (-60835659/10000000000) (60835659/10000000000) pt118.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-520881117/2000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-102922619/400000000) := imul_px (-520881117/2000000000) (-102922619/400000000) hp13 hc13 (by norm_num)
  have hi13 : (415671383/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (56495313/1250000000) := imul_nn (415671383/10000000000) (56495313/1250000000) hp13 hs13 (by norm_num)
  have hS13 : (-2578176473/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1176102811/2500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (32936491619/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (16694282541/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2107479/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4258639/16777216) := rpow_mid 14 (by norm_num) rp93 rp94 h1 h2
  have hx14 : (3203549/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3216931/1048576) := imul_nn (3203549/1048576) (3216931/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (3135/1024) (6691/1048576) (by norm_num) hx14
  have hc14 : (-4986532757/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9962655001/10000000000) := cos_encl2 _ (3135/1024) (isub (-4986532757/5000000000) (-9962655001/10000000000) (imul_py (-4983980863/5000000000) (-9967758789/10000000000) pt119.1 hd14.1 (by norm_num)) (imul_px (-1275947/2500000000) (1275947/2500000000) pt119.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (23006709/312500000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (863442797/10000000000) := sin_encl2 _ (3135/1024) (iadd (23006709/312500000) (863442797/10000000000) (imul_nn (3999103/50000000) (159967377/2000000000) pt119.2 hd14.1 (by norm_num)) (imul_nx (-7950739/1250000000) (7950739/1250000000) pt119.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-1265754871/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-2502928519/10000000000) := imul_px (-1265754871/5000000000) (-2502928519/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (184960007/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (219171713/10000000000) := imul_nn (184960007/10000000000) (219171713/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-240245709/312500000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-7207339763/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (16560725813/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (6721547359/2000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4065457/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (513587/2097152) := rpow_mid 15 (by norm_num) rp95 rp96 h1 h2
  have hx15 : (3287385/1048576) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (3301031/1048576) := imul_nn (3287385/1048576) (3301031/1048576) hT hL15 (by norm_num)
  have hd15 := dtrig _ (3217/1024) (6823/1048576) (by norm_num) hx15
  have hc15 : (-500000029/500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-4999893859/5000000000) := cos_encl2 _ (3217/1024) (isub (-500000029/500000000) (-4999893859/5000000000) (imul_py (-1) (-4999894149/5000000000) pt120.1 hd15.1 (by norm_num)) (imul_nx (-29/500000000) (29/500000000) pt120.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (-65158289/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (4061257/625000000) := sin_encl2 _ (3217/1024) (iadd (-65158289/10000000000) (4061257/625000000) (imul_py (-8909/1000000000) (-89087/10000000000) pt120.2 hd15.1 (by norm_num)) (imul_nx (-65069199/10000000000) (65069199/10000000000) pt120.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-1224486899/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-2423149763/10000000000) := imul_px (-1224486899/5000000000) (-2423149763/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-7978547/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (15913459/10000000000) := imul_px (-7978547/5000000000) (15913459/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (-5068418243/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-4815244763/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (8276373633/2500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (16811825127/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (982603/4194304) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (124163/524288) := rpow_mid 16 (by norm_num) rp97 rp98 h1 h2
  have hx16 : (3366073/1048576) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3380039/1048576) := imul_nn (3366073/1048576) (3380039/1048576) hT hL16 (by norm_num)
  have hd16 := dtrig _ (1647/512) (6983/1048576) (by norm_num) hx16
  have hc16 : (-9976738463/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-9966510319/10000000000) := cos_encl2 _ (1647/512) (isub (-9976738463/10000000000) (-9966510319/10000000000) (imul_py (-9971734951/10000000000) (-9971513831/10000000000) pt121.1 hd16.1 (by norm_num)) (imul_nx (-625439/1250000000) (625439/1250000000) pt121.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-408870189/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-342455011/5000000000) := sin_encl2 _ (1647/512) (iadd (-408870189/5000000000) (-342455011/5000000000) (imul_py (-751333531/10000000000) (-751316869/10000000000) pt121.2 hd16.1 (by norm_num)) (imul_nx (-66406847/10000000000) (66406847/10000000000) pt121.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-2362712437/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-291857807/1250000000) := imul_px (-2362712437/10000000000) (-291857807/1250000000) hp16 hc16 (by norm_num)
  have hi16 : (-193659017/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-80227213/5000000000) := imul_px (-193659017/10000000000) (-80227213/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (-12499548923/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-5982675991/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (6582367103/2000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (8365798957/2500000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3807645/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3850025/16777216) := rpow_mid 17 (by norm_num) rp99 rp100 h1 h2
  have hx17 : (3439675/1048576) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (3453893/1048576) := imul_nn (3439675/1048576) (3453893/1048576) hT hL17 (by norm_num)
  have hd17 := dtrig _ (1683/512) (7109/1048576) (by norm_num) hx17
  have hc17 : (-990414189/1000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-2471063237/2500000000) := cos_encl2 _ (1683/512) (isub (-990414189/1000000000) (-2471063237/2500000000) (imul_py (-1978862223/2000000000) (-9894083723/10000000000) pt122.1 hd17.1 (by norm_num)) (imul_nx (-393231/400000000) (393231/400000000) pt122.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-303423453/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-276584719/2000000000) := sin_encl2 _ (1683/512) (iadd (-303423453/2000000000) (-276584719/2000000000) (imul_py (-1450037093/10000000000) (-1450003767/10000000000) pt122.2 hd17.1 (by norm_num)) (imul_nx (-16770043/2500000000) (16770043/2500000000) pt122.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-2272796267/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-2243264097/10000000000) := imul_px (-2272796267/10000000000) (-2243264097/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (-174073559/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-313859111/10000000000) := imul_px (-174073559/5000000000) (-313859111/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (-1477234519/1000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-14208616079/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (32563688397/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (33149336717/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (923853/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3737377/16777216) := rpow_mid 18 (by norm_num) rp101 rp102 h1 h2
  have hx18 : (877267/262144) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (880941/262144) := imul_nn (877267/262144) (880941/262144) hT hL18 (by norm_num)
  have hd18 := dtrig _ (1717/512) (1837/262144) (by norm_num) hx18
  have hc18 : (-2447755561/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9761302601/10000000000) := cos_encl2 _ (1717/512) (isub (-2447755561/2500000000) (-9761302601/10000000000) (imul_py (-9776282443/10000000000) (-4888021201/5000000000) pt123.1 hd18.1 (by norm_num)) (imul_nx (-14739801/10000000000) (14739801/10000000000) pt123.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-1085955327/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-81393699/400000000) := sin_encl2 _ (1717/512) (iadd (-1085955327/5000000000) (-81393699/400000000) (imul_py (-525850597/2500000000) (-2103350741/10000000000) pt123.2 hd18.1 (by norm_num)) (imul_nx (-34254133/5000000000) (34254133/5000000000) pt123.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-43621947/200000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1075030409/5000000000) := imul_px (-43621947/200000000) (-1075030409/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (-483825739/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-112050493/2500000000) := imul_px (-483825739/10000000000) (-112050493/2500000000) hp18 hs18 (by norm_num)
  have hS18 : (-847672127/500000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-16358676897/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (16039931329/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (6540226949/2000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3592295/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (56779/262144) := rpow_mid 19 (by norm_num) rp103 rp104 h1 h2
  have hx19 : (3574709/1048576) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (3589195/1048576) := imul_nn (3574709/1048576) (3589195/1048576) hT hL19 (by norm_num)
  have hd19 := dtrig _ (1749/512) (7243/1048576) (by norm_num) hx19
  have hc19 : (-9644535919/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9606868997/10000000000) := cos_encl2 _ (1749/512) (isub (-9644535919/10000000000) (-9606868997/10000000000) (imul_py (-4812908639/5000000000) (-4812793819/5000000000) pt124.1 hd19.1 (by norm_num)) (imul_nx (-18718641/10000000000) (18718641/10000000000) pt124.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-694101357/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2643360821/10000000000) := sin_encl2 _ (1749/512) (iadd (-694101357/2500000000) (-2643360821/10000000000) (imul_py (-54198309/200000000) (-2709850799/10000000000) pt124.2 hd19.1 (by norm_num)) (imul_nx (-33244989/5000000000) (33244989/5000000000) pt124.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-1044477663/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-2056998459/10000000000) := imul_px (-1044477663/5000000000) (-2056998459/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-60135469/1000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-141497431/2500000000) := imul_px (-60135469/1000000000) (-141497431/2500000000) hp19 hs19 (by norm_num)
  have hS19 : (-9521198933/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-4603918839/2500000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (491851687/156250000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (32135145021/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3497129/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1769149/8388608) := rpow_mid 20 (by norm_num) rp105 rp106 h1 h2
  have hx20 : (3636981/1048576) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (3651851/1048576) := imul_nn (3636981/1048576) (3651851/1048576) hT hL20 (by norm_num)
  have hd20 := dtrig _ (3559/1024) (7435/1048576) (by norm_num) hx20
  have hc20 : (-9470652261/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-4711963207/5000000000) := cos_encl2 _ (3559/1024) (isub (-9470652261/10000000000) (-4711963207/5000000000) (imul_py (-9447408083/10000000000) (-295224081/312500000) pt125.1 hd20.1 (by norm_num)) (imul_nx (-11622089/5000000000) (11622089/5000000000) pt125.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-3345169999/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-16055563/50000000) := sin_encl2 _ (3559/1024) (iadd (-3345169999/10000000000) (-16055563/50000000) (imul_py (-409772813/1250000000) (-655620019/2000000000) pt125.2 hd20.1 (by norm_num)) (imul_nx (-13397499/2000000000) (13397499/2000000000) pt125.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-249668881/1250000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1964371583/10000000000) := imul_px (-249668881/1250000000) (-1964371583/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-705492993/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-669340789/10000000000) := imul_px (-705492993/10000000000) (-669340789/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-10519874457/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-20380046939/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (1230920599/400000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (3933225529/1250000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (852237/4194304) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3449737/16777216) := rpow_mid 21 (by norm_num) rp136 rp137 h1 h2
  have hx21 : (3696215/1048576) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (3711401/1048576) := imul_nn (3696215/1048576) (3711401/1048576) hT hL21 (by norm_num)
  have hd21 := dtrig _ (3617/1024) (7593/1048576) (by norm_num) hx21
  have hc21 : (-4637125767/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9218863423/10000000000) := cos_encl2 _ (3617/1024) (isub (-4637125767/5000000000) (-9218863423/10000000000) (imul_py (-9246678693/10000000000) (-1155804533/1250000000) pt126.1 hd21.1 (by norm_num)) (imul_nx (-27572841/10000000000) (27572841/10000000000) pt126.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-968675993/2500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-935172283/2500000000) := sin_encl2 _ (3617/1024) (iadd (-968675993/2500000000) (-935172283/2500000000) (imul_py (-951936617/2500000000) (-951911659/2500000000) pt126.2 hd21.1 (by norm_num)) (imul_nx (-1046211/156250000) (1046211/156250000) pt126.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-1906974833/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-23414661/125000000) := imul_px (-1906974833/10000000000) (-23414661/125000000) hp21 hc21 (by norm_num)
  have hi21 : (-796717981/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-760067387/10000000000) := imul_px (-796717981/10000000000) (-760067387/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-22946723747/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-22253219819/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (14988148497/5000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (6141147369/2000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have e1 := imul_nx (10605050069/10000000000) (2756295919/2500000000) hM hS21 (by norm_num)
  have e2 := imul_nn (34706931363/10000000000) (35695419083/10000000000) hT hI21 (by norm_num)
  have e3 := icmul (-40046471493/10000000000) (-491707881/125000000) (((21:ℕ)):ℝ) (by positivity) hr21 (by norm_num)
  have hPR : (5265509939/10000000000) ≤ PRe 21 σ t ∧ PRe 21 σ t ≤ (7383972279/10000000000) := iadd (5265509939/10000000000) (7383972279/10000000000) (iadd (5663997679/1250000000) (46720602759/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-6668891589/2500000000) (-25765056071/10000000000) hT hS21 (by norm_num)
  have f2 := imul_py (-14753147/10000000) (-3571394759/2500000000) hM hI21 (by norm_num)
  have f3 := icmul (-16731077601/10000000000) (-15961415127/10000000000) (((21:ℕ)):ℝ) (by positivity) hi21 (by norm_num)
  have hPI : (3571427807/10000000000) ≤ PIm 21 σ t ∧ PIm 21 σ t ≤ (571916853/1000000000) := isub (3571427807/10000000000) (571916853/1000000000) (isub (-309749683/250000000) (-11011909071/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (5265509939/10000000000)^2 ≤ PRe 21 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3571427807/10000000000)^2 ≤ PIm 21 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 21 σ t (133/256) (67/128) (93/80) (3449737/16777216) (5265509939/10000000000) (3571427807/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp21.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx4 (σ t : ℝ) (h1 : (67/128) ≤ σ) (h2 : σ ≤ (135/256)) (h3 : (369/320) ≤ t) (h4 : t ≤ (741/640)) : ZC σ t := by
  refine ⟨17, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (369/320) ≤ t ∧ t ≤ (741/640) := ⟨h3, h4⟩
  have hM : (-61/128) ≤ σ - 1 ∧ σ - 1 ≤ (-121/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5820275/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2918029/4194304) := rpow_mid 2 (by norm_num) rp138 rp139 h1 h2
  have hx2 : (837841/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (841519/1048576) := imul_nn (837841/1048576) (841519/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (205/256) (1839/1048576) (by norm_num) hx2
  have hc2 : (1737214833/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (871756401/1250000000) := cos_encl2 _ (205/256) (isub (1737214833/2500000000) (871756401/1250000000) (imul_nn (1740362479/2500000000) (435091289/625000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-1573823/1250000000) (1573823/1250000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (179169541/250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (17978027/25000000) := sin_encl2 _ (205/256) (iadd (179169541/250000000) (17978027/25000000) (imul_nn (7178990699/10000000000) (7179001741/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-12209059/10000000000) (12209059/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4821332961/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2425966701/5000000000) := imul_nn (4821332961/10000000000) (2425966701/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (248626709/500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (5003014007/10000000000) := imul_nn (248626709/500000000) (5003014007/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (14821332961/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7425966701/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (248626709/500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (5003014007/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (2349919/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4720053/8388608) := rpow_mid 3 (by norm_num) rp140 rp141 h1 h2
  have hx3 : (1328375/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1334025/1048576) := imul_nn (1328375/1048576) (1334025/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (325/256) (2825/1048576) (by norm_num) hx3
  have hc3 : (588309351/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2993013353/10000000000) := cos_encl2 _ (325/256) (isub (588309351/2000000000) (2993013353/10000000000) (imul_nn (2967274669/10000000000) (2967285439/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-12863957/5000000000) (12863957/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9541589779/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (597350809/625000000) := sin_encl2 _ (325/256) (iadd (9541589779/10000000000) (597350809/625000000) (imul_nn (298424501/312500000) (9549618691/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-7994253/10000000000) (7994253/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1648043777/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1684091289/10000000000) := imul_nn (1648043777/10000000000) (1684091289/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1069162517/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5377821881/10000000000) := imul_nn (1069162517/2000000000) (5377821881/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (8234688369/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16536024691/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2063669353/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (648802243/625000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (4038287/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4060217/8388608) := rpow_mid 4 (by norm_num) rp142 rp143 h1 h2
  have hx4 : (838111/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (841761/524288) := imul_nn (838111/524288) (841761/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3281/2048) (1825/524288) (by norm_num) hx4
  have hc4 : (-21705361/625000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-55539931/2000000000) := cos_encl2 _ (3281/2048) (isub (-21705361/625000000) (-55539931/2000000000) (imul_py (-312493663/10000000000) (-39061471/1250000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-34792113/10000000000) (34792113/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4996983937/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2499050989/2500000000) := sin_encl2 _ (3281/2048) (iadd (4996983937/5000000000) (2499050989/2500000000) (imul_nn (9995055637/10000000000) (9995116193/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_nx (-1087763/10000000000) (1087763/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-10505733/625000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-133684981/10000000000) := imul_px (-10505733/625000000) (-133684981/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4811109369/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (151197453/312500000) := imul_nn (4811109369/10000000000) (151197453/312500000) hp4 hs4 (by norm_num)
  have hS4 : (1630128501/1000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1640233971/1000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (7564728067/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (951197149/625000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1794991/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7225251/16777216) := rpow_mid 5 (by norm_num) rp144 rp145 h1 h2
  have hx5 : (973017/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (977191/524288) := imul_nn (973017/524288) (977191/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3809/2048) (2087/524288) (by norm_num) hx5
  have hc5 : (-2888734967/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2812402759/10000000000) := cos_encl2 _ (3809/2048) (isub (-2888734967/10000000000) (-2812402759/10000000000) (imul_py (-712645039/2500000000) (-285055757/1000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-38154811/10000000000) (38154811/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9573679583/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9596449773/10000000000) := sin_encl2 _ (3809/2048) (iadd (9573679583/10000000000) (9596449773/10000000000) (imul_nn (9585026707/10000000000) (9585102649/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-2836781/2500000000) (2836781/2500000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-311014581/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-240718729/2000000000) := imul_px (-311014581/2500000000) (-240718729/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (4097144291/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (82655857/200000000) := imul_nn (4097144291/10000000000) (82655857/200000000) hp5 hs5 (by norm_num)
  have hS5 : (7528613343/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (3039749213/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (769064017/400000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9675973617/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3260893/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6567597/16777216) := rpow_mid 6 (by norm_num) rp146 rp147 h1 h2
  have hx6 : (1083233/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1087647/524288) := imul_nn (1083233/524288) (1087647/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (265/128) (2207/524288) (by norm_num) hx6
  have hc6 : (-2413480303/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-950602929/2000000000) := cos_encl2 _ (265/128) (isub (-2413480303/5000000000) (-950602929/2000000000) (imul_py (-2395004423/5000000000) (-957993281/2000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-461897/125000000) (461897/125000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4378951387/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (2199576953/2500000000) := sin_encl2 _ (265/128) (iadd (4378951387/5000000000) (2199576953/2500000000) (imul_nn (1755613281/2000000000) (8778144181/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-20163631/10000000000) (20163631/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-944779277/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1847633383/10000000000) := imul_px (-944779277/5000000000) (-1847633383/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (3404448491/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (107630603/312500000) := imul_nn (3404448491/10000000000) (107630603/312500000) hp6 hs6 (by norm_num)
  have hS6 : (3291917033/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (6675556341/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (5657762229/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (2279612653/1000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6012603/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6058485/16777216) := rpow_mid 7 (by norm_num) rp148 rp149 h1 h2
  have hx7 : (588219/262144) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (590661/262144) := imul_nn (588219/262144) (590661/262144) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4605/2048) (1221/262144) (by norm_num) hx7
  have hc7 : (-252264617/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-6233980429/10000000000) := cos_encl2 _ (4605/2048) (isub (-252264617/400000000) (-6233980429/10000000000) (imul_py (-195947873/312500000) (-3135131959/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-36283489/10000000000) (36283489/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (7760635269/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (781913099/1000000000) := sin_encl2 _ (4605/2048) (iadd (7760635269/10000000000) (781913099/1000000000) (imul_nn (7789840879/10000000000) (389496269/500000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-2920561/1000000000) (2920561/1000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1138703077/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-2234128083/10000000000) := imul_px (-1138703077/5000000000) (-2234128083/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2781249219/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2823596467/10000000000) := imul_nn (2781249219/10000000000) (2823596467/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (5445130989/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (11116984599/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (5082459627/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (25619722997/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5603777/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2824743/8388608) := rpow_mid 8 (by norm_num) rp150 rp151 h1 h2
  have hx8 : (1257167/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1262385/524288) := imul_nn (1257167/524288) (1262385/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4921/2048) (2609/524288) (by norm_num) hx8
  have hc8 : (-3713272861/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1471887303/2000000000) := cos_encl2 _ (4921/2048) (isub (-3713272861/5000000000) (-1471887303/2000000000) (imul_py (-924129611/1250000000) (-7392945349/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-16754417/5000000000) (16754417/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (6696848383/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (6770511293/10000000000) := sin_encl2 _ (4921/2048) (iadd (6696848383/10000000000) (6770511293/10000000000) (imul_nn (134672763/200000000) (3366860763/5000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-36789767/10000000000) (36789767/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-312597797/1250000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2458133761/10000000000) := imul_px (-312597797/1250000000) (-2458133761/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (447364389/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (91194889/400000000) := imul_nn (447364389/2000000000) (91194889/400000000) hp8 hs8 (by norm_num)
  have hS8 : (4194739801/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (4329425419/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (345614001/125000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (13949797611/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5266303/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5311703/16777216) := rpow_mid 9 (by norm_num) rp152 rp153 h1 h2
  have hx9 : (1328375/524288) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1334025/524288) := imul_nn (1328375/524288) (1334025/524288) hT hL9 (by norm_num)
  have hd9 := dtrig _ (325/128) (2825/524288) (by norm_num) hx9
  have hc9 : (-8269580251/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4104193497/5000000000) := cos_encl2 _ (325/128) (isub (-8269580251/10000000000) (-4104193497/5000000000) (imul_py (-329561737/400000000) (-411946191/500000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-15268413/5000000000) (15268413/5000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (2811406259/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (2855841503/5000000000) := sin_encl2 _ (325/128) (iadd (2811406259/5000000000) (2855841503/5000000000) (imul_nn (2833603313/5000000000) (2833644449/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-11098527/2500000000) (11098527/2500000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2618167057/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-103063233/400000000) := imul_px (-2618167057/10000000000) (-103063233/400000000) hp9 hc9 (by norm_num)
  have hi9 : (176497903/1000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1808331237/10000000000) := imul_nn (176497903/1000000000) (1808331237/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (1154262509/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (6082270013/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (2941409911/1000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (29707926459/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4981681/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (628337/2097152) := rpow_mid 10 (by norm_num) rp154 rp155 h1 h2
  have hx10 : (2784145/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2795631/1048576) := imul_nn (2784145/1048576) (2795631/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5449/2048) (5743/1048576) (by norm_num) hx10
  have hc10 : (-4445452241/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-1105012071/1250000000) := cos_encl2 _ (5449/2048) (isub (-4445452241/5000000000) (-1105012071/1250000000) (imul_py (-8865567011/10000000000) (-8865434039/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-25337471/10000000000) (25337471/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (2288786903/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2337377879/5000000000) := sin_encl2 _ (5449/2048) (iadd (2288786903/5000000000) (2337377879/5000000000) (imul_nn (578266261/1250000000) (1156549869/2500000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-24278141/5000000000) (24278141/5000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-1331921637/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2624901599/10000000000) := imul_px (-1331921637/5000000000) (-2624901599/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1359225061/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (35015607/250000000) := imul_nn (1359225061/10000000000) (35015607/250000000) hp10 hs10 (by norm_num)
  have hS10 : (3107469271/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1728684207/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (30773324171/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (31108550739/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1184371/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (597759/2097152) := rpow_mid 11 (by norm_num) rp156 rp157 h1 h2
  have hx11 : (362375/131072) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (363897/131072) := imul_nn (362375/131072) (363897/131072) hT hL11 (by norm_num)
  have hd11 := dtrig _ (2837/1024) (761/131072) (by norm_num) hx11
  have hc11 : (-934039901/1000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-185962679/200000000) := cos_encl2 _ (2837/1024) (isub (-934039901/1000000000) (-185962679/200000000) (imul_py (-4659672509/5000000000) (-4659593971/5000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-2631749/1250000000) (2631749/1250000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (893024377/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (3680374291/10000000000) := sin_encl2 _ (2837/1024) (iadd (893024377/2500000000) (3680374291/10000000000) (imul_nn (3626205339/10000000000) (181313323/500000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-54107831/10000000000) (54107831/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-665582129/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-525114069/2000000000) := imul_px (-665582129/2500000000) (-525114069/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (1008674787/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1049030713/10000000000) := imul_nn (1008674787/10000000000) (1049030713/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (89028151/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (831798069/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (15890999479/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (8039395363/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4525017/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2284579/8388608) := rpow_mid 12 (by norm_num) rp158 rp159 h1 h2
  have hx12 : (751077/262144) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (754203/262144) := imul_nn (751077/262144) (754203/262144) hT hL12 (by norm_num)
  have hd12 := dtrig _ (735/256) (1563/262144) (by norm_num) hx12
  have hc12 : (-9652309219/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9620273557/10000000000) := cos_encl2 _ (735/256) (isub (-9652309219/10000000000) (-9620273557/10000000000) (imul_py (-1204547129/1250000000) (-602262859/625000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-15932187/10000000000) (15932187/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (1307309581/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1364788993/5000000000) := sin_encl2 _ (735/256) (iadd (1307309581/5000000000) (1364788993/5000000000) (imul_nn (106882993/400000000) (2672122323/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-57455663/10000000000) (57455663/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-82148101/312500000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1297351759/5000000000) := imul_px (-82148101/312500000) (-1297351759/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (176298561/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (371690783/5000000000) := imul_nn (176298561/2500000000) (371690783/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-2183598477/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-1762905449/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (16243596601/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (16450481509/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (2168995/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2190839/8388608) := rpow_mid 13 (by norm_num) rp160 rp161 h1 h2
  have hx13 : (775345/262144) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (778575/262144) := imul_nn (775345/262144) (778575/262144) hT hL13 (by norm_num)
  have hd13 := dtrig _ (3035/1024) (1615/262144) (by norm_num) hx13
  have hc13 : (-2463343803/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-983140513/1000000000) := cos_encl2 _ (3035/1024) (isub (-2463343803/2500000000) (-983140513/1000000000) (imul_py (-2460620891/2500000000) (-4921148389/5000000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-85091/78125000) (85091/78125000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (1707242769/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (1828550209/10000000000) := sin_encl2 _ (3035/1024) (iadd (1707242769/10000000000) (1828550209/10000000000) (imul_nn (1767879713/10000000000) (353582653/2000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-3789809/625000000) (3789809/625000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-643347463/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1271025453/5000000000) := imul_px (-643347463/2500000000) (-1271025453/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (441432121/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (477559461/10000000000) := imul_nn (441432121/10000000000) (477559461/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-4756988329/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-860991271/2000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (32928625323/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (33378522479/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2085865/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4214963/16777216) := rpow_mid 14 (by norm_num) rp162 rp163 h1 h2
  have hx14 : (398865/131072) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (400495/131072) := imul_nn (398865/131072) (400495/131072) hT hL14 (by norm_num)
  have hd14 := dtrig _ (6245/2048) (815/131072) (by norm_num) hx14
  have hc14 : (-9963185231/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9951533621/10000000000) := cos_encl2 _ (6245/2048) (isub (-9963185231/10000000000) (-9951533621/10000000000) (imul_py (-9957455673/10000000000) (-9957263179/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_px (-2864779/5000000000) (2864779/5000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (17190413/200000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (983368519/10000000000) := sin_encl2 _ (6245/2048) (iadd (17190413/200000000) (983368519/10000000000) (imul_nn (921435677/10000000000) (230363373/2500000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-61915027/10000000000) (61915027/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-2503064699/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-309311683/1250000000) := imul_px (-2503064699/10000000000) (-309311683/1250000000) hp14 hc14 (by norm_num)
  have hi14 : (13357729/625000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (247053023/10000000000) := imul_nn (13357729/625000000) (247053023/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-1815013257/2500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-6779449819/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (33142348987/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (16812787751/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (2011339/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2032731/8388608) := rpow_mid 15 (by norm_num) rp164 rp165 h1 h2
  have hx15 : (3274071/1048576) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (3287721/1048576) := imul_nn (3274071/1048576) (3287721/1048576) hT hL15 (by norm_num)
  have hd15 := dtrig _ (801/256) (6825/1048576) (by norm_num) hx15
  have hc15 : (-10000021001/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-2499539441/2500000000) := cos_encl2 _ (801/256) (isub (-10000021001/10000000000) (-2499539441/2500000000) (imul_py (-9999195287/10000000000) (-4999491739/5000000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-412857/5000000000) (412857/5000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (61774909/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (47985917/2500000000) := sin_encl2 _ (801/256) (iadd (61774909/10000000000) (47985917/2500000000) (imul_nn (15857243/1250000000) (126860633/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_nx (-13016607/2000000000) (13016607/2000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-2423209273/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-1198630609/5000000000) := imul_px (-2423209273/10000000000) (-1198630609/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (3702947/2500000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (4651187/1000000000) := imul_nn (3702947/2500000000) (4651187/1000000000) hp15 hs15 (by norm_num)
  have hS15 : (-9683262301/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-9176711037/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (1326286431/400000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (8418021843/2500000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (1944037/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3930417/16777216) := rpow_mid 16 (by norm_num) rp166 rp167 h1 h2
  have hx16 : (1676195/524288) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (1683037/524288) := imul_nn (1676195/524288) (1683037/524288) hT hL16 (by norm_num)
  have hd16 := dtrig _ (6561/2048) (3421/524288) (by norm_num) hx16
  have hc16 : (-199696353/200000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-9976516623/10000000000) := cos_encl2 _ (6561/2048) (isub (-199696353/200000000) (-9976516623/10000000000) (imul_py (-9980773373/10000000000) (-99805609/100000000) pt42.1 hd16.1 (by norm_num)) (imul_nx (-4044277/10000000000) (4044277/10000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-684933687/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-110934121/2000000000) := sin_encl2 _ (6561/2048) (iadd (-684933687/10000000000) (-110934121/2000000000) (imul_py (-77476093/1250000000) (-154948887/2500000000) pt42.2 hd16.1 (by norm_num)) (imul_nx (-65124943/10000000000) (65124943/10000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-1169577153/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-2312030487/10000000000) := imul_px (-1169577153/5000000000) (-2312030487/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (-6418407/400000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-64271699/5000000000) := imul_px (-6418407/400000000) (-64271699/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (-12022416607/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-2872185381/2500000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (164983503/50000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (16771771987/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (1882869/8388608) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1903825/8388608) := rpow_mid 17 (by norm_num) rp168 rp169 h1 h2
  have hx17 : (3425749/1048576) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (3440171/1048576) := imul_nn (3425749/1048576) (3440171/1048576) hT hL17 (by norm_num)
  have hd17 := dtrig _ (6705/2048) (7211/1048576) (by norm_num) hx17
  have hc17 : (-4960820681/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-618953693/625000000) := cos_encl2 _ (6705/2048) (isub (-4960820681/5000000000) (-618953693/625000000) (imul_py (-9912567423/10000000000) (-9912333027/10000000000) pt45.1 hd17.1 (by norm_num)) (imul_nx (-9073939/10000000000) (9073939/10000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-346910117/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-625636447/5000000000) := sin_encl2 _ (6705/2048) (iadd (-346910117/2500000000) (-625636447/5000000000) (imul_py (-659736141/5000000000) (-32986027/250000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-34084093/5000000000) (34084093/5000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-14073453/62500000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-222284073/1000000000) := imul_px (-14073453/62500000) (-222284073/1000000000) hp17 hc17 (by norm_num)
  have hi17 : (-78732509/2500000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-70213763/2500000000) := imul_px (-78732509/2500000000) (-70213763/2500000000) hp17 hs17 (by norm_num)
  have hS17 : (-14274169087/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-6855791127/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (8170442641/2500000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (16631344461/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_nx (6480865049/10000000000) (3401266853/5000000000) hM hS17 (by norm_num)
  have e2 := imul_nn (37686166681/10000000000) (19255978509/5000000000) hT hI17 (by norm_num)
  have e3 := icmul (-239248701/62500000) (-3778829241/1000000000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (588723957/1000000000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (3763099157/5000000000) := iadd (588723957/1000000000) (3763099157/5000000000) (iadd (4416703173/1000000000) (11328622681/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-16526811397/10000000000) (-7905584143/5000000000) hT hS17 (by norm_num)
  have f2 := imul_py (-1585175019/1000000000) (-7723621559/5000000000) hM hI17 (by norm_num)
  have f3 := icmul (-1338452653/2500000000) (-1193633971/2500000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (738993521/2000000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (1348598129/2500000000) := isub (738993521/2000000000) (1348598129/2500000000) (isub (-1079568279/10000000000) (2536369/625000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (588723957/1000000000)^2 ≤ PRe 17 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (738993521/2000000000)^2 ≤ PIm 17 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 17 σ t (67/128) (135/256) (741/640) (1903825/8388608) (588723957/1000000000) (738993521/2000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx5 (σ t : ℝ) (h1 : (135/256) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (369/320) ≤ t) (h4 : t ≤ (741/640)) : ZC σ t := by
  refine ⟨15, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (369/320) ≤ t ∧ t ≤ (741/640) := ⟨h3, h4⟩
  have hM : (-121/256) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11640555/16777216) := rpow_mid 2 (by norm_num) rp170 rp171 h1 h2
  have hx2 : (837841/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (841519/1048576) := imul_nn (837841/1048576) (841519/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (205/256) (1839/1048576) (by norm_num) hx2
  have hc2 : (1737214833/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (871756401/1250000000) := cos_encl2 _ (205/256) (isub (1737214833/2500000000) (871756401/1250000000) (imul_nn (1740362479/2500000000) (435091289/625000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-1573823/1250000000) (1573823/1250000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (179169541/250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (17978027/25000000) := sin_encl2 _ (205/256) (iadd (179169541/250000000) (17978027/25000000) (imul_nn (7178990699/10000000000) (7179001741/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-12209059/10000000000) (12209059/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (480829651/1000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4838813941/10000000000) := imul_nn (480829651/1000000000) (4838813941/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (991817779/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4989486029/10000000000) := imul_nn (991817779/2000000000) (4989486029/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1480829651/1000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14838813941/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (991817779/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4989486029/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9399681/16777216) := rpow_mid 3 (by norm_num) rp172 rp173 h1 h2
  have hx3 : (1328375/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1334025/1048576) := imul_nn (1328375/1048576) (1334025/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (325/256) (2825/1048576) (by norm_num) hx3
  have hc3 : (588309351/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2993013353/10000000000) := cos_encl2 _ (325/256) (isub (588309351/2000000000) (2993013353/10000000000) (imul_nn (2967274669/10000000000) (2967285439/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-12863957/5000000000) (12863957/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9541589779/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (597350809/625000000) := sin_encl2 _ (325/256) (iadd (9541589779/10000000000) (597350809/625000000) (imul_nn (298424501/312500000) (9549618691/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-7994253/10000000000) (7994253/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2051233/12500000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (167687957/1000000000) := imul_nn (2051233/12500000) (167687957/1000000000) hp3 hc3 (by norm_num)
  have hi3 : (665365043/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5354792643/10000000000) := imul_nn (665365043/1250000000) (5354792643/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (1644928291/1000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16515693511/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (10282009239/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (646517417/625000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8076579/16777216) := rpow_mid 4 (by norm_num) rp174 rp175 h1 h2
  have hx4 : (838111/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (841761/524288) := imul_nn (838111/524288) (841761/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3281/2048) (1825/524288) (by norm_num) hx4
  have hc4 : (-21705361/625000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-55539931/2000000000) := cos_encl2 _ (3281/2048) (isub (-21705361/625000000) (-55539931/2000000000) (imul_py (-312493663/10000000000) (-39061471/1250000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-34792113/10000000000) (34792113/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4996983937/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2499050989/2500000000) := sin_encl2 _ (3281/2048) (iadd (4996983937/5000000000) (2499050989/2500000000) (imul_nn (9995055637/10000000000) (9995116193/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_nx (-1087763/10000000000) (1087763/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-2612249/156250000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-2077547/156250000) := imul_px (-2612249/156250000) (-2077547/156250000) hp4 hc4 (by norm_num)
  have hi4 : (4785126697/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2406094401/5000000000) := imul_nn (4785126697/10000000000) (2406094401/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (8141049487/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (16382730503/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (235423999/156250000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7578233737/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7179969/16777216) := rpow_mid 5 (by norm_num) rp176 rp177 h1 h2
  have hx5 : (973017/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (977191/524288) := imul_nn (973017/524288) (977191/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3809/2048) (2087/524288) (by norm_num) hx5
  have hc5 : (-2888734967/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2812402759/10000000000) := cos_encl2 _ (3809/2048) (isub (-2888734967/10000000000) (-2812402759/10000000000) (imul_py (-712645039/2500000000) (-285055757/1000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-38154811/10000000000) (38154811/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9573679583/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9596449773/10000000000) := sin_encl2 _ (3809/2048) (iadd (9573679583/10000000000) (9596449773/10000000000) (imul_nn (9585026707/10000000000) (9585102649/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-2836781/2500000000) (2836781/2500000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-618130789/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-37376579/312500000) := imul_px (-618130789/5000000000) (-37376579/312500000) hp5 hc5 (by norm_num)
  have hi5 : (2035733411/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (513361483/1250000000) := imul_nn (2035733411/5000000000) (513361483/1250000000) hp5 hs5 (by norm_num)
  have hS5 : (3761459349/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (607467199/400000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (9569301379/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9631679669/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6521791/16777216) := rpow_mid 6 (by norm_num) rp178 rp179 h1 h2
  have hx6 : (1083233/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1087647/524288) := imul_nn (1083233/524288) (1087647/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (265/128) (2207/524288) (by norm_num) hx6
  have hc6 : (-2413480303/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-950602929/2000000000) := cos_encl2 _ (265/128) (isub (-2413480303/5000000000) (-950602929/2000000000) (imul_py (-2395004423/5000000000) (-957993281/2000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-461897/125000000) (461897/125000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4378951387/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (2199576953/2500000000) := sin_encl2 _ (265/128) (iadd (4378951387/5000000000) (2199576953/2500000000) (imul_nn (1755613281/2000000000) (8778144181/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-20163631/10000000000) (20163631/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1876379743/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1834746837/10000000000) := imul_px (-1876379743/10000000000) (-1834746837/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (676140749/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3420157713/10000000000) := imul_nn (676140749/2000000000) (3420157713/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (13169457653/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (6675966569/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (22519306503/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22683517051/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (93947/262144) := rpow_mid 7 (by norm_num) rp180 rp181 h1 h2
  have hx7 : (588219/262144) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (590661/262144) := imul_nn (588219/262144) (590661/262144) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4605/2048) (1221/262144) (by norm_num) hx7
  have hc7 : (-252264617/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-6233980429/10000000000) := cos_encl2 _ (4605/2048) (isub (-252264617/400000000) (-6233980429/10000000000) (imul_py (-195947873/312500000) (-3135131959/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-36283489/10000000000) (36283489/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (7760635269/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (781913099/1000000000) := sin_encl2 _ (4605/2048) (iadd (7760635269/10000000000) (781913099/1000000000) (imul_nn (7789840879/10000000000) (389496269/500000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-2920561/1000000000) (2920561/1000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1130080413/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-221721031/1000000000) := imul_px (-1130080413/5000000000) (-221721031/1000000000) hp7 hc7 (by norm_num)
  have hi7 : (2760188411/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (350276899/1250000000) := imul_nn (2760188411/10000000000) (350276899/1250000000) hp7 hs7 (by norm_num)
  have hS7 : (10909296827/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2783680707/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (12639747457/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (25485732243/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2801891/8388608) := rpow_mid 8 (by norm_num) rp182 rp183 h1 h2
  have hx8 : (1257167/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1262385/524288) := imul_nn (1257167/524288) (1262385/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4921/2048) (2609/524288) (by norm_num) hx8
  have hc8 : (-3713272861/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1471887303/2000000000) := cos_encl2 _ (4921/2048) (isub (-3713272861/5000000000) (-1471887303/2000000000) (imul_py (-924129611/1250000000) (-7392945349/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-16754417/5000000000) (16754417/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (6696848383/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (6770511293/10000000000) := sin_encl2 _ (4921/2048) (iadd (6696848383/10000000000) (6770511293/10000000000) (imul_nn (134672763/200000000) (3366860763/5000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-36789767/10000000000) (36789767/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1240275599/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2438247703/10000000000) := imul_px (-1240275599/5000000000) (-2438247703/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (1109363139/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2261428197/10000000000) := imul_nn (1109363139/5000000000) (2261428197/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (8428745629/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (69571801/80000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (3437277649/1250000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (693679011/250000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (1316577/4194304) := rpow_mid 9 (by norm_num) rp184 rp185 h1 h2
  have hx9 : (1328375/524288) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1334025/524288) := imul_nn (1328375/524288) (1334025/524288) hT hL9 (by norm_num)
  have hd9 := dtrig _ (325/128) (2825/524288) (by norm_num) hx9
  have hc9 : (-8269580251/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4104193497/5000000000) := cos_encl2 _ (325/128) (isub (-8269580251/10000000000) (-4104193497/5000000000) (imul_py (-329561737/400000000) (-411946191/500000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-15268413/5000000000) (15268413/5000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (2811406259/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (2855841503/5000000000) := sin_encl2 _ (325/128) (iadd (2811406259/5000000000) (2855841503/5000000000) (imul_nn (2833603313/5000000000) (2833644449/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-11098527/2500000000) (11098527/2500000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-10139811/39062500) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2554560791/10000000000) := imul_px (-10139811/39062500) (-2554560791/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (874947563/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (358575367/2000000000) := imul_nn (874947563/5000000000) (358575367/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (5832954013/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (3070957167/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (14624058159/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (1181601491/400000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2490843/8388608) := rpow_mid 10 (by norm_num) rp186 rp187 h1 h2
  have hx10 : (2784145/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2795631/1048576) := imul_nn (2784145/1048576) (2795631/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5449/2048) (5743/1048576) (by norm_num) hx10
  have hc10 : (-4445452241/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-1105012071/1250000000) := cos_encl2 _ (5449/2048) (isub (-4445452241/5000000000) (-1105012071/1250000000) (imul_py (-8865567011/10000000000) (-8865434039/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-25337471/10000000000) (25337471/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (2288786903/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2337377879/5000000000) := sin_encl2 _ (5449/2048) (iadd (2288786903/5000000000) (2337377879/5000000000) (imul_nn (578266261/1250000000) (1156549869/2500000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-24278141/5000000000) (24278141/5000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2639990711/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-325174711/1250000000) := imul_px (-2639990711/10000000000) (-325174711/1250000000) hp10 hc10 (by norm_num)
  have hi10 : (33676357/250000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1388082821/10000000000) := imul_nn (33676357/250000000) (1388082821/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (1596481651/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1770258323/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (15297585299/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (966503753/312500000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4737489/16777216) := rpow_mid 11 (by norm_num) rp188 rp189 h1 h2
  have hx11 : (362375/131072) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (363897/131072) := imul_nn (362375/131072) (363897/131072) hT hL11 (by norm_num)
  have hd11 := dtrig _ (2837/1024) (761/131072) (by norm_num) hx11
  have hc11 : (-934039901/1000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-185962679/200000000) := cos_encl2 _ (2837/1024) (isub (-934039901/1000000000) (-185962679/200000000) (imul_py (-4659672509/5000000000) (-4659593971/5000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-2631749/1250000000) (2631749/1250000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (893024377/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (3680374291/10000000000) := sin_encl2 _ (2837/1024) (iadd (893024377/2500000000) (3680374291/10000000000) (imul_nn (3626205339/10000000000) (181313323/500000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-54107831/10000000000) (54107831/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2637507771/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2601091911/10000000000) := imul_px (-2637507771/10000000000) (-2601091911/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (999270819/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (32476583/312500000) := imul_nn (999270819/10000000000) (32476583/312500000) hp11 hs11 (by norm_num)
  have hS11 : (555455531/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (187884947/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (31594441417/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (62436271/19531250) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2262511/8388608) := rpow_mid 12 (by norm_num) rp190 rp191 h1 h2
  have hx12 : (751077/262144) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (754203/262144) := imul_nn (751077/262144) (754203/262144) hT hL12 (by norm_num)
  have hd12 := dtrig _ (735/256) (1563/262144) (by norm_num) hx12
  have hc12 : (-9652309219/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9620273557/10000000000) := cos_encl2 _ (735/256) (isub (-9652309219/10000000000) (-9620273557/10000000000) (imul_py (-1204547129/1250000000) (-602262859/625000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-15932187/10000000000) (15932187/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (1307309581/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1364788993/5000000000) := sin_encl2 _ (735/256) (iadd (1307309581/5000000000) (1364788993/5000000000) (imul_nn (106882993/400000000) (2672122323/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-57455663/10000000000) (57455663/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2603346799/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2569639063/10000000000) := imul_px (-2603346799/10000000000) (-2569639063/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (698382171/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (184050209/2500000000) := imul_nn (698382171/10000000000) (184050209/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (-511972817/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-203776791/1250000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (8073205897/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (8175892897/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4337995/16777216) := rpow_mid 13 (by norm_num) rp192 rp193 h1 h2
  have hx13 : (775345/262144) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (778575/262144) := imul_nn (775345/262144) (778575/262144) hT hL13 (by norm_num)
  have hd13 := dtrig _ (3035/1024) (1615/262144) (by norm_num) hx13
  have hc13 : (-2463343803/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-983140513/1000000000) := cos_encl2 _ (3035/1024) (isub (-2463343803/2500000000) (-983140513/1000000000) (imul_py (-2460620891/2500000000) (-4921148389/5000000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-85091/78125000) (85091/78125000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (1707242769/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (1828550209/10000000000) := sin_encl2 _ (3035/1024) (iadd (1707242769/10000000000) (1828550209/10000000000) (imul_nn (1767879713/10000000000) (353582653/2000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-3789809/625000000) (3789809/625000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2547734523/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1258354431/5000000000) := imul_px (-2547734523/10000000000) (-1258354431/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (218515713/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (472798447/10000000000) := imul_nn (218515713/5000000000) (472798447/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-4595625791/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-414692319/1000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (16364927507/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (6635274007/2000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4171735/16777216) := rpow_mid 14 (by norm_num) rp194 rp195 h1 h2
  have hx14 : (398865/131072) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (400495/131072) := imul_nn (398865/131072) (400495/131072) hT hL14 (by norm_num)
  have hd14 := dtrig _ (6245/2048) (815/131072) (by norm_num) hx14
  have hc14 : (-9963185231/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9951533621/10000000000) := cos_encl2 _ (6245/2048) (isub (-9963185231/10000000000) (-9951533621/10000000000) (imul_py (-9957455673/10000000000) (-9957263179/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_px (-2864779/5000000000) (2864779/5000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (17190413/200000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (983368519/10000000000) := sin_encl2 _ (6245/2048) (iadd (17190413/200000000) (983368519/10000000000) (imul_nn (921435677/10000000000) (230363373/2500000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-61915027/10000000000) (61915027/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-123869683/500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-489823043/2000000000) := imul_px (-123869683/500000000) (-489823043/2000000000) hp14 hc14 (by norm_num)
  have hi14 : (211531727/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (122259643/5000000000) := imul_nn (211531727/10000000000) (122259643/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-7073019451/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-1319207681/2000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (32941386741/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (33420889321/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3980349/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4022683/16777216) := rpow_mid 15 (by norm_num) rp196 rp197 h1 h2
  have hx15 : (3274071/1048576) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (3287721/1048576) := imul_nn (3274071/1048576) (3287721/1048576) hT hL15 (by norm_num)
  have hd15 := dtrig _ (801/256) (6825/1048576) (by norm_num) hx15
  have hc15 : (-10000021001/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-2499539441/2500000000) := cos_encl2 _ (801/256) (isub (-10000021001/10000000000) (-2499539441/2500000000) (imul_py (-9999195287/10000000000) (-4999491739/5000000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-412857/5000000000) (412857/5000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (61774909/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (47985917/2500000000) := sin_encl2 _ (801/256) (iadd (61774909/10000000000) (47985917/2500000000) (imul_nn (15857243/1250000000) (126860633/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_nx (-13016607/2000000000) (13016607/2000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-2397710949/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-296504477/1250000000) := imul_px (-2397710949/10000000000) (-296504477/1250000000) hp15 hc15 (by norm_num)
  have hi15 : (14655929/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (46022447/10000000000) := imul_nn (14655929/10000000000) (46022447/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (-11838413/12500000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-8968074221/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (3295604267/1000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (4183363971/1250000000) := SI_step 14 hI14 hi15 (by norm_num)
  have e1 := imul_nx (4203784791/10000000000) (1119099979/2500000000) hM hS15 (by norm_num)
  have e2 := imul_nn (38002436703/10000000000) (19374204391/5000000000) hT hI15 (by norm_num)
  have e3 := icmul (-7193132847/2000000000) (-889513431/250000000) (((15:ℕ)):ℝ) (by positivity) hr15 (by norm_num)
  have hPR : (6240557259/10000000000) ≤ PRe 15 σ t ∧ PRe 15 σ t ≤ (3822135729/5000000000) := iadd (6240557259/10000000000) (3822135729/5000000000) (iadd (21103110747/5000000000) (21612404349/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-5482665021/5000000000) (-5170655293/5000000000) hT hS15 (by norm_num)
  have f2 := imul_py (-1977293127/1250000000) (-15448145001/10000000000) hM hI15 (by norm_num)
  have f3 := icmul (43967787/2000000000) (138067341/2000000000) (((15:ℕ)):ℝ) (by positivity) hi15 (by norm_num)
  have hPI : (1896239127/5000000000) ≤ PIm 15 σ t ∧ PIm 15 σ t ≤ (1051439099/2000000000) := isub (1896239127/5000000000) (1051439099/2000000000) (isub (4482814959/10000000000) (547703443/1000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6240557259/10000000000)^2 ≤ PRe 15 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1896239127/5000000000)^2 ≤ PIm 15 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 15 σ t (135/256) (17/32) (741/640) (4022683/16777216) (6240557259/10000000000) (1896239127/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp15.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx6 (σ t : ℝ) (h1 : (67/128) ≤ σ) (h2 : σ ≤ (135/256)) (h3 : (741/640) ≤ t) (h4 : t ≤ (93/80)) : ZC σ t := by
  refine ⟨18, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (741/640) ≤ t ∧ t ≤ (93/80) := ⟨h3, h4⟩
  have hM : (-61/128) ≤ σ - 1 ∧ σ - 1 ≤ (-121/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5820275/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2918029/4194304) := rpow_mid 2 (by norm_num) rp138 rp139 h1 h2
  have hx2 : (420759/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (422505/524288) := imul_nn (420759/524288) (422505/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1647/2048) (873/524288) (by norm_num) hx2
  have hc2 : (692487937/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (347443791/500000000) := cos_encl2 _ (1647/2048) (isub (692487937/1000000000) (347443791/500000000) (imul_nn (3468436393/5000000000) (1734220601/2500000000) pt107.1 hd2.1 (by norm_num)) (imul_px (-1499177/1250000000) (1499177/1250000000) pt107.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3595596559/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (288572181/400000000) := sin_encl2 _ (1647/2048) (iadd (3595596559/5000000000) (288572181/400000000) (imul_nn (1800685957/2500000000) (1440550763/2000000000) pt107.2 hd2.1 (by norm_num)) (imul_px (-1155071/1000000000) (1155071/1000000000) pt107.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4804694923/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2417209287/5000000000) := imul_nn (4804694923/10000000000) (2417209287/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (4989471617/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1254770149/2500000000) := imul_nn (4989471617/10000000000) (1254770149/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (14804694923/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7417209287/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4989471617/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1254770149/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (2349919/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4720053/8388608) := rpow_mid 3 (by norm_num) rp140 rp141 h1 h2
  have hx3 : (1333465/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1339175/1048576) := imul_nn (1333465/1048576) (1339175/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1305/1024) (2855/1048576) (by norm_num) hx3
  have hc3 : (2894570157/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (736665381/2500000000) := cos_encl2 _ (1305/1024) (isub (2894570157/10000000000) (736665381/2500000000) (imul_nn (2920610427/10000000000) (1460310627/5000000000) pt108.1 hd3.1 (by norm_num)) (imul_px (-2604027/1000000000) (2604027/1000000000) pt108.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4778002973/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (598246599/625000000) := sin_encl2 _ (1305/1024) (iadd (4778002973/5000000000) (598246599/625000000) (imul_nn (9563958039/10000000000) (9563993491/10000000000) pt108.2 hd3.1 (by norm_num)) (imul_px (-7952093/10000000000) (7952093/10000000000) pt108.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (101357779/625000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (207251289/1250000000) := imul_nn (101357779/625000000) (207251289/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (107077789/200000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5385886487/10000000000) := imul_nn (107077789/200000000) (5385886487/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (16426419387/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8246214443/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (10343361067/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10404967083/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (4038287/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4060217/8388608) := rpow_mid 4 (by norm_num) rp142 rp143 h1 h2
  have hx4 : (420759/262144) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (422505/262144) := imul_nn (420759/262144) (422505/262144) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1647/1024) (873/262144) (by norm_num) hx4
  have hc4 : (-40921127/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-6853033/200000000) := cos_encl2 _ (1647/1024) (isub (-40921127/1000000000) (-6853033/200000000) (imul_py (-375932503/10000000000) (-375930417/10000000000) pt109.1 hd4.1 (by norm_num)) (imul_px (-33278767/10000000000) (33278767/10000000000) pt109.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (2497905971/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4997091591/5000000000) := sin_encl2 _ (1647/1024) (iadd (2497905971/2500000000) (4997091591/5000000000) (imul_nn (4996437913/5000000000) (249823281/250000000) pt109.2 hd4.1 (by norm_num)) (imul_nx (-625971/5000000000) (625971/5000000000) pt109.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-24758079/1250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-82476479/5000000000) := imul_px (-24758079/1250000000) (-82476479/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (4809980969/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (483734041/1000000000) := imul_nn (4809980969/10000000000) (483734041/1000000000) hp4 hs4 (by norm_num)
  have hS4 : (3245670951/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2040934491/1250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3788335509/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (15242307493/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1794991/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7225251/16777216) := rpow_mid 5 (by norm_num) rp144 rp145 h1 h2
  have hx5 : (15265/8192) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (15327/8192) := imul_nn (15265/8192) (15327/8192) hT hL5 (by norm_num)
  have hd5 := dtrig _ (239/128) (31/8192) (by norm_num) hx5
  have hc5 : (-2956898231/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2884493773/10000000000) := cos_encl2 _ (239/128) (isub (-2956898231/10000000000) (-2884493773/10000000000) (imul_py (-2920706459/10000000000) (-584137109/2000000000) pt110.1 hd5.1 (by norm_num)) (imul_px (-9047943/2500000000) (9047943/2500000000) pt110.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (597052907/625000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (191500399/200000000) := sin_encl2 _ (239/128) (iadd (597052907/625000000) (191500399/200000000) (imul_nn (9563898991/10000000000) (9563967471/10000000000) pt110.2 hd5.1 (by norm_num)) (imul_nx (-11052479/10000000000) (11052479/10000000000) pt110.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-636706707/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-617222829/5000000000) := imul_px (-636706707/5000000000) (-617222829/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (2044114293/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2061781957/5000000000) := imul_nn (2044114293/5000000000) (2061781957/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (14954941341/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1509303027/1000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (9620785311/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19365871407/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3260893/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6567597/16777216) := rpow_mid 6 (by norm_num) rp146 rp147 h1 h2
  have hx6 : (2175067/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2184101/1048576) := imul_nn (2175067/1048576) (2184101/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4257/2048) (4517/1048576) (by norm_num) hx6
  have hc6 : (-980069977/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-120625547/250000000) := cos_encl2 _ (4257/2048) (isub (-980069977/2000000000) (-120625547/250000000) (imul_py (-2431354221/5000000000) (-4862663323/10000000000) pt111.1 hd6.1 (by norm_num)) (imul_px (-37641443/10000000000) (37641443/10000000000) pt111.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (871705301/1000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4379514361/5000000000) := sin_encl2 _ (4257/2048) (iadd (871705301/1000000000) (4379514361/5000000000) (imul_nn (1092250041/1250000000) (2184520351/2500000000) pt111.2 hd6.1 (by norm_num)) (imul_nx (-10473659/5000000000) (10473659/5000000000) pt111.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1918287469/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-375124933/2000000000) := imul_px (-1918287469/10000000000) (-375124933/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (1694284507/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (857200783/2500000000) := imul_nn (1694284507/5000000000) (857200783/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (814790867/625000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2643481121/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (5657534909/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22794674539/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6012603/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6058485/16777216) := rpow_mid 7 (by norm_num) rp148 rp149 h1 h2
  have hx7 : (1180973/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1186003/524288) := imul_nn (1180973/524288) (1186003/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4623/2048) (2515/524288) (by norm_num) hx7
  have hc7 : (-6375657341/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1260275951/2000000000) := cos_encl2 _ (4623/2048) (isub (-6375657341/10000000000) (-1260275951/2000000000) (imul_py (-6338555013/10000000000) (-6338482083/10000000000) pt112.1 hd7.1 (by norm_num)) (imul_px (-4637791/1250000000) (4637791/1250000000) pt112.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (7704019951/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (776492081/1000000000) := sin_encl2 _ (4623/2048) (iadd (7704019951/10000000000) (776492081/1000000000) (imul_nn (1546885177/2000000000) (1933628719/2500000000) pt112.2 hd7.1 (by norm_num)) (imul_nx (-15202967/5000000000) (15202967/5000000000) pt112.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1151169073/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-2258282591/10000000000) := imul_px (-1151169073/5000000000) (-2258282591/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1380479737/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (140201021/500000000) := imul_nn (1380479737/5000000000) (140201021/500000000) hp7 hs7 (by norm_num)
  have hS7 : (5367157863/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (5479561507/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2539109911/1000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (25598694959/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5603777/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2824743/8388608) := rpow_mid 8 (by norm_num) rp150 rp151 h1 h2
  have hx8 : (2524555/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2535029/1048576) := imul_nn (2524555/1048576) (2535029/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4941/2048) (5237/1048576) (by norm_num) hx8
  have hc8 : (-936463873/1250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7425080627/10000000000) := cos_encl2 _ (4941/2048) (isub (-936463873/1250000000) (-7425080627/10000000000) (imul_py (-7458442317/10000000000) (-3729174647/5000000000) pt113.1 hd8.1 (by norm_num)) (imul_px (-33268667/10000000000) (33268667/10000000000) pt113.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (6623870493/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (6698454349/10000000000) := sin_encl2 _ (4941/2048) (iadd (6623870493/10000000000) (6698454349/10000000000) (imul_nn (6661120881/10000000000) (6661203961/10000000000) pt113.2 hd8.1 (by norm_num)) (imul_nx (-9312597/2500000000) (9312597/2500000000) pt113.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-31534073/125000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1240029813/5000000000) := imul_px (-31534073/125000000) (-1240029813/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (2212446517/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1127804043/5000000000) := imul_nn (2212446517/10000000000) (1127804043/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (4105794943/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (2119765847/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (27603545627/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (5570860609/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5266303/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5311703/16777216) := rpow_mid 9 (by norm_num) rp152 rp153 h1 h2
  have hx9 : (1333775/524288) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1339377/524288) := imul_nn (1333775/524288) (1339377/524288) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5221/2048) (2801/524288) (by norm_num) hx9
  have hc9 : (-1040818199/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8266778249/10000000000) := cos_encl2 _ (5221/2048) (isub (-1040818199/1250000000) (-8266778249/10000000000) (imul_py (-8296721123/10000000000) (-4148301359/5000000000) pt114.1 hd9.1 (by norm_num)) (imul_px (-29824469/10000000000) (29824469/10000000000) pt114.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (5538105299/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (5626835161/10000000000) := sin_encl2 _ (5221/2048) (iadd (5538105299/10000000000) (5626835161/10000000000) (imul_nn (1116486079/2000000000) (1116502013/2000000000) pt114.2 hd9.1 (by norm_num)) (imul_nx (-5540637/1250000000) (5540637/1250000000) pt114.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2636202407/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2594909613/10000000000) := imul_px (-2636202407/10000000000) (-2594909613/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (1738389763/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (71258729/400000000) := imul_nn (1738389763/10000000000) (71258729/400000000) hp9 hs9 (by norm_num)
  have hS9 : (5575387479/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (235366151/400000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (2934193539/1000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (2963577127/1000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4981681/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (628337/2097152) := rpow_mid 10 (by norm_num) rp154 rp155 h1 h2
  have hx10 : (2795463/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2806841/1048576) := imul_nn (2795463/1048576) (2806841/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5471/2048) (5689/1048576) (by norm_num) hx10
  have hc10 : (-4469665569/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8890037741/10000000000) := cos_encl2 _ (5471/2048) (isub (-4469665569/5000000000) (-8890037741/10000000000) (imul_py (-8914750043/10000000000) (-2228654709/2500000000) pt115.1 hd10.1 (by norm_num)) (imul_px (-4916219/2000000000) (4916219/2000000000) pt115.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (896453113/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (572383171/1250000000) := sin_encl2 _ (5471/2048) (iadd (896453113/2000000000) (572383171/1250000000) (imul_nn (36245057/80000000) (566337351/1250000000) pt115.2 hd10.1 (by norm_num)) (imul_nx (-302291/62500000) (302291/62500000) pt115.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2678352599/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-1319865349/5000000000) := imul_px (-2678352599/10000000000) (-1319865349/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (1330925059/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (685977029/5000000000) := imul_nn (1330925059/10000000000) (685977029/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (4526617/15625000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3244423077/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (30672860449/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1937982833/625000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1184371/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (597759/2097152) := rpow_mid 11 (by norm_num) rp156 rp157 h1 h2
  have hx11 : (1455383/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1461481/524288) := imul_nn (1455383/524288) (1461481/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5697/2048) (3049/524288) (by norm_num) hx11
  have hc11 : (-37519839/40000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-9338844273/10000000000) := cos_encl2 _ (5697/2048) (isub (-37519839/40000000) (-9338844273/10000000000) (imul_py (-9359481147/10000000000) (-2339830719/2500000000) pt116.1 hd11.1 (by norm_num)) (imul_px (-20478603/10000000000) (20478603/10000000000) pt116.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (433361213/1250000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (357580949/1000000000) := sin_encl2 _ (5697/2048) (iadd (433361213/1250000000) (357580949/1000000000) (imul_nn (3521319823/10000000000) (3521379371/10000000000) pt116.2 hd11.1 (by norm_num)) (imul_nx (-54430119/10000000000) (54430119/10000000000) pt116.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2673604661/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1318532983/5000000000) := imul_px (-2673604661/10000000000) (-1318532983/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (978966623/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (50961311/500000000) := imul_nn (978966623/10000000000) (50961311/500000000) hp11 hs11 (by norm_num)
  have hS11 : (223430219/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (607357111/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (247279899/78125000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (8006737887/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4525017/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2284579/8388608) := rpow_mid 12 (by norm_num) rp158 rp159 h1 h2
  have hx12 : (1508335/524288) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1514513/524288) := imul_nn (1508335/524288) (1514513/524288) hT hL12 (by norm_num)
  have hd12 := dtrig _ (369/128) (3089/524288) (by norm_num) hx12
  have hc12 : (-1936421157/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-301618237/312500000) := cos_encl2 _ (369/128) (isub (-1936421157/2000000000) (-301618237/312500000) (imul_py (-9667028579/10000000000) (-966686079/1000000000) pt117.1 hd12.1 (by norm_num)) (imul_px (-7538603/5000000000) (7538603/5000000000) pt117.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (62550363/250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (523194267/2000000000) := sin_encl2 _ (369/128) (iadd (62550363/250000000) (523194267/2000000000) (imul_nn (2558970719/10000000000) (79969223/312500000) pt117.2 hd12.1 (by norm_num)) (imul_nx (-56956199/10000000000) (56956199/10000000000) pt117.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2636854119/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-325400269/1250000000) := imul_px (-2636854119/10000000000) (-325400269/1250000000) hp12 hc12 (by norm_num)
  have hi12 : (674823417/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (142488317/2000000000) := imul_nn (674823417/10000000000) (142488317/2000000000) hp12 hs12 (by norm_num)
  have hS12 : (-24134239/100000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-1995845041/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (32326650489/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (32739393133/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (2168995/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2190839/8388608) := rpow_mid 13 (by norm_num) rp160 rp161 h1 h2
  have hx13 : (778415/262144) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (781649/262144) := imul_nn (778415/262144) (781649/262144) hT hL13 (by norm_num)
  have hd13 := dtrig _ (3047/1024) (1617/262144) (by norm_num) hx13
  have hc13 : (-1974543587/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9852144437/10000000000) := cos_encl2 _ (3047/1024) (isub (-1974543587/2000000000) (-9852144437/10000000000) (imul_py (-9862525001/10000000000) (-9862337371/10000000000) pt118.1 hd13.1 (by norm_num)) (imul_px (-5096467/5000000000) (5096467/5000000000) pt118.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (397896453/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (214161071/1250000000) := sin_encl2 _ (3047/1024) (iadd (397896453/2500000000) (214161071/1250000000) (imul_nn (1652421471/10000000000) (1652452909/10000000000) pt118.2 hd13.1 (by norm_num)) (imul_nx (-60835659/10000000000) (60835659/10000000000) pt118.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2578441559/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2547413351/10000000000) := imul_px (-2578441559/10000000000) (-2547413351/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (82305471/2000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (447456767/10000000000) := imul_nn (82305471/2000000000) (447456767/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-4991865459/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-567907299/1250000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (8184544461/2500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (331868499/100000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2085865/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4214963/16777216) := rpow_mid 14 (by norm_num) rp162 rp163 h1 h2
  have hx14 : (3203549/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3216931/1048576) := imul_nn (3203549/1048576) (3216931/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (3135/1024) (6691/1048576) (by norm_num) hx14
  have hc14 : (-4986532757/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9962655001/10000000000) := cos_encl2 _ (3135/1024) (isub (-4986532757/5000000000) (-9962655001/10000000000) (imul_py (-4983980863/5000000000) (-9967758789/10000000000) pt119.1 hd14.1 (by norm_num)) (imul_px (-1275947/2500000000) (1275947/2500000000) pt119.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (23006709/312500000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (863442797/10000000000) := sin_encl2 _ (3135/1024) (iadd (23006709/312500000) (863442797/10000000000) (imul_nn (3999103/50000000) (159967377/2000000000) pt119.2 hd14.1 (by norm_num)) (imul_nx (-7950739/1250000000) (7950739/1250000000) pt119.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-313193367/1250000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-1238629423/5000000000) := imul_px (-313193367/1250000000) (-1238629423/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (183063083/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (216923919/10000000000) := imul_nn (183063083/10000000000) (216923919/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-1499482479/2000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-3510258619/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (32921240927/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (33403773819/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (2011339/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2032731/8388608) := rpow_mid 15 (by norm_num) rp164 rp165 h1 h2
  have hx15 : (3287385/1048576) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (3301031/1048576) := imul_nn (3287385/1048576) (3301031/1048576) hT hL15 (by norm_num)
  have hd15 := dtrig _ (3217/1024) (6823/1048576) (by norm_num) hx15
  have hc15 : (-500000029/500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-4999893859/5000000000) := cos_encl2 _ (3217/1024) (isub (-500000029/500000000) (-4999893859/5000000000) (imul_py (-1) (-4999894149/5000000000) pt120.1 hd15.1 (by norm_num)) (imul_nx (-29/500000000) (29/500000000) pt120.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (-65158289/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (4061257/625000000) := sin_encl2 _ (3217/1024) (iadd (-65158289/10000000000) (4061257/625000000) (imul_py (-8909/1000000000) (-89087/10000000000) pt120.2 hd15.1 (by norm_num)) (imul_nx (-65069199/10000000000) (65069199/10000000000) pt120.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-96928173/400000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-2397652033/10000000000) := imul_px (-96928173/400000000) (-2397652033/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-123353/78125000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (1968251/1250000000) := imul_px (-123353/78125000) (1968251/1250000000) hp15 hs15 (by norm_num)
  have hS15 : (-124007709/125000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-9418169271/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (32905451743/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (33419519827/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (1944037/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3930417/16777216) := rpow_mid 16 (by norm_num) rp166 rp167 h1 h2
  have hx16 : (3366073/1048576) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3380039/1048576) := imul_nn (3366073/1048576) (3380039/1048576) hT hL16 (by norm_num)
  have hd16 := dtrig _ (1647/512) (6983/1048576) (by norm_num) hx16
  have hc16 : (-9976738463/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-9966510319/10000000000) := cos_encl2 _ (1647/512) (isub (-9976738463/10000000000) (-9966510319/10000000000) (imul_py (-9971734951/10000000000) (-9971513831/10000000000) pt121.1 hd16.1 (by norm_num)) (imul_nx (-625439/1250000000) (625439/1250000000) pt121.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-408870189/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-342455011/5000000000) := sin_encl2 _ (1647/512) (iadd (-408870189/5000000000) (-342455011/5000000000) (imul_py (-751333531/10000000000) (-751316869/10000000000) pt121.2 hd16.1 (by norm_num)) (imul_nx (-66406847/10000000000) (66406847/10000000000) pt121.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-467452317/2000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-1154855777/5000000000) := imul_px (-467452317/2000000000) (-1154855777/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (-95786473/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-158726027/10000000000) := imul_px (-95786473/5000000000) (-158726027/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (-2451575661/2000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-469115233/400000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (32713878797/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (166303969/50000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (1882869/8388608) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1903825/8388608) := rpow_mid 17 (by norm_num) rp168 rp169 h1 h2
  have hx17 : (3439675/1048576) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (3453893/1048576) := imul_nn (3439675/1048576) (3453893/1048576) hT hL17 (by norm_num)
  have hd17 := dtrig _ (1683/512) (7109/1048576) (by norm_num) hx17
  have hc17 : (-990414189/1000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-2471063237/2500000000) := cos_encl2 _ (1683/512) (isub (-990414189/1000000000) (-2471063237/2500000000) (imul_py (-1978862223/2000000000) (-9894083723/10000000000) pt122.1 hd17.1 (by norm_num)) (imul_nx (-393231/400000000) (393231/400000000) pt122.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-303423453/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-276584719/2000000000) := sin_encl2 _ (1683/512) (iadd (-303423453/2000000000) (-276584719/2000000000) (imul_py (-1450037093/10000000000) (-1450003767/10000000000) pt122.2 hd17.1 (by norm_num)) (imul_nx (-16770043/2500000000) (16770043/2500000000) pt122.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-140486307/625000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-1109287349/5000000000) := imul_px (-140486307/625000000) (-1109287349/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (-2689963/78125000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-310404773/10000000000) := imul_px (-2689963/78125000) (-310404773/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (-14505659217/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-13946455523/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (32369563533/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (32950389027/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (913481/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3695417/16777216) := rpow_mid 18 (by norm_num) rp198 rp199 h1 h2
  have hx18 : (877267/262144) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (880941/262144) := imul_nn (877267/262144) (880941/262144) hT hL18 (by norm_num)
  have hd18 := dtrig _ (1717/512) (1837/262144) (by norm_num) hx18
  have hc18 : (-2447755561/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9761302601/10000000000) := cos_encl2 _ (1717/512) (isub (-2447755561/2500000000) (-9761302601/10000000000) (imul_py (-9776282443/10000000000) (-4888021201/5000000000) pt123.1 hd18.1 (by norm_num)) (imul_nx (-14739801/10000000000) (14739801/10000000000) pt123.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-1085955327/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-81393699/400000000) := sin_encl2 _ (1717/512) (iadd (-1085955327/5000000000) (-81393699/400000000) (imul_py (-525850597/2500000000) (-2103350741/10000000000) pt123.2 hd18.1 (by norm_num)) (imul_nx (-34254133/5000000000) (34254133/5000000000) pt123.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-269576237/1250000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-2125922313/10000000000) := imul_px (-269576237/1250000000) (-2125922313/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (-478393767/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-55396257/1250000000) := imul_px (-478393767/10000000000) (-55396257/1250000000) hp18 hs18 (by norm_num)
  have hS18 : (-16662269113/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-4018094459/2500000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (15945584883/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (32507218971/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have e1 := imul_nx (1899177459/2500000000) (63524901/80000000) hM hS18 (by norm_num)
  have e2 := imul_nn (18461997497/5000000000) (18894821027/5000000000) hT hI18 (by norm_num)
  have e3 := icmul (-2426186133/625000000) (-19133300817/5000000000) (((18:ℕ)):ℝ) (by positivity) hr18 (by norm_num)
  have hPR : (2850863351/5000000000) ≤ PRe 18 σ t ∧ PRe 18 σ t ≤ (1492730609/2000000000) := iadd (2850863351/5000000000) (1492730609/2000000000) (iadd (4452070483/1000000000) (45730254679/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-4842471961/2500000000) (-18608799963/10000000000) hT hS18 (by norm_num)
  have f2 := imul_py (-15491721541/10000000000) (-15073560709/10000000000) hM hI18 (by norm_num)
  have f3 := icmul (-4305543903/5000000000) (-498566313/625000000) (((18:ℕ)):ℝ) (by positivity) hi18 (by norm_num)
  have hPI : (3680733873/10000000000) ≤ PIm 18 σ t ∧ PIm 18 σ t ≤ (686751173/1250000000) := isub (3680733873/10000000000) (686751173/1250000000) (isub (-859265427/2000000000) (-1558539211/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (2850863351/5000000000)^2 ≤ PRe 18 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3680733873/10000000000)^2 ≤ PIm 18 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 18 σ t (67/128) (135/256) (93/80) (3695417/16777216) (2850863351/5000000000) (3680733873/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp18.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx7 (σ t : ℝ) (h1 : (135/256) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (741/640) ≤ t) (h4 : t ≤ (93/80)) : ZC σ t := by
  refine ⟨15, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (741/640) ≤ t ∧ t ≤ (93/80) := ⟨h3, h4⟩
  have hM : (-121/256) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11640555/16777216) := rpow_mid 2 (by norm_num) rp170 rp171 h1 h2
  have hx2 : (420759/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (422505/524288) := imul_nn (420759/524288) (422505/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1647/2048) (873/524288) (by norm_num) hx2
  have hc2 : (692487937/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (347443791/500000000) := cos_encl2 _ (1647/2048) (isub (692487937/1000000000) (347443791/500000000) (imul_nn (3468436393/5000000000) (1734220601/2500000000) pt107.1 hd2.1 (by norm_num)) (imul_px (-1499177/1250000000) (1499177/1250000000) pt107.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3595596559/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (288572181/400000000) := sin_encl2 _ (1647/2048) (iadd (3595596559/5000000000) (288572181/400000000) (imul_nn (1800685957/2500000000) (1440550763/2000000000) pt107.2 hd2.1 (by norm_num)) (imul_px (-1155071/1000000000) (1155071/1000000000) pt107.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (239585173/500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (602668309/1250000000) := imul_nn (239585173/500000000) (602668309/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (2487990267/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (200220367/400000000) := imul_nn (2487990267/5000000000) (200220367/400000000) hp2 hs2 (by norm_num)
  have hS2 : (739585173/500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1852668309/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2487990267/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (200220367/400000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9399681/16777216) := rpow_mid 3 (by norm_num) rp172 rp173 h1 h2
  have hx3 : (1333465/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1339175/1048576) := imul_nn (1333465/1048576) (1339175/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1305/1024) (2855/1048576) (by norm_num) hx3
  have hc3 : (2894570157/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (736665381/2500000000) := cos_encl2 _ (1305/1024) (isub (2894570157/10000000000) (736665381/2500000000) (imul_nn (2920610427/10000000000) (1460310627/5000000000) pt108.1 hd3.1 (by norm_num)) (imul_px (-2604027/1000000000) (2604027/1000000000) pt108.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4778002973/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (598246599/625000000) := sin_encl2 _ (1305/1024) (iadd (4778002973/5000000000) (598246599/625000000) (imul_nn (9563958039/10000000000) (9563993491/10000000000) pt108.2 hd3.1 (by norm_num)) (imul_px (-7952093/10000000000) (7952093/10000000000) pt108.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (807389897/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1650910279/10000000000) := imul_nn (807389897/5000000000) (1650910279/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (5330962621/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2681411357/5000000000) := imul_nn (5330962621/10000000000) (2681411357/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (8203241627/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16472256751/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2061388631/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10368331889/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8076579/16777216) := rpow_mid 4 (by norm_num) rp174 rp175 h1 h2
  have hx4 : (420759/262144) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (422505/262144) := imul_nn (420759/262144) (422505/262144) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1647/1024) (873/262144) (by norm_num) hx4
  have hc4 : (-40921127/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-6853033/200000000) := cos_encl2 _ (1647/1024) (isub (-40921127/1000000000) (-6853033/200000000) (imul_py (-375932503/10000000000) (-375930417/10000000000) pt109.1 hd4.1 (by norm_num)) (imul_px (-33278767/10000000000) (33278767/10000000000) pt109.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (2497905971/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4997091591/5000000000) := sin_encl2 _ (1647/1024) (iadd (2497905971/2500000000) (4997091591/5000000000) (imul_nn (4996437913/5000000000) (249823281/250000000) pt109.2 hd4.1 (by norm_num)) (imul_nx (-625971/5000000000) (625971/5000000000) pt109.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-19699497/1000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-4101553/250000000) := imul_px (-19699497/1000000000) (-4101553/250000000) hp4 hc4 (by norm_num)
  have hi4 : (4784004391/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2405607999/5000000000) := imul_nn (4784004391/10000000000) (2405607999/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (4052372071/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (16308194631/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (7545473773/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (15179547887/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7179969/16777216) := rpow_mid 5 (by norm_num) rp176 rp177 h1 h2
  have hx5 : (15265/8192) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (15327/8192) := imul_nn (15265/8192) (15327/8192) hT hL5 (by norm_num)
  have hd5 := dtrig _ (239/128) (31/8192) (by norm_num) hx5
  have hc5 : (-2956898231/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2884493773/10000000000) := cos_encl2 _ (239/128) (isub (-2956898231/10000000000) (-2884493773/10000000000) (imul_py (-2920706459/10000000000) (-584137109/2000000000) pt110.1 hd5.1 (by norm_num)) (imul_px (-9047943/2500000000) (9047943/2500000000) pt110.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (597052907/625000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (191500399/200000000) := sin_encl2 _ (239/128) (iadd (597052907/625000000) (191500399/200000000) (imul_nn (9563898991/10000000000) (9563967471/10000000000) pt110.2 hd5.1 (by norm_num)) (imul_nx (-11052479/10000000000) (11052479/10000000000) pt110.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-632716347/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-613354593/5000000000) := imul_px (-632716347/5000000000) (-613354593/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (2031303497/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4097720767/10000000000) := imul_nn (2031303497/5000000000) (4097720767/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (1494405559/1000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (3016297089/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (957677727/500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9638634327/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6521791/16777216) := rpow_mid 6 (by norm_num) rp178 rp179 h1 h2
  have hx6 : (2175067/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2184101/1048576) := imul_nn (2175067/1048576) (2184101/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4257/2048) (4517/1048576) (by norm_num) hx6
  have hc6 : (-980069977/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-120625547/250000000) := cos_encl2 _ (4257/2048) (isub (-980069977/2000000000) (-120625547/250000000) (imul_py (-2431354221/5000000000) (-4862663323/10000000000) pt111.1 hd6.1 (by norm_num)) (imul_px (-37641443/10000000000) (37641443/10000000000) pt111.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (871705301/1000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4379514361/5000000000) := sin_encl2 _ (4257/2048) (iadd (871705301/1000000000) (4379514361/5000000000) (imul_nn (1092250041/1250000000) (2184520351/2500000000) pt111.2 hd6.1 (by norm_num)) (imul_nx (-10473659/5000000000) (10473659/5000000000) pt111.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1904908287/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-186254289/1000000000) := imul_px (-1904908287/10000000000) (-186254289/1000000000) hp6 hc6 (by norm_num)
  have hi6 : (1682467511/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3404888791/10000000000) := imul_nn (1682467511/5000000000) (3404888791/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (13039147303/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2643788511/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (11259244781/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (4536431489/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (93947/262144) := rpow_mid 7 (by norm_num) rp180 rp181 h1 h2
  have hx7 : (1180973/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1186003/524288) := imul_nn (1180973/524288) (1186003/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4623/2048) (2515/524288) (by norm_num) hx7
  have hc7 : (-6375657341/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1260275951/2000000000) := cos_encl2 _ (4623/2048) (isub (-6375657341/10000000000) (-1260275951/2000000000) (imul_py (-6338555013/10000000000) (-6338482083/10000000000) pt112.1 hd7.1 (by norm_num)) (imul_px (-4637791/1250000000) (4637791/1250000000) pt112.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (7704019951/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (776492081/1000000000) := sin_encl2 _ (4623/2048) (iadd (7704019951/10000000000) (776492081/1000000000) (imul_nn (1546885177/2000000000) (1933628719/2500000000) pt112.2 hd7.1 (by norm_num)) (imul_nx (-15202967/5000000000) (15202967/5000000000) pt112.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-285613003/1250000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-2241181909/10000000000) := imul_px (-285613003/1250000000) (-2241181909/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2740052309/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1391393691/5000000000) := imul_nn (2740052309/10000000000) (1391393691/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (10754243279/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (5488880323/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (25258541871/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (25464944827/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2801891/8388608) := rpow_mid 8 (by norm_num) rp182 rp183 h1 h2
  have hx8 : (2524555/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2535029/1048576) := imul_nn (2524555/1048576) (2535029/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4941/2048) (5237/1048576) (by norm_num) hx8
  have hc8 : (-936463873/1250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7425080627/10000000000) := cos_encl2 _ (4941/2048) (isub (-936463873/1250000000) (-7425080627/10000000000) (imul_py (-7458442317/10000000000) (-3729174647/5000000000) pt113.1 hd8.1 (by norm_num)) (imul_px (-33268667/10000000000) (33268667/10000000000) pt113.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (6623870493/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (6698454349/10000000000) := sin_encl2 _ (4941/2048) (iadd (6623870493/10000000000) (6698454349/10000000000) (imul_nn (6661120881/10000000000) (6661203961/10000000000) pt113.2 hd8.1 (by norm_num)) (imul_nx (-9312597/2500000000) (9312597/2500000000) pt113.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2502317141/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2459996189/10000000000) := imul_px (-2502317141/10000000000) (-2459996189/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (438909609/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2237360353/10000000000) := imul_nn (438909609/2000000000) (2237360353/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (4125963069/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (8517764457/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (6863272479/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1385115259/500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (1316577/4194304) := rpow_mid 9 (by norm_num) rp184 rp185 h1 h2
  have hx9 : (1333775/524288) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1339377/524288) := imul_nn (1333775/524288) (1339377/524288) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5221/2048) (2801/524288) (by norm_num) hx9
  have hc9 : (-1040818199/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8266778249/10000000000) := cos_encl2 _ (5221/2048) (isub (-1040818199/1250000000) (-8266778249/10000000000) (imul_py (-8296721123/10000000000) (-4148301359/5000000000) pt114.1 hd9.1 (by norm_num)) (imul_px (-29824469/10000000000) (29824469/10000000000) pt114.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (5538105299/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (5626835161/10000000000) := sin_encl2 _ (5221/2048) (iadd (5538105299/10000000000) (5626835161/10000000000) (imul_nn (1116486079/2000000000) (1116502013/2000000000) pt114.2 hd9.1 (by norm_num)) (imul_nx (-5540637/1250000000) (5540637/1250000000) pt114.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2613672833/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2572732937/10000000000) := imul_px (-2613672833/10000000000) (-2572732937/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (215441637/1250000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (8831217/50000000) := imul_nn (215441637/1250000000) (8831217/50000000) hp9 hs9 (by norm_num)
  have hS9 : (1127650661/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (37156447/62500000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (7294155753/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (1473427429/500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2490843/8388608) := rpow_mid 10 (by norm_num) rp186 rp187 h1 h2
  have hx10 : (2795463/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2806841/1048576) := imul_nn (2795463/1048576) (2806841/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5471/2048) (5689/1048576) (by norm_num) hx10
  have hc10 : (-4469665569/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8890037741/10000000000) := cos_encl2 _ (5471/2048) (isub (-4469665569/5000000000) (-8890037741/10000000000) (imul_py (-8914750043/10000000000) (-2228654709/2500000000) pt115.1 hd10.1 (by norm_num)) (imul_px (-4916219/2000000000) (4916219/2000000000) pt115.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (896453113/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (572383171/1250000000) := sin_encl2 _ (5471/2048) (iadd (896453113/2000000000) (572383171/1250000000) (imul_nn (36245057/80000000) (566337351/1250000000) pt115.2 hd10.1 (by norm_num)) (imul_nx (-302291/62500000) (302291/62500000) pt115.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-663592529/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-654023501/2500000000) := imul_px (-663592529/2500000000) (-654023501/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (1319007681/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1359669319/10000000000) := imul_nn (1319007681/10000000000) (1359669319/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2983883189/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (832234379/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (30495630693/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (30828217899/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4737489/16777216) := rpow_mid 11 (by norm_num) rp188 rp189 h1 h2
  have hx11 : (1455383/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1461481/524288) := imul_nn (1455383/524288) (1461481/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5697/2048) (3049/524288) (by norm_num) hx11
  have hc11 : (-37519839/40000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-9338844273/10000000000) := cos_encl2 _ (5697/2048) (isub (-37519839/40000000) (-9338844273/10000000000) (imul_py (-9359481147/10000000000) (-2339830719/2500000000) pt116.1 hd11.1 (by norm_num)) (imul_px (-20478603/10000000000) (20478603/10000000000) pt116.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (433361213/1250000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (357580949/1000000000) := sin_encl2 _ (5697/2048) (iadd (433361213/1250000000) (357580949/1000000000) (imul_nn (3521319823/10000000000) (3521379371/10000000000) pt116.2 hd11.1 (by norm_num)) (imul_nx (-54430119/10000000000) (54430119/10000000000) pt116.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-662169697/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2612480357/10000000000) := imul_px (-662169697/2500000000) (-2612480357/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (969839627/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1009724029/10000000000) := imul_nn (969839627/10000000000) (1009724029/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (335204401/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (716457159/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (393318379/125000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3979742741/1250000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2262511/8388608) := rpow_mid 12 (by norm_num) rp190 rp191 h1 h2
  have hx12 : (1508335/524288) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1514513/524288) := imul_nn (1508335/524288) (1514513/524288) hT hL12 (by norm_num)
  have hd12 := dtrig _ (369/128) (3089/524288) (by norm_num) hx12
  have hc12 : (-1936421157/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-301618237/312500000) := cos_encl2 _ (369/128) (isub (-1936421157/2000000000) (-301618237/312500000) (imul_py (-9667028579/10000000000) (-966686079/1000000000) pt117.1 hd12.1 (by norm_num)) (imul_px (-7538603/5000000000) (7538603/5000000000) pt117.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (62550363/250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (523194267/2000000000) := sin_encl2 _ (369/128) (iadd (62550363/250000000) (523194267/2000000000) (imul_nn (2558970719/10000000000) (79969223/312500000) pt117.2 hd12.1 (by norm_num)) (imul_nx (-56956199/10000000000) (56956199/10000000000) pt117.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2611383301/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2578055601/10000000000) := imul_px (-2611383301/10000000000) (-2578055601/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (334152361/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (352779861/5000000000) := imul_nn (334152361/5000000000) (352779861/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-22761789/100000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-930799221/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (16066887521/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (650870033/200000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4337995/16777216) := rpow_mid 13 (by norm_num) rp192 rp193 h1 h2
  have hx13 : (778415/262144) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (781649/262144) := imul_nn (778415/262144) (781649/262144) hT hL13 (by norm_num)
  have hd13 := dtrig _ (3047/1024) (1617/262144) (by norm_num) hx13
  have hc13 : (-1974543587/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9852144437/10000000000) := cos_encl2 _ (3047/1024) (isub (-1974543587/2000000000) (-9852144437/10000000000) (imul_py (-9862525001/10000000000) (-9862337371/10000000000) pt118.1 hd13.1 (by norm_num)) (imul_px (-5096467/5000000000) (5096467/5000000000) pt118.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (397896453/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (214161071/1250000000) := sin_encl2 _ (3047/1024) (iadd (397896453/2500000000) (214161071/1250000000) (imul_nn (1652421471/10000000000) (1652452909/10000000000) pt118.2 hd13.1 (by norm_num)) (imul_nx (-60835659/10000000000) (60835659/10000000000) pt118.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-638183967/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-315252231/1250000000) := imul_px (-638183967/2500000000) (-315252231/1250000000) hp13 hc13 (by norm_num)
  have hi13 : (25464049/625000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (442995861/10000000000) := imul_nn (25464049/625000000) (442995861/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-301807173/625000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-438361629/1000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (16270599913/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (32986497511/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4171735/16777216) := rpow_mid 14 (by norm_num) rp194 rp195 h1 h2
  have hx14 : (3203549/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3216931/1048576) := imul_nn (3203549/1048576) (3216931/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (3135/1024) (6691/1048576) (by norm_num) hx14
  have hc14 : (-4986532757/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9962655001/10000000000) := cos_encl2 _ (3135/1024) (isub (-4986532757/5000000000) (-9962655001/10000000000) (imul_py (-4983980863/5000000000) (-9967758789/10000000000) pt119.1 hd14.1 (by norm_num)) (imul_px (-1275947/2500000000) (1275947/2500000000) pt119.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (23006709/312500000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (863442797/10000000000) := sin_encl2 _ (3135/1024) (iadd (23006709/312500000) (863442797/10000000000) (imul_nn (3999103/50000000) (159967377/2000000000) pt119.2 hd14.1 (by norm_num)) (imul_nx (-7950739/1250000000) (7950739/1250000000) pt119.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-2479850439/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-490370447/2000000000) := imul_px (-2479850439/10000000000) (-490370447/2000000000) hp14 hc14 (by norm_num)
  have hi14 : (113241/6250000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (107349591/5000000000) := imul_nn (113241/6250000) (107349591/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-7308765207/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-273418741/400000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (16361192713/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (33201196693/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3980349/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4022683/16777216) := rpow_mid 15 (by norm_num) rp196 rp197 h1 h2
  have hx15 : (3287385/1048576) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (3301031/1048576) := imul_nn (3287385/1048576) (3301031/1048576) hT hL15 (by norm_num)
  have hd15 := dtrig _ (3217/1024) (6823/1048576) (by norm_num) hx15
  have hc15 : (-500000029/500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-4999893859/5000000000) := cos_encl2 _ (3217/1024) (isub (-500000029/500000000) (-4999893859/5000000000) (imul_py (-1) (-4999894149/5000000000) pt120.1 hd15.1 (by norm_num)) (imul_nx (-29/500000000) (29/500000000) pt120.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (-65158289/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (4061257/625000000) := sin_encl2 _ (3217/1024) (iadd (-65158289/10000000000) (4061257/625000000) (imul_py (-8909/1000000000) (-89087/10000000000) pt120.2 hd15.1 (by norm_num)) (imul_nx (-65069199/10000000000) (65069199/10000000000) pt120.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-599426513/2500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-1186211259/5000000000) := imul_px (-599426513/2500000000) (-1186211259/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (-7811521/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (97377/62500000) := imul_px (-7811521/5000000000) (97377/62500000) hp15 hs15 (by norm_num)
  have hS15 : (-9706471259/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-9207891043/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (2044172649/625000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (33216777013/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have e1 := imul_nx (2158099463/5000000000) (4587824307/10000000000) hM hS15 (by norm_num)
  have e2 := imul_nn (18934149161/5000000000) (19307251639/5000000000) hT hI15 (by norm_num)
  have e3 := icmul (-1798279539/500000000) (-3558633777/1000000000) (((15:ℕ)):ℝ) (by positivity) hr15 (by norm_num)
  have hPR : (1554726617/2500000000) ≤ PRe 15 σ t ∧ PRe 15 σ t ≤ (1523197963/2000000000) := iadd (1554726617/2500000000) (1523197963/2000000000) (iadd (1318265539/312500000) (8640465517/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-11283772839/10000000000) (-2665252837/2500000000) hT hS15 (by norm_num)
  have f2 := imul_py (-15700117261/10000000000) (-15331294867/10000000000) hM hI15 (by norm_num)
  have f3 := icmul (-23434563/1000000000) (292131/12500000) (((15:ℕ)):ℝ) (by positivity) hi15 (by norm_num)
  have hPI : (953454307/2500000000) ≤ PIm 15 σ t ∧ PIm 15 σ t ≤ (5273451543/10000000000) := isub (953454307/2500000000) (5273451543/10000000000) (isub (1011880507/2500000000) (5039105913/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1554726617/2500000000)^2 ≤ PRe 15 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (953454307/2500000000)^2 ≤ PIm 15 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 15 σ t (135/256) (17/32) (93/80) (4022683/16777216) (1554726617/2500000000) (953454307/2500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp15.2 hdR hdI (by norm_num)

theorem cover (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (369/320) ≤ t) (h4 : t ≤ (93/80)) : ZC σ t := by
  rcases le_total σ (67/128) with g1 | g1
  · 
    rcases le_total t (741/640) with g2 | g2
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
    rcases le_total t (741/640) with g5 | g5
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

theorem zeta_ne_zero_rect (s : ℂ) : (33/64) ≤ s.re → s.re ≤ (17/32) → (369/320) ≤ |s.im| → |s.im| ≤ (93/80) → riemannZeta s ≠ 0 := by
  intro h1 h2 h0 h3
  exact zeta_of_ZC s (by linarith) (by linarith) (cover s.re |s.im| h1 h2 h0 h3)

end RB_T120_c68
end EM

#print axioms EM.RB_T120_c68.zeta_ne_zero_rect
