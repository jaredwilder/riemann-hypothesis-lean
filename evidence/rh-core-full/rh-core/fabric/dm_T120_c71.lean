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

namespace RB_T120_c71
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

theorem pt0 : ((437930619/625000000) ≤ Real.cos (1627/2048) ∧ Real.cos (1627/2048) ≤ (1401377981/2000000000)) ∧ ((7134668447/10000000000) ≤ Real.sin (1627/2048) ∧ Real.sin (1627/2048) ≤ (222958389/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (11546379/16777216) ≤ (((2:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (69/128) 69 128 (11546379/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1451135/2097152) :=
  rpow_hi 2 (by norm_num) (17/32) 68 128 (1451135/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((24520389/80000000) ≤ Real.cos (2579/2048) ∧ Real.cos (2579/2048) ≤ (1532524313/5000000000)) ∧ ((380747637/400000000) ≤ Real.sin (2579/2048) ∧ Real.sin (2579/2048) ≤ (4759345463/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (2319859/4194304) ≤ (((3:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (69/128) 69 128 (2319859/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (9359429/16777216) :=
  rpow_hi 3 (by norm_num) (17/32) 68 128 (9359429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((-45174693/2500000000) ≤ Real.cos (1627/1024) ∧ Real.cos (1627/1024) ≤ (-180698771/10000000000)) ∧ ((312448977/312500000) ≤ Real.sin (1627/1024) ∧ Real.sin (1627/1024) ≤ (1999673453/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (7946425/16777216) ≤ (((4:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (69/128) 69 128 (7946425/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (8032961/16777216) :=
  rpow_hi 4 (by norm_num) (17/32) 68 128 (8032961/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-2705172137/10000000000) ≤ Real.cos (1889/1024) ∧ Real.cos (1889/1024) ≤ (-338146517/1250000000)) ∧ ((481357569/500000000) ≤ Real.sin (1889/1024) ∧ Real.sin (1889/1024) ≤ (9627151381/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (7045815/16777216) ≤ (((5:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (69/128) 69 128 (7045815/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (7134971/16777216) :=
  rpow_hi 5 (by norm_num) (17/32) 68 128 (7134971/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((-2321812277/5000000000) ≤ Real.cos (2103/1024) ∧ Real.cos (2103/1024) ≤ (-4643624553/10000000000)) ∧ ((4428226253/5000000000) ≤ Real.sin (2103/1024) ∧ Real.sin (2103/1024) ≤ (8856452507/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (3193137/8388608) ≤ (((6:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (69/128) 69 128 (3193137/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (404769/1048576) :=
  rpow_hi 6 (by norm_num) (17/32) 68 128 (404769/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-1224944253/2000000000) ≤ Real.cos (4567/2048) ∧ Real.cos (4567/2048) ≤ (-382795079/625000000)) ∧ ((988115231/1250000000) ≤ Real.sin (4567/2048) ∧ Real.sin (4567/2048) ≤ (7904921849/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (5877045/16777216) ≤ (((7:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (69/128) 69 128 (5877045/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (2983539/8388608) :=
  rpow_hi 7 (by norm_num) (17/32) 68 128 (2983539/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-3630058593/5000000000) ≤ Real.cos (4881/2048) ∧ Real.cos (4881/2048) ≤ (-1452023437/2000000000)) ∧ ((3438411641/5000000000) ≤ Real.sin (4881/2048) ∧ Real.sin (4881/2048) ≤ (6876823283/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (683609/2097152) ≤ (((8:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (69/128) 69 128 (683609/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (347403/1048576) :=
  rpow_hi 8 (by norm_num) (17/32) 68 128 (347403/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((-1014780659/1250000000) ≤ Real.cos (5157/2048) ∧ Real.cos (5157/2048) ≤ (-8118245271/10000000000)) ∧ ((5839014789/10000000000) ≤ Real.sin (5157/2048) ∧ Real.sin (5157/2048) ≤ (583901479/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (2566217/8388608) ≤ (((9:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (69/128) 69 128 (2566217/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (5221301/16777216) :=
  rpow_hi 9 (by norm_num) (17/32) 68 128 (5221301/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((-4382068827/5000000000) ≤ Real.cos (5405/2048) ∧ Real.cos (5405/2048) ≤ (-8764137653/10000000000)) ∧ ((4815588353/10000000000) ≤ Real.sin (5405/2048) ∧ Real.sin (5405/2048) ≤ (2407794177/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (151533/524288) ≤ (((10:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (69/128) 69 128 (151533/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4937079/16777216) :=
  rpow_hi 10 (by norm_num) (17/32) 68 128 (4937079/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-4617775923/5000000000) ≤ Real.cos (1407/512) ∧ Real.cos (1407/512) ≤ (-1847110369/2000000000)) ∧ ((383465541/1000000000) ≤ Real.sin (1407/512) ∧ Real.sin (1407/512) ≤ (3834655411/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (1151553/4194304) ≤ (((11:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (69/128) 69 128 (1151553/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4693321/16777216) :=
  rpow_hi 11 (by norm_num) (17/32) 68 128 (4693321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-9572521827/10000000000) ≤ Real.cos (5833/2048) ∧ Real.cos (5833/2048) ≤ (-4786260913/5000000000)) ∧ ((2892546607/10000000000) ≤ Real.sin (5833/2048) ∧ Real.sin (5833/2048) ≤ (180784163/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (1098787/4194304) ≤ (((12:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (69/128) 69 128 (1098787/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4481311/16777216) :=
  rpow_hi 12 (by norm_num) (17/32) 68 128 (4481311/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-9796392763/10000000000) ≤ Real.cos (1505/512) ∧ Real.cos (1505/512) ≤ (-4898196381/5000000000)) ∧ ((2007657549/10000000000) ≤ Real.sin (1505/512) ∧ Real.sin (1505/512) ≤ (40153151/200000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (4209539/16777216) ≤ (((13:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (69/128) 69 128 (4209539/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4294749/16777216) :=
  rpow_hi 13 (by norm_num) (17/32) 68 128 (4294749/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((-993142441/1000000000) ≤ Real.cos (3097/1024) ∧ Real.cos (3097/1024) ≤ (-9931424409/10000000000)) ∧ ((1169106153/10000000000) ≤ Real.sin (3097/1024) ∧ Real.sin (3097/1024) ≤ (584553077/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (252793/1048576) ≤ (((14:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (69/128) 69 128 (252793/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (2064475/8388608) :=
  rpow_hi 14 (by norm_num) (17/32) 68 128 (2064475/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((-1249093947/1250000000) ≤ Real.cos (1589/512) ∧ Real.cos (1589/512) ≤ (-399710063/400000000)) ∧ ((380678281/10000000000) ≤ Real.sin (1589/512) ∧ Real.sin (1589/512) ≤ (190339141/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (3897023/16777216) ≤ (((15:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (69/128) 69 128 (3897023/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1990177/8388608) :=
  rpow_hi 15 (by norm_num) (17/32) 68 128 (1990177/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((-9993469591/10000000000) ≤ Real.cos (1627/512) ∧ Real.cos (1627/512) ≤ (-999346959/1000000000)) ∧ ((-180669269/5000000000) ≤ Real.sin (1627/512) ∧ Real.sin (1627/512) ≤ (-361338537/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (3763775/16777216) ≤ (((16:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (69/128) 69 128 (3763775/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((16:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (961549/4194304) :=
  rpow_hi 16 (by norm_num) (17/32) 68 128 (961549/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((-9944423873/10000000000) ≤ Real.cos (3325/1024) ∧ Real.cos (3325/1024) ≤ (-155381623/156250000)) ∧ ((-1052821851/10000000000) ≤ Real.sin (3325/1024) ∧ Real.sin (3325/1024) ≤ (-21056437/200000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (3642761/16777216) ≤ (((17:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (69/128) 69 128 (3642761/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((17:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (465537/2097152) :=
  rpow_hi 17 (by norm_num) (17/32) 68 128 (465537/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((-9854308543/10000000000) ≤ Real.cos (53/16) ∧ Real.cos (53/16) ≤ (-4927154271/5000000000)) ∧ ((-850382731/5000000000) ≤ Real.sin (53/16) ∧ Real.sin (53/16) ≤ (-1700765461/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (441529/2097152) ≤ (((18:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 18 (by norm_num) (69/128) 69 128 (441529/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((18:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1806453/8388608) :=
  rpow_hi 18 (by norm_num) (17/32) 68 128 (1806453/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((6982462949/10000000000) ≤ Real.cos (817/1024) ∧ Real.cos (817/1024) ≤ (139649259/200000000)) ∧ ((894822007/1250000000) ≤ Real.sin (817/1024) ∧ Real.sin (817/1024) ≤ (7158576057/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt52 : ((188658393/625000000) ≤ Real.cos (2589/2048) ∧ Real.cos (2589/2048) ≤ (3018534289/10000000000)) ∧ ((9533543451/10000000000) ≤ Real.sin (2589/2048) ∧ Real.sin (2589/2048) ≤ (2383385863/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt53 : ((-30520113/1250000000) ≤ Real.cos (3267/2048) ∧ Real.cos (3267/2048) ≤ (-244160903/10000000000)) ∧ ((2499254707/2500000000) ≤ Real.sin (3267/2048) ∧ Real.sin (3267/2048) ≤ (9997018829/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt54 : ((-2775610311/10000000000) ≤ Real.cos (3793/2048) ∧ Real.cos (3793/2048) ≤ (-277561031/1000000000)) ∧ ((4803540033/5000000000) ≤ Real.sin (3793/2048) ∧ Real.sin (3793/2048) ≤ (9607080067/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt55 : ((-2358489603/5000000000) ≤ Real.cos (4223/2048) ∧ Real.cos (4223/2048) ≤ (-943395841/2000000000)) ∧ ((8817602121/10000000000) ≤ Real.sin (4223/2048) ∧ Real.sin (4223/2048) ≤ (4408801061/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt56 : ((-3098896659/5000000000) ≤ Real.cos (2293/1024) ∧ Real.cos (2293/1024) ≤ (-6197793317/10000000000)) ∧ ((980970167/1250000000) ≤ Real.sin (2293/1024) ∧ Real.sin (2293/1024) ≤ (7847761337/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt57 : ((-7326926409/10000000000) ≤ Real.cos (4901/2048) ∧ Real.cos (4901/2048) ≤ (-915865801/1250000000)) ∧ ((6805596917/10000000000) ≤ Real.sin (4901/2048) ∧ Real.sin (4901/2048) ≤ (3402798459/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt58 : ((-163553803/200000000) ≤ Real.cos (2589/1024) ∧ Real.cos (2589/1024) ≤ (-8177690149/10000000000)) ∧ ((143886639/250000000) ≤ Real.sin (2589/1024) ∧ Real.sin (2589/1024) ≤ (5755465561/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt59 : ((-176307219/200000000) ≤ Real.cos (5427/2048) ∧ Real.cos (5427/2048) ≤ (-8815360949/10000000000)) ∧ ((472116631/1000000000) ≤ Real.sin (5427/2048) ∧ Real.sin (5427/2048) ≤ (4721166311/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt60 : ((-1855606703/2000000000) ≤ Real.cos (5651/2048) ∧ Real.cos (5651/2048) ≤ (-4639016757/5000000000)) ∧ ((932674049/2500000000) ≤ Real.sin (5651/2048) ∧ Real.sin (5651/2048) ≤ (3730696197/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt61 : ((-1920880429/2000000000) ≤ Real.cos (183/64) ∧ Real.cos (183/64) ≤ (-300137567/312500000)) ∧ ((2784862553/10000000000) ≤ Real.sin (183/64) ∧ Real.sin (183/64) ≤ (1392431277/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt62 : ((-4910084907/5000000000) ≤ Real.cos (6045/2048) ∧ Real.cos (6045/2048) ≤ (-9820169813/10000000000)) ∧ ((943963033/5000000000) ≤ Real.sin (6045/2048) ∧ Real.sin (6045/2048) ≤ (1887926067/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt63 : ((-9945465861/10000000000) ≤ Real.cos (1555/512) ∧ Real.cos (1555/512) ≤ (-497273293/500000000)) ∧ ((130366599/1250000000) ≤ Real.sin (1555/512) ∧ Real.sin (1555/512) ≤ (1042932793/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt64 : ((-1249597377/1250000000) ≤ Real.cos (3191/1024) ∧ Real.cos (3191/1024) ≤ (-1999355803/2000000000)) ∧ ((63447477/2500000000) ≤ Real.sin (3191/1024) ∧ Real.sin (3191/1024) ≤ (253789909/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt65 : ((-9988077091/10000000000) ≤ Real.cos (3267/1024) ∧ Real.cos (3267/1024) ≤ (-998807709/1000000000)) ∧ ((-488176231/10000000000) ≤ Real.sin (3267/1024) ∧ Real.sin (3267/1024) ≤ (-48817623/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt66 : ((-4964840053/5000000000) ≤ Real.cos (6677/2048) ∧ Real.cos (6677/2048) ≤ (-1985936021/2000000000)) ∧ ((-236765961/2000000000) ≤ Real.sin (6677/2048) ∧ Real.sin (6677/2048) ≤ (-295957451/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt67 : ((-2457533911/2500000000) ≤ Real.cos (1703/512) ∧ Real.cos (1703/512) ≤ (-9830135643/10000000000)) ∧ ((-458832297/2500000000) ≤ Real.sin (1703/512) ∧ Real.sin (1703/512) ≤ (-1835329187/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt68 : ((-303046939/312500000) ≤ Real.cos (6939/2048) ∧ Real.cos (6939/2048) ≤ (-9697502047/10000000000)) ∧ ((-2440994477/10000000000) ≤ Real.sin (6939/2048) ∧ Real.sin (6939/2048) ≤ (-610248619/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp69 : (3430769/16777216) ≤ (((19:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 19 (by norm_num) (69/128) 69 128 (3430769/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp70 : (((19:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (219413/1048576) :=
  rpow_hi 19 (by norm_num) (17/32) 68 128 (219413/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt71 : ((-9536446479/10000000000) ≤ Real.cos (1765/512) ∧ Real.cos (1765/512) ≤ (-4768223239/5000000000)) ∧ ((-3009350189/10000000000) ≤ Real.sin (1765/512) ∧ Real.sin (1765/512) ≤ (-752337547/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp72 : (3337207/16777216) ≤ (((20:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 20 (by norm_num) (69/128) 69 128 (3337207/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp73 : (((20:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (3416237/16777216) :=
  rpow_hi 20 (by norm_num) (17/32) 68 128 (3416237/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt74 : ((-1870504507/2000000000) ≤ Real.cos (7175/2048) ∧ Real.cos (7175/2048) ≤ (-4676261267/5000000000)) ∧ ((-1769909761/5000000000) ≤ Real.sin (7175/2048) ∧ Real.sin (7175/2048) ≤ (-3539819521/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp75 : (3250579/16777216) ≤ (((21:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 21 (by norm_num) (69/128) 69 128 (3250579/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp76 : (((21:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (3328827/16777216) :=
  rpow_hi 21 (by norm_num) (17/32) 68 128 (3328827/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt77 : ((-9148999773/10000000000) ≤ Real.cos (7285/2048) ∧ Real.cos (7285/2048) ≤ (-2287249943/2500000000)) ∧ ((-201840303/500000000) ≤ Real.sin (7285/2048) ∧ Real.sin (7285/2048) ≤ (-4036806059/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp78 : (3170077/16777216) ≤ (((22:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 22 (by norm_num) (69/128) 69 128 (3170077/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp79 : (((22:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (3247567/16777216) :=
  rpow_hi 22 (by norm_num) (17/32) 68 128 (3247567/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt80 : ((-8930103541/10000000000) ≤ Real.cos (3695/1024) ∧ Real.cos (3695/1024) ≤ (-446505177/500000000)) ∧ ((-4500361181/10000000000) ≤ Real.sin (3695/1024) ∧ Real.sin (3695/1024) ≤ (-225018059/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp81 : (1547509/8388608) ≤ (((23:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 23 (by norm_num) (69/128) 69 128 (1547509/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp82 : (((23:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (3171775/16777216) :=
  rpow_hi 23 (by norm_num) (17/32) 68 128 (3171775/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (35/64) 70 128 (5742011/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp84 : (((2:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (721649/1048576) :=
  rpow_hi 2 (by norm_num) (69/128) 69 128 (721649/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp85 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (35/64) 70 128 (9200133/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (((3:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (9279441/16777216) :=
  rpow_hi 3 (by norm_num) (69/128) 69 128 (9279441/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp87 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (35/64) 70 128 (3930413/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp88 : (((4:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (3973215/8388608) :=
  rpow_hi 4 (by norm_num) (69/128) 69 128 (3973215/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (35/64) 70 128 (6957777/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp90 : (((5:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (1761455/4194304) :=
  rpow_hi 5 (by norm_num) (69/128) 69 128 (1761455/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp91 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (35/64) 70 128 (6297501/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (((6:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (6386279/16777216) :=
  rpow_hi 6 (by norm_num) (69/128) 69 128 (6386279/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp93 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (35/64) 70 128 (723547/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp94 : (((7:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (2938525/8388608) :=
  rpow_hi 7 (by norm_num) (69/128) 69 128 (2938525/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (35/64) 70 128 (672593/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp96 : (((8:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (5468877/16777216) :=
  rpow_hi 8 (by norm_num) (69/128) 69 128 (5468877/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp97 : (5045083/16777216) ≤ (((9:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (35/64) 70 128 (5045083/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (((9:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (5132439/16777216) :=
  rpow_hi 9 (by norm_num) (69/128) 69 128 (5132439/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp99 : (2381303/8388608) ≤ (((10:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (35/64) 70 128 (2381303/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp100 : (((10:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (4849061/16777216) :=
  rpow_hi 10 (by norm_num) (69/128) 69 128 (4849061/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (1130181/4194304) ≤ (((11:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (35/64) 70 128 (1130181/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp102 : (((11:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (4606217/16777216) :=
  rpow_hi 11 (by norm_num) (69/128) 69 128 (4606217/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp103 : (2155323/8388608) ≤ (((12:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (35/64) 70 128 (2155323/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (((12:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (4395153/16777216) :=
  rpow_hi 12 (by norm_num) (69/128) 69 128 (4395153/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp105 : (4126025/16777216) ≤ (((13:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (35/64) 70 128 (4126025/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp106 : (((13:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (526193/2097152) :=
  rpow_hi 13 (by norm_num) (69/128) 69 128 (526193/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp107 : (3962149/16777216) ≤ (((14:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (35/64) 70 128 (3962149/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp108 : (((14:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (4044693/16777216) :=
  rpow_hi 14 (by norm_num) (69/128) 69 128 (4044693/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt109 : ((6961460623/10000000000) ≤ Real.cos (205/256) ∧ Real.cos (205/256) ≤ (435091289/625000000)) ∧ ((358950087/500000000) ≤ Real.sin (205/256) ∧ Real.sin (205/256) ≤ (7179001741/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt110 : ((1483642719/5000000000) ≤ Real.cos (325/256) ∧ Real.cos (325/256) ≤ (2967285439/10000000000)) ∧ ((954961869/1000000000) ≤ Real.sin (325/256) ∧ Real.sin (325/256) ≤ (9549618691/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt111 : ((-312493663/10000000000) ≤ Real.cos (3281/2048) ∧ Real.cos (3281/2048) ≤ (-156246831/5000000000)) ∧ ((312347381/312500000) ≤ Real.sin (3281/2048) ∧ Real.sin (3281/2048) ≤ (9995116193/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt112 : ((-712645039/2500000000) ≤ Real.cos (3809/2048) ∧ Real.cos (3809/2048) ≤ (-570116031/2000000000)) ∧ ((1198137831/1250000000) ≤ Real.sin (3809/2048) ∧ Real.sin (3809/2048) ≤ (9585102649/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt113 : ((-2395004423/5000000000) ≤ Real.cos (265/128) ∧ Real.cos (265/128) ≤ (-958001769/2000000000)) ∧ ((438907209/500000000) ≤ Real.sin (265/128) ∧ Real.sin (265/128) ≤ (8778144181/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt114 : ((-195947873/312500000) ≤ Real.cos (4605/2048) ∧ Real.cos (4605/2048) ≤ (-1254066387/2000000000)) ∧ ((7789925379/10000000000) ≤ Real.sin (4605/2048) ∧ Real.sin (4605/2048) ≤ (389496269/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt115 : ((-924129611/1250000000) ≤ Real.cos (4921/2048) ∧ Real.cos (4921/2048) ≤ (-7393036887/10000000000)) ∧ ((269348861/400000000) ≤ Real.sin (4921/2048) ∧ Real.sin (4921/2048) ≤ (3366860763/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt116 : ((-329561737/400000000) ≤ Real.cos (325/128) ∧ Real.cos (325/128) ≤ (-257470107/312500000)) ∧ ((5667288897/10000000000) ≤ Real.sin (325/128) ∧ Real.sin (325/128) ≤ (2833644449/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt117 : ((-8865567011/10000000000) ≤ Real.cos (5449/2048) ∧ Real.cos (5449/2048) ≤ (-886556701/1000000000)) ∧ ((185047979/400000000) ≤ Real.sin (5449/2048) ∧ Real.sin (5449/2048) ≤ (1156549869/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt118 : ((-4659672509/5000000000) ≤ Real.cos (2837/1024) ∧ Real.cos (2837/1024) ≤ (-9319345017/10000000000)) ∧ ((3626266459/10000000000) ≤ Real.sin (2837/1024) ∧ Real.sin (2837/1024) ≤ (181313323/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt119 : ((-1204547129/1250000000) ≤ Real.cos (735/256) ∧ Real.cos (735/256) ≤ (-9636377031/10000000000)) ∧ ((1336061161/5000000000) ≤ Real.sin (735/256) ∧ Real.sin (735/256) ≤ (2672122323/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt120 : ((-2460620891/2500000000) ≤ Real.cos (3035/1024) ∧ Real.cos (3035/1024) ≤ (-9842483563/10000000000)) ∧ ((110494579/625000000) ≤ Real.sin (3035/1024) ∧ Real.sin (3035/1024) ≤ (353582653/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt121 : ((-9957455673/10000000000) ≤ Real.cos (6245/2048) ∧ Real.cos (6245/2048) ≤ (-1244681959/1250000000)) ∧ ((921453491/10000000000) ≤ Real.sin (6245/2048) ∧ Real.sin (6245/2048) ≤ (230363373/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt122 : ((-9999195287/10000000000) ≤ Real.cos (801/256) ∧ Real.cos (801/256) ≤ (-4999597643/5000000000)) ∧ ((15857579/1250000000) ≤ Real.sin (801/256) ∧ Real.sin (801/256) ≤ (126860633/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt123 : ((-9980773373/10000000000) ≤ Real.cos (6561/2048) ∧ Real.cos (6561/2048) ≤ (-2495193343/2500000000)) ∧ ((-77476093/1250000000) ≤ Real.sin (6561/2048) ∧ Real.sin (6561/2048) ≤ (-619808743/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt124 : ((-9912567423/10000000000) ≤ Real.cos (6705/2048) ∧ Real.cos (6705/2048) ≤ (-4956283711/5000000000)) ∧ ((-659736141/5000000000) ≤ Real.sin (6705/2048) ∧ Real.sin (6705/2048) ≤ (-1319472281/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt125 : ((-2451031331/2500000000) ≤ Real.cos (855/256) ∧ Real.cos (855/256) ≤ (-9804125323/10000000000)) ∧ ((-1969549859/10000000000) ≤ Real.sin (855/256) ∧ Real.sin (855/256) ≤ (-984774929/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt126 : ((-9661966133/10000000000) ≤ Real.cos (871/256) ∧ Real.cos (871/256) ≤ (-2415491533/2500000000)) ∧ ((-1289031657/5000000000) ≤ Real.sin (871/256) ∧ Real.sin (871/256) ≤ (-2578063313/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt127 : ((-4746439487/5000000000) ≤ Real.cos (7089/2048) ∧ Real.cos (7089/2048) ≤ (-9492878973/10000000000)) ∧ ((-196505097/625000000) ≤ Real.sin (7089/2048) ∧ Real.sin (7089/2048) ≤ (-3144081551/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt128 : ((-1859933633/2000000000) ≤ Real.cos (7205/2048) ∧ Real.cos (7205/2048) ≤ (-2324917041/2500000000)) ∧ ((-367643469/1000000000) ≤ Real.sin (7205/2048) ∧ Real.sin (7205/2048) ≤ (-3676434689/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt129 : ((-9088887423/10000000000) ≤ Real.cos (7315/2048) ∧ Real.cos (7315/2048) ≤ (-4544443711/5000000000)) ∧ ((-1042596681/2500000000) ≤ Real.sin (7315/2048) ∧ Real.sin (7315/2048) ≤ (-4170386723/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt130 : ((-110790307/125000000) ≤ Real.cos (1855/512) ∧ Real.cos (1855/512) ≤ (-8863224559/10000000000)) ∧ ((-4630685739/10000000000) ≤ Real.sin (1855/512) ∧ Real.sin (1855/512) ≤ (-2315342869/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt131 : ((-2156043091/2500000000) ≤ Real.cos (7521/2048) ∧ Real.cos (7521/2048) ≤ (-8624172363/10000000000)) ∧ ((-5061980941/10000000000) ≤ Real.sin (7521/2048) ∧ Real.sin (7521/2048) ≤ (-253099047/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp132 : (3024819/16777216) ≤ (((24:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 24 (by norm_num) (69/128) 69 128 (3024819/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp133 : (((24:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1550433/8388608) :=
  rpow_hi 24 (by norm_num) (17/32) 68 128 (1550433/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt134 : ((-8377505829/10000000000) ≤ Real.cos (7617/2048) ∧ Real.cos (7617/2048) ≤ (-2094376457/2500000000)) ∧ ((-5460530753/10000000000) ≤ Real.sin (7617/2048) ∧ Real.sin (7617/2048) ≤ (-85320793/156250000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp135 : (2958983/16777216) ≤ (((25:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 25 (by norm_num) (69/128) 69 128 (2958983/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp136 : (((25:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (3034343/16777216) :=
  rpow_hi 25 (by norm_num) (17/32) 68 128 (3034343/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt137 : ((-8120991417/10000000000) ≤ Real.cos (3855/1024) ∧ Real.cos (3855/1024) ≤ (-1015123927/1250000000)) ∧ ((-2917597403/5000000000) ≤ Real.sin (3855/1024) ∧ Real.sin (3855/1024) ≤ (-1167038961/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp138 : (362135/2097152) ≤ (((26:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 26 (by norm_num) (69/128) 69 128 (362135/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp139 : (((26:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (2971773/16777216) :=
  rpow_hi 26 (by norm_num) (17/32) 68 128 (2971773/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt140 : ((-7859823887/10000000000) ≤ Real.cos (7799/2048) ∧ Real.cos (7799/2048) ≤ (-3929911943/5000000000)) ∧ ((-6182488859/10000000000) ≤ Real.sin (7799/2048) ∧ Real.sin (7799/2048) ≤ (-3091244429/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp141 : (177421/1048576) ≤ (((27:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 27 (by norm_num) (69/128) 69 128 (177421/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp142 : (((27:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (182049/1048576) :=
  rpow_hi 27 (by norm_num) (17/32) 68 128 (182049/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt143 : ((-379667759/500000000) ≤ Real.cos (7885/2048) ∧ Real.cos (7885/2048) ≤ (-7593355179/10000000000)) ∧ ((-6506992941/10000000000) ≤ Real.sin (7885/2048) ∧ Real.sin (7885/2048) ≤ (-325349647/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp144 : (1391813/8388608) ≤ (((28:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 28 (by norm_num) (69/128) 69 128 (1391813/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp145 : (((28:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (357131/2097152) :=
  rpow_hi 28 (by norm_num) (17/32) 68 128 (357131/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt146 : ((-1464696233/2000000000) ≤ Real.cos (249/64) ∧ Real.cos (249/64) ≤ (-1830870291/2500000000)) ∧ ((-6809304197/10000000000) ≤ Real.sin (249/64) ∧ Real.sin (249/64) ≤ (-1702326049/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp147 : (2731465/16777216) ≤ (((29:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 29 (by norm_num) (69/128) 69 128 (2731465/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp148 : (((29:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (350535/2097152) :=
  rpow_hi 29 (by norm_num) (17/32) 68 128 (350535/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt149 : ((-881063861/1250000000) ≤ Real.cos (8049/2048) ∧ Real.cos (8049/2048) ≤ (-7048510887/10000000000)) ∧ ((-443347063/625000000) ≤ Real.sin (8049/2048) ∧ Real.sin (8049/2048) ≤ (-7093553007/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp150 : (167625/1048576) ≤ (((30:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 30 (by norm_num) (69/128) 69 128 (167625/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp151 : (((30:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1377113/8388608) :=
  rpow_hi 30 (by norm_num) (17/32) 68 128 (1377113/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt152 : ((-3388445753/5000000000) ≤ Real.cos (4063/1024) ∧ Real.cos (4063/1024) ≤ (-1355378301/2000000000)) ∧ ((-114898203/156250000) ≤ Real.sin (4063/1024) ∧ Real.sin (4063/1024) ≤ (-7353484991/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp153 : (1317505/8388608) ≤ (((31:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 31 (by norm_num) (69/128) 69 128 (1317505/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp154 : (((31:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (338333/2097152) :=
  rpow_hi 31 (by norm_num) (17/32) 68 128 (338333/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt155 : ((-6503115279/10000000000) ≤ Real.cos (8201/2048) ∧ Real.cos (8201/2048) ≤ (-3251557639/5000000000)) ∧ ((-3798338179/5000000000) ≤ Real.sin (8201/2048) ∧ Real.sin (8201/2048) ≤ (-7596676357/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp156 : (2590297/16777216) ≤ (((32:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 32 (by norm_num) (69/128) 69 128 (2590297/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp157 : (((32:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (2661395/16777216) :=
  rpow_hi 32 (by norm_num) (17/32) 68 128 (2661395/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt158 : ((-3114130937/5000000000) ≤ Real.cos (4137/1024) ∧ Real.cos (4137/1024) ≤ (-6228261873/10000000000)) ∧ ((-782360237/1000000000) ≤ Real.sin (4137/1024) ∧ Real.sin (4137/1024) ≤ (-7823602369/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp159 : (636921/4194304) ≤ (((33:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 33 (by norm_num) (69/128) 69 128 (636921/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp160 : (((33:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1309121/8388608) :=
  rpow_hi 33 (by norm_num) (17/32) 68 128 (1309121/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt161 : ((-2976672699/5000000000) ≤ Real.cos (8345/2048) ∧ Real.cos (8345/2048) ≤ (-5953345397/10000000000)) ∧ ((-8034779311/10000000000) ≤ Real.sin (8345/2048) ∧ Real.sin (8345/2048) ≤ (-803477931/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp162 : (2507013/16777216) ≤ (((34:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 34 (by norm_num) (69/128) 69 128 (2507013/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp163 : (((34:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1288523/8388608) :=
  rpow_hi 34 (by norm_num) (17/32) 68 128 (1288523/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt164 : ((-1420833327/2500000000) ≤ Real.cos (8413/2048) ∧ Real.cos (8413/2048) ≤ (-5683333307/10000000000)) ∧ ((-822798411/1000000000) ≤ Real.sin (8413/2048) ∧ Real.sin (8413/2048) ≤ (-8227984109/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp165 : (2468143/16777216) ≤ (((35:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 35 (by norm_num) (69/128) 69 128 (2468143/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp166 : (((35:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (39651/262144) :=
  rpow_hi 35 (by norm_num) (17/32) 68 128 (39651/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt167 : ((-5411163053/10000000000) ≤ Real.cos (265/64) ∧ Real.cos (265/64) ≤ (-1352790763/2500000000)) ∧ ((-1681895531/2000000000) ≤ Real.sin (265/64) ∧ Real.sin (265/64) ≤ (-4204738827/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp168 : (2430945/16777216) ≤ (((36:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 36 (by norm_num) (69/128) 69 128 (2430945/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp169 : (((36:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (2499969/16777216) :=
  rpow_hi 36 (by norm_num) (17/32) 68 128 (2499969/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt170 : ((-5141580339/10000000000) ≤ Real.cos (8545/2048) ∧ Real.cos (8545/2048) ≤ (-2570790169/5000000000)) ∧ ((-8576954683/10000000000) ≤ Real.sin (8545/2048) ∧ Real.sin (8545/2048) ≤ (-4288477341/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp171 : (299413/2097152) ≤ (((37:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 37 (by norm_num) (69/128) 69 128 (299413/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp172 : (((37:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (615961/4194304) :=
  rpow_hi 37 (by norm_num) (17/32) 68 128 (615961/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt173 : ((6936882403/10000000000) ≤ Real.cos (1647/2048) ∧ Real.cos (1647/2048) ≤ (1734220601/2500000000)) ∧ ((3601376907/5000000000) ≤ Real.sin (1647/2048) ∧ Real.sin (1647/2048) ≤ (1440550763/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt174 : ((2920621253/10000000000) ≤ Real.cos (1305/1024) ∧ Real.cos (1305/1024) ≤ (1460310627/5000000000)) ∧ ((956399349/1000000000) ≤ Real.sin (1305/1024) ∧ Real.sin (1305/1024) ≤ (9563993491/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt175 : ((-375932503/10000000000) ≤ Real.cos (1647/1024) ∧ Real.cos (1647/1024) ≤ (-187966251/5000000000)) ∧ ((9992931239/10000000000) ≤ Real.sin (1647/1024) ∧ Real.sin (1647/1024) ≤ (249823281/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt176 : ((-2920706459/10000000000) ≤ Real.cos (239/128) ∧ Real.cos (239/128) ≤ (-1460353229/5000000000)) ∧ ((956396747/1000000000) ≤ Real.sin (239/128) ∧ Real.sin (239/128) ≤ (9563967471/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt177 : ((-2431354221/5000000000) ≤ Real.cos (4257/2048) ∧ Real.cos (4257/2048) ≤ (-4862708441/10000000000)) ∧ ((8738081403/10000000000) ≤ Real.sin (4257/2048) ∧ Real.sin (4257/2048) ≤ (2184520351/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt178 : ((-6338555013/10000000000) ≤ Real.cos (4623/2048) ∧ Real.cos (4623/2048) ≤ (-1584638753/2500000000)) ∧ ((61876119/80000000) ≤ Real.sin (4623/2048) ∧ Real.sin (4623/2048) ≤ (1933628719/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt179 : ((-7458442317/10000000000) ≤ Real.cos (4941/2048) ∧ Real.cos (4941/2048) ≤ (-1864610579/2500000000)) ∧ ((166530099/250000000) ≤ Real.sin (4941/2048) ∧ Real.sin (4941/2048) ≤ (6661203961/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt180 : ((-8296721123/10000000000) ≤ Real.cos (5221/2048) ∧ Real.cos (5221/2048) ≤ (-4148360561/5000000000)) ∧ ((348906879/625000000) ≤ Real.sin (5221/2048) ∧ Real.sin (5221/2048) ≤ (1116502013/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt181 : ((-8914750043/10000000000) ≤ Real.cos (5471/2048) ∧ Real.cos (5471/2048) ≤ (-4457375021/5000000000)) ∧ ((4530698807/10000000000) ≤ Real.sin (5471/2048) ∧ Real.sin (5471/2048) ≤ (566337351/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt182 : ((-9359481147/10000000000) ≤ Real.cos (5697/2048) ∧ Real.cos (5697/2048) ≤ (-4679740573/5000000000)) ∧ ((352137937/1000000000) ≤ Real.sin (5697/2048) ∧ Real.sin (5697/2048) ≤ (3521379371/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt183 : ((-9667028579/10000000000) ≤ Real.cos (369/128) ∧ Real.cos (369/128) ≤ (-4833514289/5000000000)) ∧ ((511803027/2000000000) ≤ Real.sin (369/128) ∧ Real.sin (369/128) ≤ (79969223/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt184 : ((-9862525001/10000000000) ≤ Real.cos (3047/1024) ∧ Real.cos (3047/1024) ≤ (-394501/400000)) ∧ ((413113227/2500000000) ≤ Real.sin (3047/1024) ∧ Real.sin (3047/1024) ≤ (1652452909/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt185 : ((-4983980863/5000000000) ≤ Real.cos (3135/1024) ∧ Real.cos (3135/1024) ≤ (-398718469/400000000)) ∧ ((199959221/2500000000) ≤ Real.sin (3135/1024) ∧ Real.sin (3135/1024) ≤ (159967377/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt186 : ((-1) ≤ Real.cos (3217/1024) ∧ Real.cos (3217/1024) ≤ (-9999999999/10000000000)) ∧ ((-8909/1000000000) ≤ Real.sin (3217/1024) ∧ Real.sin (3217/1024) ≤ (-89089/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt187 : ((-9971734951/10000000000) ≤ Real.cos (1647/512) ∧ Real.cos (1647/512) ≤ (-199434699/200000000)) ∧ ((-751333531/10000000000) ≤ Real.sin (1647/512) ∧ Real.sin (1647/512) ≤ (-75133353/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt188 : ((-1978862223/2000000000) ≤ Real.cos (1683/512) ∧ Real.cos (1683/512) ≤ (-4947155557/5000000000)) ∧ ((-1450037093/10000000000) ≤ Real.sin (1683/512) ∧ Real.sin (1683/512) ≤ (-362509273/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt189 : ((-9776282443/10000000000) ≤ Real.cos (1717/512) ∧ Real.cos (1717/512) ≤ (-4888141221/5000000000)) ∧ ((-525850597/2500000000) ≤ Real.sin (1717/512) ∧ Real.sin (1717/512) ≤ (-2103402387/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt190 : ((-4812908639/5000000000) ≤ Real.cos (1749/512) ∧ Real.cos (1749/512) ≤ (-9625817277/10000000000)) ∧ ((-54198309/200000000) ≤ Real.sin (1749/512) ∧ Real.sin (1749/512) ≤ (-2709915449/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt191 : ((-9447408083/10000000000) ≤ Real.cos (3559/1024) ∧ Real.cos (3559/1024) ≤ (-4723704041/5000000000)) ∧ ((-409772813/1250000000) ≤ Real.sin (3559/1024) ∧ Real.sin (3559/1024) ≤ (-3278182503/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt192 : ((-9246678693/10000000000) ≤ Real.cos (3617/1024) ∧ Real.cos (3617/1024) ≤ (-2311669673/2500000000)) ∧ ((-951936617/2500000000) ≤ Real.sin (3617/1024) ∧ Real.sin (3617/1024) ≤ (-3807746467/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt193 : ((-9028924877/10000000000) ≤ Real.cos (459/128) ∧ Real.cos (459/128) ≤ (-2257231219/2500000000)) ∧ ((-2149332197/5000000000) ≤ Real.sin (459/128) ∧ Real.sin (459/128) ≤ (-4298664393/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt194 : ((-2198610943/2500000000) ≤ Real.cos (3725/1024) ∧ Real.cos (3725/1024) ≤ (-8794443771/10000000000)) ∧ ((-4760016677/10000000000) ≤ Real.sin (3725/1024) ∧ Real.sin (3725/1024) ≤ (-1190004169/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt195 : ((-66789841/78125000) ≤ Real.cos (7551/2048) ∧ Real.cos (7551/2048) ≤ (-8549099647/10000000000)) ∧ ((-5187763991/10000000000) ≤ Real.sin (7551/2048) ∧ Real.sin (7551/2048) ≤ (-518776399/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt196 : ((-8293894757/10000000000) ≤ Real.cos (239/64) ∧ Real.cos (239/64) ≤ (-2073473689/2500000000)) ∧ ((-5586708313/10000000000) ≤ Real.sin (239/64) ∧ Real.sin (239/64) ≤ (-698338539/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt197 : ((-8031738763/10000000000) ≤ Real.cos (7741/2048) ∧ Real.cos (7741/2048) ≤ (-4015869381/5000000000)) ∧ ((-5957446807/10000000000) ≤ Real.sin (7741/2048) ∧ Real.sin (7741/2048) ≤ (-2978723403/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt198 : ((-7762266997/10000000000) ≤ Real.cos (7831/2048) ∧ Real.cos (7831/2048) ≤ (-1940566749/2500000000)) ∧ ((-6304538927/10000000000) ≤ Real.sin (7831/2048) ∧ Real.sin (7831/2048) ≤ (-3152269463/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt199 : ((-7490760647/10000000000) ≤ Real.cos (7917/2048) ∧ Real.cos (7917/2048) ≤ (-3745380323/5000000000)) ∧ ((-6624839993/10000000000) ≤ Real.sin (7917/2048) ∧ Real.sin (7917/2048) ≤ (-828104999/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt200 : ((-7212814973/10000000000) ≤ Real.cos (8001/2048) ∧ Real.cos (8001/2048) ≤ (-1803203743/2500000000)) ∧ ((-1385284089/2000000000) ≤ Real.sin (8001/2048) ∧ Real.sin (8001/2048) ≤ (-1731605111/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt201 : ((-1387363647/2000000000) ≤ Real.cos (8081/2048) ∧ Real.cos (8081/2048) ≤ (-3468409117/5000000000)) ∧ ((-1440563123/2000000000) ≤ Real.sin (8081/2048) ∧ Real.sin (8081/2048) ≤ (-3601407807/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt202 : ((-416095507/625000000) ≤ Real.cos (8159/2048) ∧ Real.cos (8159/2048) ≤ (-6657528111/10000000000)) ∧ ((-59693789/80000000) ≤ Real.sin (8159/2048) ∧ Real.sin (8159/2048) ≤ (-932715453/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt203 : ((-6376108227/10000000000) ≤ Real.cos (8235/2048) ∧ Real.cos (8235/2048) ≤ (-3188054113/5000000000)) ∧ ((-770358643/1000000000) ≤ Real.sin (8235/2048) ∧ Real.sin (8235/2048) ≤ (-7703586429/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt204 : ((-762190693/1250000000) ≤ Real.cos (2077/512) ∧ Real.cos (2077/512) ≤ (-6097525543/10000000000)) ∧ ((-1585183677/2000000000) ≤ Real.sin (2077/512) ∧ Real.sin (2077/512) ≤ (-495369899/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt205 : ((-5819141247/10000000000) ≤ Real.cos (8379/2048) ∧ Real.cos (8379/2048) ≤ (-2909570623/5000000000)) ∧ ((-1016562799/1250000000) ≤ Real.sin (8379/2048) ∧ Real.sin (8379/2048) ≤ (-8132502391/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt206 : ((-1108379053/2000000000) ≤ Real.cos (33/8) ∧ Real.cos (33/8) ≤ (-173184227/312500000)) ∧ ((-4161952573/5000000000) ≤ Real.sin (33/8) ∧ Real.sin (33/8) ≤ (-1664781029/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt207 : ((-5270813323/10000000000) ≤ Real.cos (4257/1024) ∧ Real.cos (4257/1024) ≤ (-2635406661/5000000000)) ∧ ((-8498148441/10000000000) ≤ Real.sin (4257/1024) ∧ Real.sin (4257/1024) ≤ (-212453711/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt208 : ((-998851569/2000000000) ≤ Real.cos (2145/512) ∧ Real.cos (2145/512) ≤ (-1248564461/2500000000)) ∧ ((-541472921/625000000) ≤ Real.sin (2145/512) ∧ Real.sin (2145/512) ≤ (-1732713347/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt209 : ((-2362715433/5000000000) ≤ Real.cos (8643/2048) ∧ Real.cos (8643/2048) ≤ (-945086173/2000000000)) ∧ ((-8813075691/10000000000) ≤ Real.sin (8643/2048) ∧ Real.sin (8643/2048) ≤ (-881307569/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp210 : (590279/4194304) ≤ (((38:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 38 (by norm_num) (69/128) 69 128 (590279/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp211 : (((38:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (2429183/16777216) :=
  rpow_hi 38 (by norm_num) (17/32) 68 128 (2429183/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt212 : ((-4456504303/10000000000) ≤ Real.cos (8705/2048) ∧ Real.cos (8705/2048) ≤ (-2228252151/5000000000)) ∧ ((-8952070677/10000000000) ≤ Real.sin (8705/2048) ∧ Real.sin (8705/2048) ≤ (-2238017669/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp213 : (2328285/16777216) ≤ (((39:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 39 (by norm_num) (69/128) 69 128 (2328285/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp214 : (((39:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (598973/4194304) :=
  rpow_hi 39 (by norm_num) (17/32) 68 128 (598973/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp215 : (3815441/16777216) ≤ (((15:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (35/64) 70 128 (3815441/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp216 : (((15:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (974257/4194304) :=
  rpow_hi 15 (by norm_num) (69/128) 69 128 (974257/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (69/128)) (h3 : (183/160) ≤ t) (h4 : t ≤ (147/128)) : ZC σ t := by
  refine ⟨18, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (183/160) ≤ t ∧ t ≤ (147/128) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-59/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11546379/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (831297/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (834751/1048576) := imul_nn (831297/1048576) (834751/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1627/2048) (1727/1048576) (by norm_num) hx2
  have hc2 : (218597801/312500000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7018640673/10000000000) := cos_encl2 _ (1627/2048) (isub (218597801/312500000) (7018640673/10000000000) (imul_nn (17517201/25000000) (1401377981/2000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-734423/625000000) (734423/625000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (7123118453/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1429241753/2000000000) := sin_encl2 _ (1627/2048) (iadd (7123118453/10000000000) (1429241753/2000000000) (imul_nn (713465877/1000000000) (222958389/312500000) pt0.2 hd2.1 (by norm_num)) (imul_px (-11540317/10000000000) (11540317/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4814172857/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (607073017/1250000000) := imul_nn (4814172857/10000000000) (607073017/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (1225564261/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4944855527/10000000000) := imul_nn (1225564261/2500000000) (4944855527/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (14814172857/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1857073017/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1225564261/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4944855527/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (2319859/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1317575/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1323321/1048576) := imul_nn (1317575/1048576) (1323321/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2579/2048) (2873/1048576) (by norm_num) hx3
  have hc3 : (1519478399/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (772782237/2500000000) := cos_encl2 _ (2579/2048) (isub (1519478399/5000000000) (772782237/2500000000) (imul_nn (9578241/31250000) (1532524313/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-13040161/5000000000) (13040161/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9510257249/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9527088873/10000000000) := sin_encl2 _ (2579/2048) (iadd (9510257249/10000000000) (9527088873/10000000000) (imul_nn (2379663799/2500000000) (4759345463/5000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-8397947/10000000000) (8397947/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (840419683/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (862217007/5000000000) := imul_nn (840419683/5000000000) (862217007/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (263004969/500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1062966727/2000000000) := imul_nn (263004969/500000000) (1062966727/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (16495012223/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (331620363/200000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1270294553/1250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (5129844581/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7946425/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1662595/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1669501/1048576) := imul_nn (1662595/1048576) (1669501/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1627/1024) (3453/1048576) (by norm_num) hx4
  have hc4 : (-21362377/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-147772793/10000000000) := cos_encl2 _ (1627/1024) (isub (-21362377/1000000000) (-147772793/10000000000) (imul_py (-45174693/2500000000) (-180697791/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-16462499/5000000000) (16462499/5000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (2499429501/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9998962313/10000000000) := sin_encl2 _ (1627/1024) (iadd (2499429501/2500000000) (9998962313/10000000000) (imul_nn (2499578263/2500000000) (1999673453/2000000000) pt6.2 hd4.1 (by norm_num)) (imul_nx (-74381/1250000000) (74381/1250000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-102283443/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-69991673/10000000000) := imul_px (-102283443/10000000000) (-69991673/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (236767877/500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4787521023/10000000000) := imul_nn (236767877/500000000) (4787521023/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (819636439/500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (16511026477/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3724428491/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3009442037/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7045815/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1930213/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1938459/1048576) := imul_nn (1930213/1048576) (1938459/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1889/1024) (4123/1048576) (by norm_num) hx5
  have hc5 : (-2743026089/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-333412159/1250000000) := cos_encl2 _ (1889/1024) (isub (-2743026089/10000000000) (-333412159/1250000000) (imul_py (-2705172137/10000000000) (-338143903/1250000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-147867/39062500) (147867/39062500) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (300513757/312500000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2409447029/2500000000) := sin_encl2 _ (1889/1024) (iadd (300513757/312500000) (2409447029/2500000000) (imul_nn (9627076959/10000000000) (9627151381/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-2127347/2000000000) (2127347/2000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-1166547037/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-224033393/2000000000) := imul_px (-1166547037/10000000000) (-224033393/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (1009637993/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4098733587/10000000000) := imul_nn (1009637993/2500000000) (4098733587/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (15226181743/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1923857439/1250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1183516621/625000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (4786485943/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3193137/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (268609/131072) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (269759/131072) := imul_nn (268609/131072) (269759/131072) hT hL6 (by norm_num)
  have hd6 := dtrig _ (2103/1024) (575/131072) (by norm_num) hx6
  have hc6 : (-2341238471/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4604727481/10000000000) := cos_encl2 _ (2103/1024) (isub (-2341238471/5000000000) (-4604727481/10000000000) (imul_py (-2321812277/5000000000) (-4643579869/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-9713097/2500000000) (9713097/2500000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (8835996159/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (8876823633/10000000000) := sin_encl2 _ (2103/1024) (iadd (8835996159/10000000000) (8876823633/10000000000) (imul_nn (1771273457/2000000000) (8856452507/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-10185563/5000000000) (10185563/5000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-361503889/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1752796851/10000000000) := imul_px (-361503889/2000000000) (-1752796851/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (672687203/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (137064477/400000000) := imul_nn (672687203/2000000000) (137064477/400000000) hp6 hs6 (by norm_num)
  have hS6 : (6709331149/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (13638062661/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (22299701951/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22572555697/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5877045/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (145831/65536) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (146457/65536) := imul_nn (145831/65536) (146457/65536) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4567/2048) (313/65536) (by norm_num) hx7
  have hc7 : (-308123759/500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1217379499/2000000000) := cos_encl2 _ (4567/2048) (isub (-308123759/500000000) (-1217379499/2000000000) (imul_py (-1224944253/2000000000) (-612465141/1000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-7550783/2000000000) (7550783/2000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (492223751/625000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1983543381/2500000000) := sin_encl2 _ (4567/2048) (iadd (492223751/625000000) (1983543381/2500000000) (imul_nn (7904831691/10000000000) (7904921849/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-1170067/400000000) (1170067/400000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1095890107/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1066117599/5000000000) := imul_px (-1095890107/5000000000) (-1066117599/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (1379404609/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1410956153/5000000000) := imul_nn (1379404609/5000000000) (1410956153/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (2806720521/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (11505827463/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (25058511169/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (25394468003/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (683609/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (347403/1048576) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (623473/262144) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (626063/262144) := imul_nn (623473/262144) (626063/262144) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4881/2048) (1295/262144) (by norm_num) hx8
  have hc8 : (-182352223/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7226056863/10000000000) := cos_encl2 _ (4881/2048) (isub (-182352223/250000000) (-7226056863/10000000000) (imul_py (-3630058593/5000000000) (-7260028597/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-16985867/5000000000) (16985867/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (855109269/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (3456344251/5000000000) := sin_encl2 _ (4881/2048) (iadd (855109269/1250000000) (3456344251/5000000000) (imul_nn (6876739371/10000000000) (6876823283/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-35865219/10000000000) (35865219/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-241659963/1000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-588869751/2500000000) := imul_px (-241659963/1000000000) (-588869751/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (2229920929/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2290238117/10000000000) := imul_nn (2229920929/10000000000) (2290238117/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (4405141227/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (9150348459/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (13644216049/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (692117653/250000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2566217/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5221301/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (2634817/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2645951/1048576) := imul_nn (2634817/1048576) (2645951/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5157/2048) (5567/1048576) (by norm_num) hx9
  have hc9 : (-1629849043/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1617426183/2000000000) := cos_encl2 _ (5157/2048) (isub (-1629849043/2000000000) (-1617426183/2000000000) (imul_py (-1014780659/1250000000) (-4059065429/5000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-30999943/10000000000) (30999943/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (2897915941/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (2941057703/5000000000) := sin_encl2 _ (5157/2048) (iadd (2897915941/5000000000) (2941057703/5000000000) (imul_nn (2919466249/5000000000) (583901479/1000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-5387577/1250000000) (5387577/1250000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2536157501/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2473990063/10000000000) := imul_px (-2536157501/10000000000) (-2473990063/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (1773042953/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1830595437/10000000000) := imul_nn (1773042953/10000000000) (1830595437/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (6274124953/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1669089599/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (29061475051/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (29515301557/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (151533/524288) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4937079/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (1380755/524288) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (1386605/524288) := imul_nn (1380755/524288) (1386605/524288) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5405/2048) (2925/524288) (by norm_num) hx10
  have hc10 : (-8791003797/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8737135117/10000000000) := cos_encl2 _ (5405/2048) (isub (-8791003797/10000000000) (-8737135117/10000000000) (imul_py (-4382068827/5000000000) (-438200063/500000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-26866143/10000000000) (26866143/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (4766618331/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (608060429/1250000000) := sin_encl2 _ (5405/2048) (iadd (4766618331/10000000000) (608060429/1250000000) (imul_nn (4815513409/10000000000) (2407794177/5000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-24447539/5000000000) (24447539/5000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-1293476827/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2525261489/10000000000) := imul_px (-1293476827/5000000000) (-2525261489/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (137767787/1000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (286297071/2000000000) := imul_nn (137767787/1000000000) (286297071/2000000000) hp10 hs10 (by norm_num)
  have hS10 : (3687171299/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (4151096907/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (30439152921/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (967087091/312500000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1151553/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4693321/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (718867/262144) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (721901/262144) := imul_nn (718867/262144) (721901/262144) hT hL11 (by norm_num)
  have hd11 := dtrig _ (1407/512) (1517/262144) (by norm_num) hx11
  have hc11 : (-4628871299/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2303301613/2500000000) := cos_encl2 _ (1407/512) (isub (-4628871299/5000000000) (-2303301613/2500000000) (imul_py (-4617775923/5000000000) (-2308849301/2500000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-693461/312500000) (693461/312500000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (1890573013/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (3888100587/10000000000) := sin_encl2 _ (1407/512) (iadd (1890573013/5000000000) (3888100587/10000000000) (imul_nn (1917295601/5000000000) (3834655411/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-6680647/1250000000) (6680647/1250000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-20232777/78125000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2529500849/10000000000) := imul_px (-20232777/78125000) (-2529500849/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (259529951/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (217534353/2000000000) := imul_nn (259529951/2500000000) (217534353/2000000000) hp11 hs11 (by norm_num)
  have hS11 : (1097375843/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (810798029/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1259090909/400000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (32034458677/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1098787/4194304) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4481311/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (1490085/524288) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1496411/524288) := imul_nn (1490085/524288) (1496411/524288) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5833/2048) (3163/524288) (by norm_num) hx12
  have hc12 : (-4794986199/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2388724263/2500000000) := cos_encl2 _ (5833/2048) (isub (-4794986199/5000000000) (-2388724263/2500000000) (imul_py (-9572521827/10000000000) (-9572347623/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-17450571/10000000000) (17450571/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (2834743481/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1475148547/5000000000) := sin_encl2 _ (5833/2048) (iadd (2834743481/10000000000) (1475148547/5000000000) (imul_nn (2892493967/10000000000) (180784163/625000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-28875243/5000000000) (28875243/5000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2561548281/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2503108183/10000000000) := imul_px (-2561548281/10000000000) (-2503108183/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (742621251/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (39402243/500000000) := imul_nn (742621251/10000000000) (39402243/500000000) hp12 hs12 (by norm_num)
  have hS12 : (-732086219/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-7052097/80000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (4027486747/1250000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (32822503537/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4209539/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4294749/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (1537853/524288) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1544387/524288) := imul_nn (1537853/524288) (1544387/524288) hT hL13 (by norm_num)
  have hd13 := dtrig _ (1505/512) (3267/524288) (by norm_num) hx13
  have hc13 : (-1226112887/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1956738447/2000000000) := cos_encl2 _ (1505/512) (isub (-1226112887/1250000000) (-1956738447/2000000000) (imul_py (-9796392763/10000000000) (-1224525321/1250000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-12510333/10000000000) (12510333/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (194657423/1000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (2068701891/10000000000) := sin_encl2 _ (1505/512) (iadd (194657423/1000000000) (2068701891/10000000000) (imul_nn (2007618571/10000000000) (40153151/200000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-61044341/10000000000) (61044341/10000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-502190313/2000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1227403701/5000000000) := imul_px (-502190313/2000000000) (-1227403701/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (122102799/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (8274387/156250000) := imul_nn (122102799/2500000000) (8274387/156250000) hp13 hs13 (by norm_num)
  have hS13 : (-3975124003/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-3336319527/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (8177076293/2500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (6670412861/2000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (252793/1048576) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2064475/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14 : (3164639/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3178017/1048576) := imul_nn (3164639/1048576) (3178017/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (3097/1024) (6689/1048576) (by norm_num) hx14
  have hc14 : (-621180143/625000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9923764459/10000000000) := cos_encl2 _ (3097/1024) (isub (-621180143/625000000) (-9923764459/10000000000) (imul_py (-993142441/1000000000) (-9931222337/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_px (-3728939/5000000000) (3728939/5000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (552864271/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (1232459977/10000000000) := sin_encl2 _ (3097/1024) (iadd (552864271/5000000000) (1232459977/10000000000) (imul_nn (233816473/2000000000) (584553077/5000000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-63353823/10000000000) (63353823/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-2446004631/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-2392442883/10000000000) := imul_px (-2446004631/10000000000) (-2392442883/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (13328573/500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (75828517/2500000000) := imul_nn (13328573/500000000) (75828517/2500000000) hp14 hs14 (by norm_num)
  have hS14 : (-3210564317/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-572876241/1000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (4121859579/1250000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (33655378373/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3897023/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1990177/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15 : (811861/262144) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (815275/262144) := imul_nn (811861/262144) (815275/262144) hT hL15 (by norm_num)
  have hd15 := dtrig _ (1589/512) (1707/262144) (by norm_num) hx15
  have hc15 : (-1999046087/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-9990060859/10000000000) := cos_encl2 _ (1589/512) (isub (-1999046087/2000000000) (-9990060859/10000000000) (imul_py (-1249093947/1250000000) (-4996269859/5000000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-2478859/10000000000) (2478859/10000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (315600527/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (89149593/2000000000) := sin_encl2 _ (1589/512) (iadd (315600527/10000000000) (89149593/2000000000) (imul_nn (38067021/1000000000) (190339141/5000000000) pt39.2 hd15.1 (by norm_num)) (imul_nx (-65069683/10000000000) (65069683/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-474268859/2000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-464099609/2000000000) := imul_px (-474268859/2000000000) (-464099609/2000000000) hp15 hc15 (by norm_num)
  have hi15 : (36653951/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (105752629/10000000000) := imul_nn (36653951/5000000000) (105752629/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (-8792472929/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-1609852091/2000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (16524092267/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (16880565501/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3763775/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (961549/4194304) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16 : (1662595/524288) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (1669501/524288) := imul_nn (1662595/524288) (1669501/524288) hT hL16 (by norm_num)
  have hd16 := dtrig _ (1627/512) (3453/524288) (by norm_num) hx16
  have hc16 : (-4997924697/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-4995436523/5000000000) := cos_encl2 _ (1627/512) (isub (-4997924697/5000000000) (-4995436523/5000000000) (imul_py (-9993469591/10000000000) (-9993252849/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_nx (-2379803/10000000000) (2379803/10000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-427156277/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-295512961/10000000000) := sin_encl2 _ (1627/512) (iadd (-427156277/10000000000) (-295512961/10000000000) (imul_py (-180669269/5000000000) (-3613307/100000000) pt42.2 hd16.1 (by norm_num)) (imul_nx (-65817739/10000000000) (65817739/10000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-572889983/2500000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-2241337191/10000000000) := imul_px (-572889983/2500000000) (-2241337191/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (-97926067/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-33147463/5000000000) := imul_px (-97926067/10000000000) (-33147463/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (-11084032861/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-5145298823/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (32950258467/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (8423709019/2500000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3642761/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (465537/2097152) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17 : (212361/65536) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (213239/65536) := imul_nn (212361/65536) (213239/65536) hT hL17 (by norm_num)
  have hd17 := dtrig _ (3325/1024) (439/65536) (by norm_num) hx17
  have hc17 : (-1990295263/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-62107177/62500000) := cos_encl2 _ (3325/1024) (isub (-1990295263/2000000000) (-62107177/62500000) (imul_py (-9944423873/10000000000) (-4972100381/5000000000) pt45.1 hd17.1 (by norm_num)) (imul_nx (-3526221/5000000000) (3526221/5000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-1119435653/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-986184427/10000000000) := sin_encl2 _ (3325/1024) (iadd (-1119435653/10000000000) (-986184427/10000000000) (imul_py (-1052821851/10000000000) (-1052798229/10000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-33306901/5000000000) (33306901/5000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-441816371/2000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-2157608053/10000000000) := imul_px (-441816371/2000000000) (-2157608053/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (-49699661/2000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-107062881/5000000000) := imul_px (-49699661/2000000000) (-107062881/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (-3323278679/2500000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-12448205699/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (16350880081/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (16740355157/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (441529/2097152) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1806453/8388608) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18 : (216635/65536) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (217541/65536) := imul_nn (216635/65536) (217541/65536) hT hL18 (by norm_num)
  have hd18 := dtrig _ (53/16) (453/65536) (by norm_num) hx18
  have hc18 : (-2466516157/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-4921158521/5000000000) := cos_encl2 _ (53/16) (isub (-2466516157/2500000000) (-4921158521/5000000000) (imul_py (-9854308543/10000000000) (-9854073127/10000000000) pt48.1 hd18.1 (by norm_num)) (imul_nx (-2351217/2000000000) (2351217/2000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-442220181/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-51019049/312500000) := sin_encl2 _ (53/16) (iadd (-442220181/2500000000) (-51019049/312500000) (imul_py (-850382731/5000000000) (-170072483/1000000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-34057631/5000000000) (34057631/5000000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-16598573/78125000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-207217617/1000000000) := imul_px (-16598573/78125000) (-207217617/1000000000) hp18 hc18 (by norm_num)
  have hi18 : (-380921351/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-85931357/2500000000) := imul_px (-380921351/10000000000) (-85931357/2500000000) hp18 hs18 (by norm_num)
  have hS18 : (-770886603/500000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-14520381869/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (32320838811/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (16568492443/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have e1 := imul_nx (6692988517/10000000000) (451691369/625000000) hM hS18 (by norm_num)
  have e2 := imul_nn (3696695939/1000000000) (38055756081/10000000000) hT hI18 (by norm_num)
  have e3 := icmul (-149387157/39062500) (-1864958553/500000000) (((18:ℕ)):ℝ) (by positivity) hr18 (by norm_num)
  have hPR : (1083367143/2000000000) ≤ PRe 18 σ t ∧ PRe 18 σ t ≤ (319345877/400000000) := iadd (1083367143/2000000000) (319345877/400000000) (iadd (43659947907/10000000000) (9056563597/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-17706301663/10000000000) (-8303843381/5000000000) hT hS18 (by norm_num)
  have f2 := imul_py (-7766480833/5000000000) (-14897886639/10000000000) hM hI18 (by norm_num)
  have f3 := icmul (-3428292159/5000000000) (-773382213/1250000000) (((18:ℕ)):ℝ) (by positivity) hi18 (by norm_num)
  have hPI : (84466067/250000000) ≤ PIm 18 σ t ∧ PIm 18 σ t ≤ (2890929611/5000000000) := isub (84466067/250000000) (2890929611/5000000000) (isub (-175525939/625000000) (-134340637/1250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1083367143/2000000000)^2 ≤ PRe 18 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (84466067/250000000)^2 ≤ PIm 18 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 18 σ t (17/32) (69/128) (147/128) (1806453/8388608) (1083367143/2000000000) (84466067/250000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp18.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx1 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (69/128)) (h3 : (147/128) ≤ t) (h4 : t ≤ (369/320)) : ZC σ t := by
  refine ⟨23, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (147/128) ≤ t ∧ t ≤ (369/320) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-59/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11546379/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (52169/65536) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (52407/65536) := imul_nn (52169/65536) (52407/65536) hT hL2 (by norm_num)
  have hd2 := dtrig _ (817/1024) (119/65536) (by norm_num) hx2
  have hc2 : (1742363231/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (874432683/1250000000) := cos_encl2 _ (817/1024) (isub (1742363231/2500000000) (874432683/1250000000) (imul_nn (3491225719/5000000000) (139649259/200000000) pt51.1 hd2.1 (by norm_num)) (imul_px (-6499257/5000000000) (6499257/5000000000) pt51.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3572942763/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1434250957/2000000000) := sin_encl2 _ (817/1024) (iadd (3572942763/5000000000) (1434250957/2000000000) (imul_nn (3579282127/5000000000) (7158576057/10000000000) pt51.2 hd2.1 (by norm_num)) (imul_px (-1584841/1250000000) (1584841/1250000000) pt51.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4796501689/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1210136291/2500000000) := imul_nn (4796501689/10000000000) (1210136291/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (4917925749/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (620273281/1250000000) := imul_nn (4917925749/10000000000) (620273281/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (14796501689/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3710136291/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4917925749/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (620273281/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (2319859/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (165345/131072) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (166047/131072) := imul_nn (165345/131072) (166047/131072) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2589/2048) (351/131072) (by norm_num) hx3
  have hc3 : (2992993421/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (761016083/2500000000) := cos_encl2 _ (2589/2048) (isub (2992993421/10000000000) (761016083/2500000000) (imul_nn (377315433/1250000000) (3018534289/10000000000) pt52.1 hd3.1 (by norm_num)) (imul_px (-25530043/10000000000) (25530043/10000000000) pt52.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9525425881/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4770813419/5000000000) := sin_encl2 _ (2589/2048) (iadd (9525425881/10000000000) (4770813419/5000000000) (imul_nn (9533509267/10000000000) (2383385863/2500000000) pt52.2 hd3.1 (by norm_num)) (imul_px (-4041693/5000000000) (4041693/5000000000) pt52.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (827708569/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1698178291/10000000000) := imul_nn (827708569/5000000000) (1698178291/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (658561139/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5322943863/10000000000) := imul_nn (658561139/1250000000) (5322943863/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (16451918827/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (3307744691/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (10186414861/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10285130111/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7946425/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1669185/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1676223/1048576) := imul_nn (1669185/1048576) (1676223/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3267/2048) (3519/1048576) (by norm_num) hx4
  have hc4 : (-277710699/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-210609733/10000000000) := cos_encl2 _ (3267/2048) (isub (-277710699/10000000000) (-210609733/10000000000) (imul_py (-30520113/1250000000) (-30519941/1250000000) pt53.1 hd4.1 (by norm_num)) (imul_px (-6709959/2000000000) (6709959/2000000000) pt53.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9996143131/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9997838229/10000000000) := sin_encl2 _ (3267/2048) (iadd (9996143131/10000000000) (9997838229/10000000000) (imul_nn (9996962531/10000000000) (9997018829/10000000000) pt53.2 hd4.1 (by norm_num)) (imul_nx (-4097/50000000) (4097/50000000) pt53.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-132968379/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-49877001/5000000000) := imul_px (-132968379/10000000000) (-49877001/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (4734611611/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (478698281/1000000000) := imul_nn (4734611611/10000000000) (478698281/1000000000) hp4 hs4 (by norm_num)
  have hS4 : (1019934403/625000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (16438969453/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1865128309/1250000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (15072112921/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7045815/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1937997/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1946035/1048576) := imul_nn (1937997/1048576) (1946035/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3793/2048) (4019/1048576) (by norm_num) hx5
  have hc5 : (-703108123/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2738767741/10000000000) := cos_encl2 _ (3793/2048) (isub (-703108123/2500000000) (-2738767741/10000000000) (imul_py (-2775610311/10000000000) (-1387794961/5000000000) pt54.1 hd5.1 (by norm_num)) (imul_px (-36822181/10000000000) (36822181/10000000000) pt54.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2399092773/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4808859237/5000000000) := sin_encl2 _ (3793/2048) (iadd (2399092773/2500000000) (4808859237/5000000000) (imul_nn (9607009499/10000000000) (9607080067/10000000000) pt54.2 hd5.1 (by norm_num)) (imul_nx (-10638407/10000000000) (10638407/10000000000) pt54.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-299016003/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1150181939/10000000000) := imul_px (-299016003/2500000000) (-1150181939/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (2015061837/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2045099211/5000000000) := imul_nn (2015061837/5000000000) (2045099211/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (3780721609/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (7644393757/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (9475575073/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19162311343/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3193137/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (2157679/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2166673/1048576) := imul_nn (2157679/1048576) (2166673/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4223/2048) (4497/1048576) (by norm_num) hx6
  have hc6 : (-2377397511/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4679120009/10000000000) := cos_encl2 _ (4223/2048) (isub (-2377397511/5000000000) (-4679120009/10000000000) (imul_py (-2358489603/5000000000) (-188677433/400000000) pt55.1 hd6.1 (by norm_num)) (imul_px (-4726977/1250000000) (4726977/1250000000) pt55.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (8797291447/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4418915853/5000000000) := sin_encl2 _ (4223/2048) (iadd (8797291447/10000000000) (4418915853/5000000000) (imul_nn (8817521031/10000000000) (4408801061/5000000000) pt55.2 hd6.1 (by norm_num)) (imul_nx (-1264349/625000000) (1264349/625000000) pt55.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1835435511/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-890557243/5000000000) := imul_px (-1835435511/10000000000) (-890557243/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (669740601/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3411560347/10000000000) := imul_nn (669740601/2000000000) (3411560347/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (531498037/400000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3376918257/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (22299853151/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (2257387169/1000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5877045/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (2343187/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2352877/1048576) := imul_nn (2343187/1048576) (2352877/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2293/1024) (4845/1048576) (by norm_num) hx7
  have hc7 : (-1558513577/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-6161466167/10000000000) := cos_encl2 _ (2293/1024) (isub (-1558513577/2500000000) (-6161466167/10000000000) (imul_py (-3098896659/5000000000) (-6197727157/10000000000) pt56.1 hd7.1 (by norm_num)) (imul_px (-3626099/1000000000) (3626099/1000000000) pt56.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (488690021/625000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1969099641/2500000000) := sin_encl2 _ (2293/1024) (iadd (488690021/625000000) (1969099641/2500000000) (imul_nn (7847677563/10000000000) (7847761337/10000000000) pt56.2 hd7.1 (by norm_num)) (imul_nx (-28637227/10000000000) (28637227/10000000000) pt56.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-443447689/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-2158356543/10000000000) := imul_px (-443447689/2000000000) (-2158356543/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1369501707/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1400681871/5000000000) := imul_nn (1369501707/5000000000) (1400681871/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (17297207/15625000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2269863297/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (5007771313/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3171904429/1250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (683609/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (347403/1048576) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (2504113/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2514511/1048576) := imul_nn (2504113/1048576) (2514511/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4901/2048) (5199/1048576) (by norm_num) hx8
  have hc8 : (-7360669599/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3646546579/5000000000) := cos_encl2 _ (4901/2048) (isub (-7360669599/10000000000) (-3646546579/5000000000) (imul_py (-7326926409/10000000000) (-1831709087/2500000000) pt57.1 hd8.1 (by norm_num)) (imul_px (-3374319/1000000000) (3374319/1000000000) pt57.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (1692296311/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (6841924939/10000000000) := sin_encl2 _ (4901/2048) (iadd (1692296311/2500000000) (6841924939/10000000000) (imul_nn (1361102653/2000000000) (3402798459/5000000000) pt57.2 hd8.1 (by norm_num)) (imul_nx (-36328021/10000000000) (36328021/10000000000) pt57.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2438658429/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2377330837/10000000000) := imul_px (-2438658429/10000000000) (-2377330837/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (551638121/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (226679349/1000000000) := imul_nn (551638121/2500000000) (226679349/1000000000) hp8 hs8 (by norm_num)
  have hS8 : (8631554051/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (560749103/625000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (27245409049/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (13821014461/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2566217/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5221301/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (2645521/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2656751/1048576) := imul_nn (2645521/1048576) (2656751/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (2589/1024) (5615/1048576) (by norm_num) hx9
  have hc9 : (-1641701997/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8146753067/10000000000) := cos_encl2 _ (2589/1024) (isub (-1641701997/2000000000) (-8146753067/10000000000) (imul_py (-163553803/200000000) (-4088786451/5000000000) pt58.1 hd9.1 (by norm_num)) (imul_px (-6163967/2000000000) (6163967/2000000000) pt58.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (5711592481/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (5799256121/10000000000) := sin_encl2 _ (2589/1024) (iadd (5711592481/10000000000) (5799256121/10000000000) (imul_nn (5755383041/10000000000) (5755465561/10000000000) pt58.2 hd9.1 (by norm_num)) (imul_nx (-273691/62500000) (273691/62500000) pt58.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-1277300757/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2492229487/10000000000) := imul_px (-1277300757/5000000000) (-2492229487/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (218409087/1250000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (360961697/2000000000) := imul_nn (218409087/1250000000) (360961697/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (6076952537/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (6479756161/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (5798536349/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (29446837407/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (151533/524288) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4937079/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (693207/262144) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (696105/262144) := imul_nn (693207/262144) (696105/262144) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5427/2048) (1449/262144) (by norm_num) hx10
  have hc10 : (-442072859/500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-175782601/200000000) := cos_encl2 _ (5427/2048) (isub (-442072859/500000000) (-175782601/200000000) (imul_py (-176307219/200000000) (-220380657/250000000) pt59.1 hd10.1 (by norm_num)) (imul_px (-2609623/1000000000) (2609623/1000000000) pt59.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (467236731/1000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (4769893187/10000000000) := sin_encl2 _ (5427/2048) (iadd (467236731/1000000000) (4769893187/10000000000) (imul_nn (2360547093/5000000000) (4721166311/10000000000) pt59.2 hd10.1 (by norm_num)) (imul_nx (-12181719/2500000000) (12181719/2500000000) pt59.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-520360143/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-254028939/1000000000) := imul_px (-520360143/2000000000) (-254028939/1000000000) hp10 hc10 (by norm_num)
  have hi10 : (27008737/200000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (280730003/2000000000) := imul_nn (27008737/200000000) (280730003/2000000000) hp10 hs10 (by norm_num)
  have hS10 : (1737575911/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3939466771/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (6068623719/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (15425243711/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1151553/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4693321/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (1443617/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1449695/524288) := imul_nn (1443617/524288) (1449695/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5651/2048) (3039/524288) (by norm_num) hx11
  have hc11 : (-2324914561/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-231406323/250000000) := cos_encl2 _ (5651/2048) (isub (-2324914561/2500000000) (-231406323/250000000) (imul_py (-1855606703/2000000000) (-9277877649/10000000000) pt60.1 hd11.1 (by norm_num)) (imul_px (-21624729/10000000000) (21624729/10000000000) pt60.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (3676854027/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (946118923/2500000000) := sin_encl2 _ (5651/2048) (iadd (3676854027/10000000000) (946118923/2500000000) (imul_nn (1865316761/5000000000) (3730696197/10000000000) pt60.2 hd11.1 (by norm_num)) (imul_nx (-10755899/2000000000) (10755899/2000000000) pt60.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-520304219/2000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2541319327/10000000000) := imul_px (-520304219/2000000000) (-2541319327/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (504743133/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1058683351/10000000000) := imul_nn (504743133/5000000000) (1058683351/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (873630727/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (349536861/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (31352604861/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (31909170773/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1098787/4194304) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4481311/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (2991945/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (3004599/1048576) := imul_nn (2991945/1048576) (3004599/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (183/64) (6327/1048576) (by norm_num) hx12
  have hc12 : (-240530143/250000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-958742373/1000000000) := cos_encl2 _ (183/64) (isub (-240530143/250000000) (-958742373/1000000000) (imul_py (-1920880429/2000000000) (-1920845461/2000000000) pt61.1 hd12.1 (by norm_num)) (imul_px (-672143/400000000) (672143/400000000) pt61.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (2726859879/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (710703633/2500000000) := sin_encl2 _ (183/64) (iadd (2726859879/10000000000) (710703633/2500000000) (imul_nn (2784811857/10000000000) (1392431277/5000000000) pt61.2 hd12.1 (by norm_num)) (imul_nx (-28975989/5000000000) (28975989/5000000000) pt61.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-1284945459/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2511629237/10000000000) := imul_px (-1284945459/5000000000) (-2511629237/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (14287177/200000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (4745847/62500000) := imul_nn (14287177/200000000) (4745847/62500000) hp12 hs12 (by norm_num)
  have hS12 : (-1696260191/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-1113481793/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (32066963711/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (32668506293/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4209539/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4294749/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (3088699/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3101381/1048576) := imul_nn (3088699/1048576) (3101381/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (6045/2048) (6341/1048576) (by norm_num) hx13
  have hc13 : (-9831586573/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1226071687/1250000000) := cos_encl2 _ (6045/2048) (isub (-9831586573/10000000000) (-1226071687/1250000000) (imul_py (-4910084907/5000000000) (-1963998051/2000000000) pt62.1 hd13.1 (by norm_num)) (imul_px (-11416759/10000000000) (11416759/10000000000) pt62.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (365701307/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (973655539/5000000000) := sin_encl2 _ (6045/2048) (iadd (365701307/2000000000) (973655539/5000000000) (imul_nn (943945773/5000000000) (1887926067/10000000000) pt62.2 hd13.1 (by norm_num)) (imul_nx (-59385011/10000000000) (59385011/10000000000) pt62.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-15729739/62500000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2461050311/10000000000) := imul_px (-15729739/62500000) (-2461050311/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (229393529/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (498486299/10000000000) := imul_nn (229393529/5000000000) (498486299/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-4213018431/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-446816513/1250000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (32525750769/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (2072937037/625000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (252793/1048576) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2064475/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14 : (99313/32768) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (99727/32768) := imul_nn (99313/32768) (99727/32768) hT hL14 (by norm_num)
  have hd14 := dtrig _ (1555/512) (207/32768) (by norm_num) hx14
  have hc14 : (-9952054213/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1242334883/1250000000) := cos_encl2 _ (1555/512) (isub (-9952054213/10000000000) (-1242334883/1250000000) (imul_py (-9945465861/10000000000) (-1243158427/1250000000) pt63.1 hd14.1 (by norm_num)) (imul_px (-102943/156250000) (102943/156250000) pt63.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (490042547/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (1105759681/10000000000) := sin_encl2 _ (1555/512) (iadd (490042547/5000000000) (1105759681/10000000000) (imul_nn (521455991/5000000000) (1042932793/10000000000) pt63.2 hd14.1 (by norm_num)) (imul_nx (-7853361/1250000000) (7853361/1250000000) pt63.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-1224623151/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-2396038529/10000000000) := imul_px (-1224623151/5000000000) (-2396038529/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (118140531/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (136066271/5000000000) := imul_nn (118140531/5000000000) (136066271/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-6662264733/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-5970570633/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (32762031831/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (16719562567/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3897023/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1990177/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15 : (1630379/524288) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1637205/524288) := imul_nn (1630379/524288) (1637205/524288) hT hL15 (by norm_num)
  have hd15 := dtrig _ (3191/1024) (3413/524288) (by norm_num) hx15
  have hc15 : (-9998431133/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-249872877/250000000) := cos_encl2 _ (3191/1024) (isub (-9998431133/10000000000) (-249872877/250000000) (imul_py (-1249597377/1250000000) (-9996567197/10000000000) pt64.1 hd15.1 (by norm_num)) (imul_px (-1652117/10000000000) (1652117/10000000000) pt64.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (188707689/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1275467/40000000) := sin_encl2 _ (3191/1024) (iadd (188707689/10000000000) (1275467/40000000) (imul_nn (25378453/1000000000) (253789909/10000000000) pt64.2 hd15.1 (by norm_num)) (imul_nx (-65076841/10000000000) (65076841/10000000000) pt64.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-2372103653/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-2321625587/10000000000) := imul_px (-2372103653/10000000000) (-2321625587/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (10958287/2500000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (75650367/10000000000) := imul_nn (10958287/2500000000) (75650367/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (-4517184193/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-414609811/500000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (32805864979/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (33514775501/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3763775/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (961549/4194304) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16 : (1669185/524288) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (1676223/524288) := imul_nn (1669185/524288) (1676223/524288) hT hL16 (by norm_num)
  have hd16 := dtrig _ (3267/1024) (3519/524288) (by norm_num) hx16
  have hc16 : (-9991353711/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-4992287743/5000000000) := cos_encl2 _ (3267/1024) (isub (-9991353711/10000000000) (-4992287743/5000000000) (imul_py (-9988077091/10000000000) (-4993926053/5000000000) pt65.1 hd16.1 (by norm_num)) (imul_nx (-163831/500000000) (163831/500000000) pt65.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-138803951/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-21056283/500000000) := sin_encl2 _ (3267/1024) (iadd (-138803951/2500000000) (-21056283/500000000) (imul_py (-488176231/10000000000) (-488165233/10000000000) pt65.2 hd16.1 (by norm_num)) (imul_nx (-67039573/10000000000) (67039573/10000000000) pt65.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-572632323/2500000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-1119962203/5000000000) := imul_px (-572632323/2500000000) (-1119962203/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (-6364193/500000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-94474687/10000000000) := imul_px (-6364193/500000000) (-94474687/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (-5662448839/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-5266060313/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (32678581119/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (16710150407/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3642761/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (465537/2097152) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17 : (1705749/524288) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (1712875/524288) := imul_nn (1705749/524288) (1712875/524288) hT hL17 (by norm_num)
  have hd17 := dtrig _ (6677/2048) (3563/524288) (by norm_num) hx17
  have hc17 : (-2484431319/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-4960702819/5000000000) := cos_encl2 _ (6677/2048) (isub (-2484431319/2500000000) (-4960702819/5000000000) (imul_py (-4964840053/5000000000) (-1241181351/1250000000) pt66.1 hd17.1 (by norm_num)) (imul_nx (-804517/1000000000) (804517/1000000000) pt66.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-39103461/312500000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-1116321519/10000000000) := sin_encl2 _ (6677/2048) (iadd (-39103461/312500000) (-1116321519/10000000000) (imul_py (-236765961/2000000000) (-591901233/5000000000) pt66.2 hd17.1 (by norm_num)) (imul_nx (-67480947/10000000000) (67480947/10000000000) pt66.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-1103014663/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-430837983/2000000000) := imul_px (-1103014663/5000000000) (-430837983/2000000000) hp17 hc17 (by norm_num)
  have hi17 : (-277772643/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-3029773/125000000) := imul_px (-277772643/10000000000) (-3029773/125000000) hp17 hs17 (by norm_num)
  have hS17 : (-3382731751/2500000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-12686310541/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (8100202119/2500000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (16588959487/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (441529/2097152) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1806453/8388608) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18 : (1740313/524288) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1747431/524288) := imul_nn (1740313/524288) (1747431/524288) hT hL18 (by norm_num)
  have hd18 := dtrig _ (1703/512) (3559/524288) (by norm_num) hx18
  have hc18 : (-393703773/400000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9817450473/10000000000) := cos_encl2 _ (1703/512) (isub (-393703773/400000000) (-9817450473/10000000000) (imul_py (-2457533911/2500000000) (-4914954577/5000000000) pt67.1 hd18.1 (by norm_num)) (imul_nx (-12458681/10000000000) (12458681/10000000000) pt67.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-475514661/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-442139361/2500000000) := sin_encl2 _ (1703/512) (iadd (-475514661/2500000000) (-442139361/2500000000) (imul_py (-458832297/2500000000) (-18352869/100000000) pt67.2 hd18.1 (by norm_num)) (imul_nx (-4170591/625000000) (4170591/625000000) pt67.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-2119563109/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-2066940827/10000000000) := imul_px (-2119563109/10000000000) (-2066940827/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (-409600681/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-74469509/2000000000) := imul_px (-409600681/10000000000) (-74469509/2000000000) hp18 hs18 (by norm_num)
  have hS18 : (-15650490113/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-1844156421/1250000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (6398241559/2000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (32805571429/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3430769/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (219413/1048576) := rpow_mid 19 (by norm_num) rp69 rp70 h1 h2
  have hx19 : (3545299/1048576) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (3560237/1048576) := imul_nn (3545299/1048576) (3560237/1048576) hT hL19 (by norm_num)
  have hd19 := dtrig _ (6939/2048) (7469/1048576) (by norm_num) hx19
  have hc19 : (-2428722309/2500000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9679868847/10000000000) := cos_encl2 _ (6939/2048) (isub (-2428722309/2500000000) (-9679868847/10000000000) (imul_py (-303046939/312500000) (-1939451207/2000000000) pt68.1 hd19.1 (by norm_num)) (imul_nx (-4346797/2500000000) (4346797/2500000000) pt68.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-2510069721/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2371857307/10000000000) := sin_encl2 _ (6939/2048) (iadd (-2510069721/10000000000) (-2371857307/10000000000) (imul_py (-2440994477/10000000000) (-2440932551/10000000000) pt68.2 hd19.1 (by norm_num)) (imul_nx (-17268811/2500000000) (17268811/2500000000) pt68.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-127051651/625000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-197943413/1000000000) := imul_px (-127051651/625000000) (-197943413/1000000000) hp19 hc19 (by norm_num)
  have hi19 : (-32826777/625000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-485020549/10000000000) := imul_px (-32826777/625000000) (-485020549/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-17683316529/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-8366342749/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (31465979363/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (202003443/62500000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3337207/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3416237/16777216) := rpow_mid 20 (by norm_num) rp72 rp73 h1 h2
  have hx20 : (1803591/524288) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (1811129/524288) := imul_nn (1803591/524288) (1811129/524288) hT hL20 (by norm_num)
  have hd20 := dtrig _ (1765/512) (3769/524288) (by norm_num) hx20
  have hc20 : (-9558080087/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-9514566453/10000000000) := cos_encl2 _ (1765/512) (isub (-9558080087/10000000000) (-9514566453/10000000000) (imul_py (-9536446479/10000000000) (-9536200061/10000000000) pt71.1 hd20.1 (by norm_num)) (imul_nx (-2704201/1250000000) (2704201/1250000000) pt71.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-3077905767/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-58814337/200000000) := sin_encl2 _ (1765/512) (iadd (-3077905767/10000000000) (-58814337/200000000) (imul_py (-3009350189/10000000000) (-752318107/2500000000) pt71.2 hd20.1 (by norm_num)) (imul_nx (-34277789/5000000000) (34277789/5000000000) pt71.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-1946250609/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-473142829/2500000000) := imul_px (-1946250609/10000000000) (-473142829/2500000000) hp20 hc20 (by norm_num)
  have hi20 : (-626734231/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-584946921/10000000000) := imul_px (-626734231/10000000000) (-584946921/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-9814783569/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-9312628407/5000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (7709811283/2500000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (31735603959/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3250579/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3328827/16777216) := rpow_mid 21 (by norm_num) rp75 rp76 h1 h2
  have hx21 : (916487/262144) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (920313/262144) := imul_nn (916487/262144) (920313/262144) hT hL21 (by norm_num)
  have hd21 := dtrig _ (7175/2048) (1913/262144) (by norm_num) hx21
  have hc21 : (-375134177/400000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-1865288323/2000000000) := cos_encl2 _ (7175/2048) (isub (-375134177/400000000) (-1865288323/2000000000) (imul_py (-1870504507/2000000000) (-1870454701/2000000000) pt74.1 hd21.1 (by norm_num)) (imul_nx (-2583189/1000000000) (2583189/1000000000) pt74.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-451008713/1250000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-867868771/2500000000) := sin_encl2 _ (7175/2048) (iadd (-451008713/1250000000) (-867868771/2500000000) (imul_py (-1769909761/5000000000) (-1769862633/5000000000) pt74.2 hd21.1 (by norm_num)) (imul_nx (-34125091/5000000000) (34125091/5000000000) pt74.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-1860792603/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-1806994393/10000000000) := imul_px (-1860792603/10000000000) (-1806994393/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-357944961/5000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-672596931/10000000000) := imul_px (-357944961/5000000000) (-672596931/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-21490359741/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-20432251207/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (3012335521/1000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (7765751757/2500000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3170077/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3247567/16777216) := rpow_mid 22 (by norm_num) rp78 rp79 h1 h2
  have hx22 : (3722307/1048576) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (3737533/1048576) := imul_nn (3722307/1048576) (3737533/1048576) hT hL22 (by norm_num)
  have hd22 := dtrig _ (7285/2048) (7613/1048576) (by norm_num) hx22
  have hc22 : (-143411067/156250000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-2279862531/2500000000) := cos_encl2 _ (7285/2048) (isub (-143411067/156250000) (-2279862531/2500000000) (imul_py (-9148999773/10000000000) (-9148758639/10000000000) pt77.1 hd22.1 (by norm_num)) (imul_nx (-5861703/2000000000) (5861703/2000000000) pt77.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-16412923/40000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-1985137487/5000000000) := sin_encl2 _ (7285/2048) (iadd (-16412923/40000000) (-1985137487/5000000000) (imul_py (-201840303/500000000) (-252293729/625000000) pt77.2 hd22.1 (by norm_num)) (imul_nx (-6642469/1000000000) (6642469/1000000000) pt77.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-888322923/5000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-1723132079/10000000000) := imul_px (-888322923/5000000000) (-1723132079/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-397131347/5000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-750188671/10000000000) := imul_px (-397131347/5000000000) (-750188671/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-23267005587/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-11077691643/5000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (7332273129/2500000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (30312818357/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (1547509/8388608) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (3171775/16777216) := rpow_mid 23 (by norm_num) rp81 rp82 h1 h2
  have hx23 : (3775837/1048576) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (3791523/1048576) := imul_nn (3775837/1048576) (3791523/1048576) hT hL23 (by norm_num)
  have hd23 := dtrig _ (3695/1024) (7843/1048576) (by norm_num) hx23
  have hc23 : (-8963764747/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-4448096267/5000000000) := cos_encl2 _ (3695/1024) (isub (-8963764747/10000000000) (-4448096267/5000000000) (imul_py (-8930103541/10000000000) (-446492687/500000000) pt80.1 hd23.1 (by norm_num)) (imul_nx (-16830603/5000000000) (16830603/5000000000) pt80.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-1141788847/2500000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-886688217/2000000000) := sin_encl2 _ (3695/1024) (iadd (-1141788847/2500000000) (-886688217/2000000000) (imul_py (-4500361181/10000000000) (-1125058823/2500000000) pt80.2 hd23.1 (by norm_num)) (imul_nx (-66794207/10000000000) (66794207/10000000000) pt80.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-847311167/5000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-1641146899/10000000000) := imul_px (-847311167/5000000000) (-1641146899/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-431716123/5000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-817869899/10000000000) := imul_px (-431716123/5000000000) (-817869899/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (-24961627921/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-4759306037/2000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (2846566027/1000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (14747474229/5000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have e1 := imul_nx (2742178283/2500000000) (731297693/625000000) hM hS23 (by norm_num)
  have e2 := imul_nn (8172757929/2500000000) (34011362441/10000000000) hT hI23 (by norm_num)
  have e3 := icmul (-19488156841/5000000000) (-37746378677/10000000000) (((23:ℕ)):ℝ) (by positivity) hr23 (by norm_num)
  have hPR : (2341715583/5000000000) ≤ PRe 23 σ t ∧ PRe 23 σ t ≤ (1991436713/2500000000) := iadd (2341715583/5000000000) (1991436713/2500000000) (iadd (2728734053/625000000) (45712125529/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-28783877197/10000000000) (-13664413817/5000000000) hT hS23 (by norm_num)
  have f2 := imul_py (-1382575709/1000000000) (-328022257/250000000) hM hI23 (by norm_num)
  have f3 := icmul (-9929470829/5000000000) (-18811007677/10000000000) (((23:ℕ)):ℝ) (by positivity) hi23 (by norm_num)
  have hPI : (78700519/250000000) ≤ PIm 23 σ t ∧ PIm 23 σ t ≤ (3177935557/5000000000) := isub (78700519/250000000) (3177935557/5000000000) (isub (-15662986917/10000000000) (-843941909/625000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (2341715583/5000000000)^2 ≤ PRe 23 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (78700519/250000000)^2 ≤ PIm 23 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 23 σ t (17/32) (69/128) (369/320) (3171775/16777216) (2341715583/5000000000) (78700519/250000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp23.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx2 (σ t : ℝ) (h1 : (69/128) ≤ σ) (h2 : σ ≤ (35/64)) (h3 : (183/160) ≤ t) (h4 : t ≤ (147/128)) : ZC σ t := by
  refine ⟨13, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (183/160) ≤ t ∧ t ≤ (147/128) := ⟨h3, h4⟩
  have hM : (-59/128) ≤ σ - 1 ∧ σ - 1 ≤ (-29/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (721649/1048576) := rpow_mid 2 (by norm_num) rp83 rp84 h1 h2
  have hx2 : (831297/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (834751/1048576) := imul_nn (831297/1048576) (834751/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1627/2048) (1727/1048576) (by norm_num) hx2
  have hc2 : (218597801/312500000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7018640673/10000000000) := cos_encl2 _ (1627/2048) (isub (218597801/312500000) (7018640673/10000000000) (imul_nn (17517201/25000000) (1401377981/2000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-734423/625000000) (734423/625000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (7123118453/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1429241753/2000000000) := sin_encl2 _ (1627/2048) (iadd (7123118453/10000000000) (1429241753/2000000000) (imul_nn (713465877/1000000000) (222958389/312500000) pt0.2 hd2.1 (by norm_num)) (imul_px (-11540317/10000000000) (11540317/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4788173591/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4830355667/10000000000) := imul_nn (4788173591/10000000000) (4830355667/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (4875782073/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4918150339/10000000000) := imul_nn (4875782073/10000000000) (4918150339/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (14788173591/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14830355667/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4875782073/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4918150339/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9279441/16777216) := rpow_mid 3 (by norm_num) rp85 rp86 h1 h2
  have hx3 : (1317575/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1323321/1048576) := imul_nn (1317575/1048576) (1323321/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2579/2048) (2873/1048576) (by norm_num) hx3
  have hc3 : (1519478399/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (772782237/2500000000) := cos_encl2 _ (2579/2048) (isub (1519478399/5000000000) (772782237/2500000000) (imul_nn (9578241/31250000) (1532524313/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-13040161/5000000000) (13040161/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9510257249/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9527088873/10000000000) := sin_encl2 _ (2579/2048) (iadd (9510257249/10000000000) (9527088873/10000000000) (imul_nn (2379663799/2500000000) (4759345463/5000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-8397947/10000000000) (8397947/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1666474743/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1709696573/10000000000) := imul_nn (1666474743/10000000000) (1709696573/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2607573019/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5269411749/10000000000) := imul_nn (2607573019/5000000000) (5269411749/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (8227324167/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (206750653/125000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (10090928111/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1273445261/1250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3973215/8388608) := rpow_mid 4 (by norm_num) rp87 rp88 h1 h2
  have hx4 : (1662595/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1669501/1048576) := imul_nn (1662595/1048576) (1669501/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1627/1024) (3453/1048576) (by norm_num) hx4
  have hc4 : (-21362377/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-147772793/10000000000) := cos_encl2 _ (1627/1024) (isub (-21362377/1000000000) (-147772793/10000000000) (imul_py (-45174693/2500000000) (-180697791/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-16462499/5000000000) (16462499/5000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (2499429501/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9998962313/10000000000) := sin_encl2 _ (1627/1024) (iadd (2499429501/2500000000) (9998962313/10000000000) (imul_nn (2499578263/2500000000) (1999673453/2000000000) pt6.2 hd4.1 (by norm_num)) (imul_nx (-74381/1250000000) (74381/1250000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-101181647/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-69237721/10000000000) := imul_px (-101181647/10000000000) (-69237721/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4684348203/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (118398747/250000000) := imul_nn (4684348203/10000000000) (118398747/250000000) hp4 hs4 (by norm_num)
  have hS4 : (16353466687/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (16470814519/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (7387638157/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (466359749/312500000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1761455/4194304) := rpow_mid 5 (by norm_num) rp89 rp90 h1 h2
  have hx5 : (1930213/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1938459/1048576) := imul_nn (1930213/1048576) (1938459/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1889/1024) (4123/1048576) (by norm_num) hx5
  have hc5 : (-2743026089/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-333412159/1250000000) := cos_encl2 _ (1889/1024) (isub (-2743026089/10000000000) (-333412159/1250000000) (imul_py (-2705172137/10000000000) (-338143903/1250000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-147867/39062500) (147867/39062500) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (300513757/312500000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2409447029/2500000000) := sin_encl2 _ (1889/1024) (iadd (300513757/312500000) (2409447029/2500000000) (imul_nn (9627076959/10000000000) (9627151381/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-2127347/2000000000) (2127347/2000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-1151971107/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-138271299/1250000000) := imul_px (-1151971107/10000000000) (-138271299/1250000000) hp5 hc5 (by norm_num)
  have hi5 : (797617991/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4047520177/10000000000) := imul_nn (797617991/2000000000) (4047520177/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (760074779/500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (15364644127/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (18763366269/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (3794206429/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6386279/16777216) := rpow_mid 6 (by norm_num) rp91 rp92 h1 h2
  have hx6 : (268609/131072) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (269759/131072) := imul_nn (268609/131072) (269759/131072) hT hL6 (by norm_num)
  have hd6 := dtrig _ (2103/1024) (575/131072) (by norm_num) hx6
  have hc6 : (-2341238471/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4604727481/10000000000) := cos_encl2 _ (2103/1024) (isub (-2341238471/5000000000) (-4604727481/10000000000) (imul_py (-2321812277/5000000000) (-4643579869/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-9713097/2500000000) (9713097/2500000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (8835996159/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (8876823633/10000000000) := sin_encl2 _ (2103/1024) (iadd (8835996159/10000000000) (8876823633/10000000000) (imul_nn (1771273457/2000000000) (8856452507/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-10185563/5000000000) (10185563/5000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-222799213/1250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-345686387/2000000000) := imul_px (-222799213/1250000000) (-345686387/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (1658341129/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (675795941/2000000000) := imul_nn (1658341129/5000000000) (675795941/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (3354775469/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (426131631/312500000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (22080048527/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (447000237/200000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2938525/8388608) := rpow_mid 7 (by norm_num) rp93 rp94 h1 h2
  have hx7 : (145831/65536) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (146457/65536) := imul_nn (145831/65536) (146457/65536) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4567/2048) (313/65536) (by norm_num) hx7
  have hc7 : (-308123759/500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1217379499/2000000000) := cos_encl2 _ (4567/2048) (isub (-308123759/500000000) (-1217379499/2000000000) (imul_py (-1224944253/2000000000) (-612465141/1000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-7550783/2000000000) (7550783/2000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (492223751/625000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1983543381/2500000000) := sin_encl2 _ (4567/2048) (iadd (492223751/625000000) (1983543381/2500000000) (imul_nn (7904831691/10000000000) (7904921849/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-1170067/400000000) (1170067/400000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-2158711837/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-262508179/1250000000) := imul_px (-2158711837/10000000000) (-262508179/1250000000) hp7 hc7 (by norm_num)
  have hi7 : (1358593057/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2779336841/10000000000) := imul_nn (1358593057/5000000000) (2779336841/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (11260390039/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (288403669/250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (24797234641/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (25129348691/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5468877/16777216) := rpow_mid 8 (by norm_num) rp95 rp96 h1 h2
  have hx8 : (623473/262144) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (626063/262144) := imul_nn (623473/262144) (626063/262144) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4881/2048) (1295/262144) (by norm_num) hx8
  have hc8 : (-182352223/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7226056863/10000000000) := cos_encl2 _ (4881/2048) (isub (-182352223/250000000) (-7226056863/10000000000) (imul_py (-3630058593/5000000000) (-7260028597/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-16985867/5000000000) (16985867/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (855109269/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (3456344251/5000000000) := sin_encl2 _ (4881/2048) (iadd (855109269/1250000000) (3456344251/5000000000) (imul_nn (6876739371/10000000000) (6876823283/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-35865219/10000000000) (35865219/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2377657601/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2317521697/10000000000) := imul_px (-2377657601/10000000000) (-2317521697/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (87759477/400000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2253332327/10000000000) := imul_nn (87759477/400000000) (2253332327/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (4441366219/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (9218625063/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (13495610783/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (13691340509/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5045083/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5132439/16777216) := rpow_mid 9 (by norm_num) rp97 rp98 h1 h2
  have hx9 : (2634817/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2645951/1048576) := imul_nn (2634817/1048576) (2645951/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5157/2048) (5567/1048576) (by norm_num) hx9
  have hc9 : (-1629849043/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1617426183/2000000000) := cos_encl2 _ (5157/2048) (isub (-1629849043/2000000000) (-1617426183/2000000000) (imul_py (-1014780659/1250000000) (-4059065429/5000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-30999943/10000000000) (30999943/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (2897915941/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (2941057703/5000000000) := sin_encl2 _ (5157/2048) (iadd (2897915941/5000000000) (2941057703/5000000000) (imul_nn (2919466249/5000000000) (583901479/1000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-5387577/1250000000) (5387577/1250000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2492994307/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2431884211/10000000000) := imul_px (-2492994307/10000000000) (-2431884211/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (217858351/1250000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (224930037/1250000000) := imul_nn (217858351/1250000000) (224930037/1250000000) hp9 hs9 (by norm_num)
  have hS9 : (6389738131/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1696685213/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (14367044187/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (14591060657/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2381303/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4849061/16777216) := rpow_mid 10 (by norm_num) rp99 rp100 h1 h2
  have hx10 : (1380755/524288) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (1386605/524288) := imul_nn (1380755/524288) (1386605/524288) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5405/2048) (2925/524288) (by norm_num) hx10
  have hc10 : (-8791003797/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8737135117/10000000000) := cos_encl2 _ (5405/2048) (isub (-8791003797/10000000000) (-8737135117/10000000000) (imul_py (-4382068827/5000000000) (-438200063/500000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-26866143/10000000000) (26866143/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (4766618331/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (608060429/1250000000) := sin_encl2 _ (5405/2048) (iadd (4766618331/10000000000) (608060429/1250000000) (imul_nn (4815513409/10000000000) (2407794177/5000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-24447539/5000000000) (24447539/5000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2540833573/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2480240591/10000000000) := imul_px (-2540833573/10000000000) (-2480240591/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1353116337/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (281192981/2000000000) := imul_nn (1353116337/10000000000) (281192981/2000000000) hp10 hs10 (by norm_num)
  have hS10 : (1924452279/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (4306500261/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (30087204711/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (30588086219/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1130181/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4606217/16777216) := rpow_mid 11 (by norm_num) rp101 rp102 h1 h2
  have hx11 : (718867/262144) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (721901/262144) := imul_nn (718867/262144) (721901/262144) hT hL11 (by norm_num)
  have hd11 := dtrig _ (1407/512) (1517/262144) (by norm_num) hx11
  have hc11 : (-4628871299/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2303301613/2500000000) := cos_encl2 _ (1407/512) (isub (-4628871299/5000000000) (-2303301613/2500000000) (imul_py (-4617775923/5000000000) (-2308849301/2500000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-693461/312500000) (693461/312500000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (1890573013/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (3888100587/10000000000) := sin_encl2 _ (1407/512) (iadd (1890573013/5000000000) (3888100587/10000000000) (imul_nn (1917295601/5000000000) (3834655411/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-6680647/1250000000) (6680647/1250000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-63543277/250000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1241277561/5000000000) := imul_px (-63543277/250000000) (-1241277561/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (1018853043/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1067485513/10000000000) := imul_nn (1018853043/10000000000) (1067485513/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (653586739/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1823945139/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (15553028877/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (7913892933/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2155323/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4395153/16777216) := rpow_mid 12 (by norm_num) rp103 rp104 h1 h2
  have hx12 : (1490085/524288) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1496411/524288) := imul_nn (1490085/524288) (1496411/524288) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5833/2048) (3163/524288) (by norm_num) hx12
  have hc12 : (-4794986199/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2388724263/2500000000) := cos_encl2 _ (5833/2048) (isub (-4794986199/5000000000) (-2388724263/2500000000) (imul_py (-9572521827/10000000000) (-9572347623/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-17450571/10000000000) (17450571/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (2834743481/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1475148547/5000000000) := sin_encl2 _ (5833/2048) (iadd (2834743481/10000000000) (1475148547/5000000000) (imul_nn (2892493967/10000000000) (180784163/625000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-28875243/5000000000) (28875243/5000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-1256149887/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2454982921/10000000000) := imul_px (-1256149887/5000000000) (-2454982921/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (145668693/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (386446927/5000000000) := imul_nn (145668693/2000000000) (386446927/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-150640787/1250000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-315518891/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (31834401219/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (16214232793/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4126025/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (526193/2097152) := rpow_mid 13 (by norm_num) rp105 rp106 h1 h2
  have hx13 : (1537853/524288) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1544387/524288) := imul_nn (1537853/524288) (1544387/524288) hT hL13 (by norm_num)
  have hd13 := dtrig _ (1505/512) (3267/524288) (by norm_num) hx13
  have hc13 : (-1226112887/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1956738447/2000000000) := cos_encl2 _ (1505/512) (isub (-1226112887/1250000000) (-1956738447/2000000000) (imul_py (-9796392763/10000000000) (-1224525321/1250000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-12510333/10000000000) (12510333/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (194657423/1000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (2068701891/10000000000) := sin_encl2 _ (1505/512) (iadd (194657423/1000000000) (2068701891/10000000000) (imul_nn (2007618571/10000000000) (40153151/200000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-61044341/10000000000) (61044341/10000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-492227187/2000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-7519081/31250000) := imul_px (-492227187/2000000000) (-7519081/31250000) hp13 hc13 (by norm_num)
  have hi13 : (95744299/2000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (51905463/1000000000) := imul_nn (95744299/2000000000) (51905463/1000000000) hp13 hs13 (by norm_num)
  have hS13 : (-3666262231/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1518571851/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (16156561357/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (4118440027/1250000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_nx (1376205739/10000000000) (422479437/2500000000) hM hS13 (by norm_num)
  have e2 := imul_nn (4619766763/1250000000) (37838167749/10000000000) hT hI13 (by norm_num)
  have e3 := icmul (-6398953431/2000000000) (-97748053/31250000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (396223293/625000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (8248708537/10000000000) := iadd (396223293/625000000) (8248708537/10000000000) (iadd (38334339843/10000000000) (39528085497/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-4210473031/10000000000) (-3473733109/10000000000) hT hS13 (by norm_num)
  have f2 := imul_py (-37966869/25000000) (-14641883729/10000000000) hM hI13 (by norm_num)
  have f3 := icmul (1244675887/2000000000) (674771019/1000000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (920925127/2500000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (343102191/625000000) := isub (920925127/2500000000) (343102191/625000000) (isub (5215705349/5000000000) (11713014491/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (396223293/625000000)^2 ≤ PRe 13 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (920925127/2500000000)^2 ≤ PIm 13 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 13 σ t (69/128) (35/64) (147/128) (526193/2097152) (396223293/625000000) (920925127/2500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx3 (σ t : ℝ) (h1 : (69/128) ≤ σ) (h2 : σ ≤ (35/64)) (h3 : (147/128) ≤ t) (h4 : t ≤ (369/320)) : ZC σ t := by
  refine ⟨14, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (147/128) ≤ t ∧ t ≤ (369/320) := ⟨h3, h4⟩
  have hM : (-59/128) ≤ σ - 1 ∧ σ - 1 ≤ (-29/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (721649/1048576) := rpow_mid 2 (by norm_num) rp83 rp84 h1 h2
  have hx2 : (52169/65536) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (52407/65536) := imul_nn (52169/65536) (52407/65536) hT hL2 (by norm_num)
  have hd2 := dtrig _ (817/1024) (119/65536) (by norm_num) hx2
  have hc2 : (1742363231/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (874432683/1250000000) := cos_encl2 _ (817/1024) (isub (1742363231/2500000000) (874432683/1250000000) (imul_nn (3491225719/5000000000) (139649259/200000000) pt51.1 hd2.1 (by norm_num)) (imul_px (-6499257/5000000000) (6499257/5000000000) pt51.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3572942763/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1434250957/2000000000) := sin_encl2 _ (817/1024) (iadd (3572942763/5000000000) (1434250957/2000000000) (imul_nn (3579282127/5000000000) (7158576057/10000000000) pt51.2 hd2.1 (by norm_num)) (imul_px (-1584841/1250000000) (1584841/1250000000) pt51.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4770597857/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (962880663/2000000000) := imul_nn (4770597857/10000000000) (962880663/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (4891366159/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4935387463/10000000000) := imul_nn (4891366159/10000000000) (4935387463/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (14770597857/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (2962880663/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4891366159/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4935387463/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9279441/16777216) := rpow_mid 3 (by norm_num) rp85 rp86 h1 h2
  have hx3 : (165345/131072) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (166047/131072) := imul_nn (165345/131072) (166047/131072) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2589/2048) (351/131072) (by norm_num) hx3
  have hc3 : (2992993421/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (761016083/2500000000) := cos_encl2 _ (2589/2048) (isub (2992993421/10000000000) (761016083/2500000000) (imul_nn (377315433/1250000000) (3018534289/10000000000) pt52.1 hd3.1 (by norm_num)) (imul_px (-25530043/10000000000) (25530043/10000000000) pt52.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9525425881/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4770813419/5000000000) := sin_encl2 _ (2589/2048) (iadd (9525425881/10000000000) (4770813419/5000000000) (imul_nn (9533509267/10000000000) (2383385863/2500000000) pt52.2 hd3.1 (by norm_num)) (imul_px (-4041693/5000000000) (4041693/5000000000) pt52.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (65650791/400000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (841832619/5000000000) := imul_nn (65650791/400000000) (841832619/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (522346407/1000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1055490533/2000000000) := imul_nn (522346407/1000000000) (1055490533/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (1025741727/625000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16498068553/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (10114830229/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (159575627/156250000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3973215/8388608) := rpow_mid 4 (by norm_num) rp87 rp88 h1 h2
  have hx4 : (1669185/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1676223/1048576) := imul_nn (1669185/1048576) (1676223/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3267/2048) (3519/1048576) (by norm_num) hx4
  have hc4 : (-277710699/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-210609733/10000000000) := cos_encl2 _ (3267/2048) (isub (-277710699/10000000000) (-210609733/10000000000) (imul_py (-30520113/1250000000) (-30519941/1250000000) pt53.1 hd4.1 (by norm_num)) (imul_px (-6709959/2000000000) (6709959/2000000000) pt53.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9996143131/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9997838229/10000000000) := sin_encl2 _ (3267/2048) (iadd (9996143131/10000000000) (9997838229/10000000000) (imul_nn (9996962531/10000000000) (9997018829/10000000000) pt53.2 hd4.1 (by norm_num)) (imul_nx (-4097/50000000) (4097/50000000) pt53.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-26307209/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-98679451/10000000000) := imul_px (-26307209/2000000000) (-98679451/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4683610309/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (591927183/1250000000) := imul_nn (4683610309/10000000000) (591927183/1250000000) hp4 hs4 (by norm_num)
  have hS4 : (16280331587/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (8199694551/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (7399220269/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1868532199/1250000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1761455/4194304) := rpow_mid 5 (by norm_num) rp89 rp90 h1 h2
  have hx5 : (1937997/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1946035/1048576) := imul_nn (1937997/1048576) (1946035/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3793/2048) (4019/1048576) (by norm_num) hx5
  have hc5 : (-703108123/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2738767741/10000000000) := cos_encl2 _ (3793/2048) (isub (-703108123/2500000000) (-2738767741/10000000000) (imul_py (-2775610311/10000000000) (-1387794961/5000000000) pt54.1 hd5.1 (by norm_num)) (imul_px (-36822181/10000000000) (36822181/10000000000) pt54.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2399092773/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4808859237/5000000000) := sin_encl2 _ (3793/2048) (iadd (2399092773/2500000000) (4808859237/5000000000) (imul_nn (9607009499/10000000000) (9607080067/10000000000) pt54.2 hd5.1 (by norm_num)) (imul_nx (-10638407/10000000000) (10638407/10000000000) pt54.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-118111927/1000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1135810327/10000000000) := imul_px (-118111927/1000000000) (-1135810327/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (497470871/1250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2019545829/5000000000) := imul_nn (497470871/1250000000) (2019545829/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (15099212317/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (610543151/400000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (9389103753/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (75949397/40000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6386279/16777216) := rpow_mid 6 (by norm_num) rp91 rp92 h1 h2
  have hx6 : (2157679/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2166673/1048576) := imul_nn (2157679/1048576) (2166673/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4223/2048) (4497/1048576) (by norm_num) hx6
  have hc6 : (-2377397511/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4679120009/10000000000) := cos_encl2 _ (4223/2048) (isub (-2377397511/5000000000) (-4679120009/10000000000) (imul_py (-2358489603/5000000000) (-188677433/400000000) pt55.1 hd6.1 (by norm_num)) (imul_px (-4726977/1250000000) (4726977/1250000000) pt55.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (8797291447/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4418915853/5000000000) := sin_encl2 _ (4223/2048) (iadd (8797291447/10000000000) (4418915853/5000000000) (imul_nn (8817521031/10000000000) (4408801061/5000000000) pt55.2 hd6.1 (by norm_num)) (imul_nx (-1264349/625000000) (1264349/625000000) pt55.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-904960859/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1756355937/10000000000) := imul_px (-904960859/5000000000) (-1756355937/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (660430809/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1682068677/5000000000) := imul_nn (660430809/2000000000) (1682068677/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (13289290599/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (6753611419/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (22080361551/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (5587871651/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2938525/8388608) := rpow_mid 7 (by norm_num) rp93 rp94 h1 h2
  have hx7 : (2343187/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2352877/1048576) := imul_nn (2343187/1048576) (2352877/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2293/1024) (4845/1048576) (by norm_num) hx7
  have hc7 : (-1558513577/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-6161466167/10000000000) := cos_encl2 _ (2293/1024) (isub (-1558513577/2500000000) (-6161466167/10000000000) (imul_py (-3098896659/5000000000) (-6197727157/10000000000) pt56.1 hd7.1 (by norm_num)) (imul_px (-3626099/1000000000) (3626099/1000000000) pt56.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (488690021/625000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1969099641/2500000000) := sin_encl2 _ (2293/1024) (iadd (488690021/625000000) (1969099641/2500000000) (imul_nn (7847677563/10000000000) (7847761337/10000000000) pt56.2 hd7.1 (by norm_num)) (imul_nx (-28637227/10000000000) (28637227/10000000000) pt56.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-136486623/625000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-85031707/400000000) := imul_px (-136486623/625000000) (-85031707/400000000) hp7 hc7 (by norm_num)
  have hi7 : (2697679127/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2759098303/10000000000) := imul_nn (2697679127/10000000000) (2759098303/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (11105504631/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (11381430163/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (12389020339/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (25110584907/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5468877/16777216) := rpow_mid 8 (by norm_num) rp95 rp96 h1 h2
  have hx8 : (2504113/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2514511/1048576) := imul_nn (2504113/1048576) (2514511/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4901/2048) (5199/1048576) (by norm_num) hx8
  have hc8 : (-7360669599/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3646546579/5000000000) := cos_encl2 _ (4901/2048) (isub (-7360669599/10000000000) (-3646546579/5000000000) (imul_py (-7326926409/10000000000) (-1831709087/2500000000) pt57.1 hd8.1 (by norm_num)) (imul_px (-3374319/1000000000) (3374319/1000000000) pt57.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (1692296311/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (6841924939/10000000000) := sin_encl2 _ (4901/2048) (iadd (1692296311/2500000000) (6841924939/10000000000) (imul_nn (1361102653/2000000000) (3402798459/5000000000) pt57.2 hd8.1 (by norm_num)) (imul_nx (-36328021/10000000000) (36328021/10000000000) pt57.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-299920117/1250000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2339021399/10000000000) := imul_px (-299920117/1250000000) (-2339021399/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (2170995049/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (446053099/2000000000) := imul_nn (2170995049/10000000000) (446053099/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (1741228739/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (2260602191/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (26949035727/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (13670425201/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5045083/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5132439/16777216) := rpow_mid 9 (by norm_num) rp97 rp98 h1 h2
  have hx9 : (2645521/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2656751/1048576) := imul_nn (2645521/1048576) (2656751/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (2589/1024) (5615/1048576) (by norm_num) hx9
  have hc9 : (-1641701997/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8146753067/10000000000) := cos_encl2 _ (2589/1024) (isub (-1641701997/2000000000) (-8146753067/10000000000) (imul_py (-163553803/200000000) (-4088786451/5000000000) pt58.1 hd9.1 (by norm_num)) (imul_px (-6163967/2000000000) (6163967/2000000000) pt58.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (5711592481/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (5799256121/10000000000) := sin_encl2 _ (2589/1024) (iadd (5711592481/10000000000) (5799256121/10000000000) (imul_nn (5755383041/10000000000) (5755465561/10000000000) pt58.2 hd9.1 (by norm_num)) (imul_nx (-273691/62500000) (273691/62500000) pt58.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2511124419/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2449813211/10000000000) := imul_px (-2511124419/10000000000) (-2449813211/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (343507029/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (354818443/2000000000) := imul_nn (343507029/2000000000) (354818443/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (1548754819/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (6592595553/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (3583321359/1250000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (29114942617/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2381303/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4849061/16777216) := rpow_mid 10 (by norm_num) rp99 rp100 h1 h2
  have hx10 : (693207/262144) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (696105/262144) := imul_nn (693207/262144) (696105/262144) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5427/2048) (1449/262144) (by norm_num) hx10
  have hc10 : (-442072859/500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-175782601/200000000) := cos_encl2 _ (5427/2048) (isub (-442072859/500000000) (-175782601/200000000) (imul_py (-176307219/200000000) (-220380657/250000000) pt59.1 hd10.1 (by norm_num)) (imul_px (-2609623/1000000000) (2609623/1000000000) pt59.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (467236731/1000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (4769893187/10000000000) := sin_encl2 _ (5427/2048) (iadd (467236731/1000000000) (4769893187/10000000000) (imul_nn (2360547093/5000000000) (4721166311/10000000000) pt59.2 hd10.1 (by norm_num)) (imul_nx (-12181719/2500000000) (12181719/2500000000) pt59.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-127770797/500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2495000571/10000000000) := imul_px (-127770797/500000000) (-2495000571/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (53054439/400000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (344656453/2500000000) := imul_nn (53054439/400000000) (344656453/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (454950417/1250000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2048797491/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (29992931847/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (30493568429/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1130181/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4606217/16777216) := rpow_mid 11 (by norm_num) rp101 rp102 h1 h2
  have hx11 : (1443617/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1449695/524288) := imul_nn (1443617/524288) (1449695/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5651/2048) (3039/524288) (by norm_num) hx11
  have hc11 : (-2324914561/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-231406323/250000000) := cos_encl2 _ (5651/2048) (isub (-2324914561/2500000000) (-231406323/250000000) (imul_py (-1855606703/2000000000) (-9277877649/10000000000) pt60.1 hd11.1 (by norm_num)) (imul_px (-21624729/10000000000) (21624729/10000000000) pt60.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (3676854027/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (946118923/2500000000) := sin_encl2 _ (5651/2048) (iadd (3676854027/10000000000) (946118923/2500000000) (imul_nn (1865316761/5000000000) (3730696197/10000000000) pt60.2 hd11.1 (by norm_num)) (imul_nx (-10755899/2000000000) (10755899/2000000000) pt60.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-1276619551/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1247077129/5000000000) := imul_px (-1276619551/5000000000) (-1247077129/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (990750923/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (519517549/5000000000) := imul_nn (990750923/10000000000) (519517549/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (543182117/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (400860181/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3098368277/1000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (31532603527/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2155323/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4395153/16777216) := rpow_mid 12 (by norm_num) rp103 rp104 h1 h2
  have hx12 : (2991945/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (3004599/1048576) := imul_nn (2991945/1048576) (3004599/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (183/64) (6327/1048576) (by norm_num) hx12
  have hc12 : (-240530143/250000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-958742373/1000000000) := cos_encl2 _ (183/64) (isub (-240530143/250000000) (-958742373/1000000000) (imul_py (-1920880429/2000000000) (-1920845461/2000000000) pt61.1 hd12.1 (by norm_num)) (imul_px (-672143/400000000) (672143/400000000) pt61.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (2726859879/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (710703633/2500000000) := sin_encl2 _ (183/64) (iadd (2726859879/10000000000) (710703633/2500000000) (imul_nn (2784811857/10000000000) (1392431277/5000000000) pt61.2 hd12.1 (by norm_num)) (imul_nx (-28975989/5000000000) (28975989/5000000000) pt61.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-504096403/2000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-615835037/2500000000) := imul_px (-504096403/2000000000) (-615835037/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (700624443/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (372368241/5000000000) := imul_nn (700624443/10000000000) (372368241/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-1434117781/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-26871857/312500000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (31684307213/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (32277340009/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4126025/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (526193/2097152) := rpow_mid 13 (by norm_num) rp105 rp106 h1 h2
  have hx13 : (3088699/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3101381/1048576) := imul_nn (3088699/1048576) (3101381/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (6045/2048) (6341/1048576) (by norm_num) hx13
  have hc13 : (-9831586573/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1226071687/1250000000) := cos_encl2 _ (6045/2048) (isub (-9831586573/10000000000) (-1226071687/1250000000) (imul_py (-4910084907/5000000000) (-1963998051/2000000000) pt62.1 hd13.1 (by norm_num)) (imul_px (-11416759/10000000000) (11416759/10000000000) pt62.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (365701307/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (973655539/5000000000) := sin_encl2 _ (6045/2048) (iadd (365701307/2000000000) (973655539/5000000000) (imul_nn (943945773/5000000000) (1887926067/10000000000) pt62.2 hd13.1 (by norm_num)) (imul_nx (-59385011/10000000000) (59385011/10000000000) pt62.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2466827409/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-96488999/400000000) := imul_px (-2466827409/10000000000) (-96488999/400000000) hp13 hc13 (by norm_num)
  have hi13 : (449685077/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (244298329/5000000000) := imul_nn (449685077/10000000000) (244298329/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-390094519/1000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-3272124399/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (3213399229/1000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (32765936667/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3962149/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4044693/16777216) := rpow_mid 14 (by norm_num) rp107 rp108 h1 h2
  have hx14 : (99313/32768) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (99727/32768) := imul_nn (99313/32768) (99727/32768) hT hL14 (by norm_num)
  have hd14 := dtrig _ (1555/512) (207/32768) (by norm_num) hx14
  have hc14 : (-9952054213/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1242334883/1250000000) := cos_encl2 _ (1555/512) (isub (-9952054213/10000000000) (-1242334883/1250000000) (imul_py (-9945465861/10000000000) (-1243158427/1250000000) pt63.1 hd14.1 (by norm_num)) (imul_px (-102943/156250000) (102943/156250000) pt63.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (490042547/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (1105759681/10000000000) := sin_encl2 _ (1555/512) (iadd (490042547/5000000000) (1105759681/10000000000) (imul_nn (521455991/5000000000) (1042932793/10000000000) pt63.2 hd14.1 (by norm_num)) (imul_nx (-7853361/1250000000) (7853361/1250000000) pt63.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-1199633003/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-586785783/2500000000) := imul_px (-1199633003/5000000000) (-586785783/2500000000) hp14 hc14 (by norm_num)
  have hi14 : (23145933/1000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (266579297/10000000000) := imul_nn (23145933/1000000000) (266579297/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-1575052799/2500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-5619267531/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (1618272581/500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (8258128991/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_nx (2546230599/10000000000) (2904003599/10000000000) hM hS14 (by norm_num)
  have e2 := imul_nn (4646212293/1250000000) (38090619971/10000000000) hT hI14 (by norm_num)
  have e3 := icmul (-8397431021/2500000000) (-4107500481/1250000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (6126204859/10000000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (4067309861/5000000000) := iadd (6126204859/10000000000) (4067309861/5000000000) (iadd (39715928943/10000000000) (4099462357/1000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-1816232759/2500000000) (-1290675511/2000000000) hT hS14 (by norm_num)
  have f2 := imul_py (-951620333/625000000) (-2933119053/2000000000) hM hI14 (by norm_num)
  have f3 := icmul (162021531/500000000) (1866055079/5000000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (3668554071/10000000000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (5532117153/10000000000) := isub (3668554071/10000000000) (5532117153/10000000000) (isub (7400664229/10000000000) (8772547773/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6126204859/10000000000)^2 ≤ PRe 14 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3668554071/10000000000)^2 ≤ PIm 14 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 14 σ t (69/128) (35/64) (369/320) (4044693/16777216) (6126204859/10000000000) (3668554071/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx4 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (69/128)) (h3 : (369/320) ≤ t) (h4 : t ≤ (741/640)) : ZC σ t := by
  refine ⟨37, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (369/320) ≤ t ∧ t ≤ (741/640) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-59/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11546379/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (837841/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (841519/1048576) := imul_nn (837841/1048576) (841519/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (205/256) (1839/1048576) (by norm_num) hx2
  have hc2 : (1737214833/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (871756401/1250000000) := cos_encl2 _ (205/256) (isub (1737214833/2500000000) (871756401/1250000000) (imul_nn (1740362479/2500000000) (435091289/625000000) pt109.1 hd2.1 (by norm_num)) (imul_px (-1573823/1250000000) (1573823/1250000000) pt109.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (179169541/250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (17978027/25000000) := sin_encl2 _ (205/256) (iadd (179169541/250000000) (17978027/25000000) (imul_nn (7178990699/10000000000) (7179001741/10000000000) pt109.2 hd2.1 (by norm_num)) (imul_px (-12209059/10000000000) (12209059/10000000000) pt109.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1195582203/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4825730229/10000000000) := imul_nn (1195582203/2500000000) (4825730229/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (4932306827/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2487997457/5000000000) := imul_nn (4932306827/10000000000) (2487997457/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3695582203/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14825730229/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4932306827/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2487997457/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (2319859/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1328375/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1334025/1048576) := imul_nn (1328375/1048576) (1334025/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (325/256) (2825/1048576) (by norm_num) hx3
  have hc3 : (588309351/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2993013353/10000000000) := cos_encl2 _ (325/256) (isub (588309351/2000000000) (2993013353/10000000000) (imul_nn (2967274669/10000000000) (2967285439/10000000000) pt110.1 hd3.1 (by norm_num)) (imul_px (-12863957/5000000000) (12863957/5000000000) pt110.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9541589779/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (597350809/625000000) := sin_encl2 _ (325/256) (iadd (9541589779/10000000000) (597350809/625000000) (imul_nn (298424501/312500000) (9549618691/10000000000) pt110.2 hd3.1 (by norm_num)) (imul_px (-7994253/10000000000) (7994253/10000000000) pt110.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (406740529/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (834849357/5000000000) := imul_nn (406740529/2500000000) (834849357/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (5277429323/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5331861959/10000000000) := imul_nn (5277429323/10000000000) (5331861959/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (1025580683/625000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16495428943/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (204194723/200000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10307856873/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7946425/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (838111/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (841761/524288) := imul_nn (838111/524288) (841761/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3281/2048) (1825/524288) (by norm_num) hx4
  have hc4 : (-21705361/625000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-55539931/2000000000) := cos_encl2 _ (3281/2048) (isub (-21705361/625000000) (-55539931/2000000000) (imul_py (-312493663/10000000000) (-39061471/1250000000) pt111.1 hd4.1 (by norm_num)) (imul_px (-34792113/10000000000) (34792113/10000000000) pt111.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4996983937/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2499050989/2500000000) := sin_encl2 _ (3281/2048) (iadd (4996983937/5000000000) (2499050989/2500000000) (imul_nn (9995055637/10000000000) (9995116193/10000000000) pt111.2 hd4.1 (by norm_num)) (imul_nx (-1087763/10000000000) (1087763/10000000000) pt111.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-166281051/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-13153073/1000000000) := imul_px (-166281051/10000000000) (-13153073/1000000000) hp4 hc4 (by norm_num)
  have hi4 : (2366790657/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4786200317/10000000000) := imul_nn (2366790657/5000000000) (4786200317/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (16243009877/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (16363898213/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1867914683/1250000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1509405719/1000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7045815/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (973017/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (977191/524288) := imul_nn (973017/524288) (977191/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3809/2048) (2087/524288) (by norm_num) hx5
  have hc5 : (-2888734967/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2812402759/10000000000) := cos_encl2 _ (3809/2048) (isub (-2888734967/10000000000) (-2812402759/10000000000) (imul_py (-712645039/2500000000) (-285055757/1000000000) pt112.1 hd5.1 (by norm_num)) (imul_px (-38154811/10000000000) (38154811/10000000000) pt112.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9573679583/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9596449773/10000000000) := sin_encl2 _ (3809/2048) (iadd (9573679583/10000000000) (9596449773/10000000000) (imul_nn (9585026707/10000000000) (9585102649/10000000000) pt112.2 hd5.1 (by norm_num)) (imul_nx (-2836781/2500000000) (2836781/2500000000) pt112.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-1228513731/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-147638243/1250000000) := imul_px (-1228513731/10000000000) (-147638243/1250000000) hp5 hc5 (by norm_num)
  have hi5 : (4020594073/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1020288331/2500000000) := imul_nn (4020594073/10000000000) (1020288331/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (7507248073/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (15182792269/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (18963911537/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9587605257/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3193137/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (1083233/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1087647/524288) := imul_nn (1083233/524288) (1087647/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (265/128) (2207/524288) (by norm_num) hx6
  have hc6 : (-2413480303/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-950602929/2000000000) := cos_encl2 _ (265/128) (isub (-2413480303/5000000000) (-950602929/2000000000) (imul_py (-2395004423/5000000000) (-957993281/2000000000) pt113.1 hd6.1 (by norm_num)) (imul_px (-461897/125000000) (461897/125000000) pt113.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4378951387/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (2199576953/2500000000) := sin_encl2 _ (265/128) (iadd (4378951387/5000000000) (2199576953/2500000000) (imul_nn (1755613281/2000000000) (8778144181/10000000000) pt113.2 hd6.1 (by norm_num)) (imul_nx (-20163631/10000000000) (20163631/10000000000) pt113.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1863292711/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1809242597/10000000000) := imul_px (-1863292711/10000000000) (-1809242597/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (833427411/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (169815171/500000000) := imul_nn (833427411/2500000000) (169815171/500000000) hp6 hs6 (by norm_num)
  have hS6 : (2630240687/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1671693709/1250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (22297621181/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (11285756967/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5877045/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (588219/262144) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (590661/262144) := imul_nn (588219/262144) (590661/262144) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4605/2048) (1221/262144) (by norm_num) hx7
  have hc7 : (-252264617/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-6233980429/10000000000) := cos_encl2 _ (4605/2048) (isub (-252264617/400000000) (-6233980429/10000000000) (imul_py (-195947873/312500000) (-3135131959/5000000000) pt114.1 hd7.1 (by norm_num)) (imul_px (-36283489/10000000000) (36283489/10000000000) pt114.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (7760635269/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (781913099/1000000000) := sin_encl2 _ (4605/2048) (iadd (7760635269/10000000000) (781913099/1000000000) (imul_nn (7789840879/10000000000) (389496269/500000000) pt114.2 hd7.1 (by norm_num)) (imul_nx (-2920561/1000000000) (2920561/1000000000) pt114.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-140190371/625000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-2183758229/10000000000) := imul_px (-140190371/625000000) (-2183758229/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2718544167/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1390497819/5000000000) := imul_nn (2718544167/10000000000) (1390497819/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (10908157499/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (11189791443/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (6254041337/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (6338127393/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (683609/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (347403/1048576) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (1257167/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1262385/524288) := imul_nn (1257167/524288) (1262385/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4921/2048) (2609/524288) (by norm_num) hx8
  have hc8 : (-3713272861/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1471887303/2000000000) := cos_encl2 _ (4921/2048) (isub (-3713272861/5000000000) (-1471887303/2000000000) (imul_py (-924129611/1250000000) (-7392945349/10000000000) pt115.1 hd8.1 (by norm_num)) (imul_px (-16754417/5000000000) (16754417/5000000000) pt115.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (6696848383/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (6770511293/10000000000) := sin_encl2 _ (4921/2048) (iadd (6696848383/10000000000) (6770511293/10000000000) (imul_nn (134672763/200000000) (3366860763/5000000000) pt115.2 hd8.1 (by norm_num)) (imul_nx (-36789767/10000000000) (36789767/10000000000) pt115.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2460483803/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2398956793/10000000000) := imul_px (-2460483803/10000000000) (-2398956793/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (87318913/400000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2243133483/10000000000) := imul_nn (87318913/400000000) (2243133483/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (263989803/312500000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (175816693/200000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (27199138173/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (5519128611/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2566217/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5221301/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (1328375/524288) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1334025/524288) := imul_nn (1328375/524288) (1334025/524288) hT hL9 (by norm_num)
  have hd9 := dtrig _ (325/128) (2825/524288) (by norm_num) hx9
  have hc9 : (-8269580251/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4104193497/5000000000) := cos_encl2 _ (325/128) (isub (-8269580251/10000000000) (-4104193497/5000000000) (imul_py (-329561737/400000000) (-411946191/500000000) pt116.1 hd9.1 (by norm_num)) (imul_px (-15268413/5000000000) (15268413/5000000000) pt116.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (2811406259/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (2855841503/5000000000) := sin_encl2 _ (325/128) (iadd (2811406259/5000000000) (2855841503/5000000000) (imul_nn (2833603313/5000000000) (2833644449/5000000000) pt116.2 hd9.1 (by norm_num)) (imul_nx (-11098527/2500000000) (11098527/2500000000) pt116.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2573607423/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2511084347/10000000000) := imul_px (-2573607423/10000000000) (-2511084347/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (344022681/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (444388631/2500000000) := imul_nn (344022681/2000000000) (444388631/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (5874066273/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (6279750303/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (14459625789/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (29373197579/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (151533/524288) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4937079/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (2784145/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2795631/1048576) := imul_nn (2784145/1048576) (2795631/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5449/2048) (5743/1048576) (by norm_num) hx10
  have hc10 : (-4445452241/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-1105012071/1250000000) := cos_encl2 _ (5449/2048) (isub (-4445452241/5000000000) (-1105012071/1250000000) (imul_py (-8865567011/10000000000) (-8865434039/10000000000) pt117.1 hd10.1 (by norm_num)) (imul_px (-25337471/10000000000) (25337471/10000000000) pt117.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (2288786903/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2337377879/5000000000) := sin_encl2 _ (5449/2048) (iadd (2288786903/5000000000) (2337377879/5000000000) (imul_nn (578266261/1250000000) (1156549869/2500000000) pt117.2 hd10.1 (by norm_num)) (imul_nx (-24278141/5000000000) (24278141/5000000000) pt117.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2616351713/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-638755013/2500000000) := imul_px (-2616351713/10000000000) (-638755013/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (661519519/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (687826827/5000000000) := imul_nn (661519519/5000000000) (687826827/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (5090179/15625000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3724730251/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (3780286327/1250000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (30748851233/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1151553/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4693321/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (362375/131072) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (363897/131072) := imul_nn (362375/131072) (363897/131072) hT hL11 (by norm_num)
  have hd11 := dtrig _ (2837/1024) (761/131072) (by norm_num) hx11
  have hc11 : (-934039901/1000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-185962679/200000000) := cos_encl2 _ (2837/1024) (isub (-934039901/1000000000) (-185962679/200000000) (imul_py (-4659672509/5000000000) (-4659593971/5000000000) pt118.1 hd11.1 (by norm_num)) (imul_px (-2631749/1250000000) (2631749/1250000000) pt118.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (893024377/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (3680374291/10000000000) := sin_encl2 _ (2837/1024) (iadd (893024377/2500000000) (3680374291/10000000000) (imul_nn (3626205339/10000000000) (181313323/500000000) pt118.2 hd11.1 (by norm_num)) (imul_nx (-54107831/10000000000) (54107831/10000000000) pt118.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2612918069/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-319102229/1250000000) := imul_px (-2612918069/10000000000) (-319102229/1250000000) hp11 hc11 (by norm_num)
  have hi11 : (980725193/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (257390409/2500000000) := imul_nn (980725193/10000000000) (257390409/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (644796491/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1171912419/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (31223015809/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (31778412869/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1098787/4194304) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4481311/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (751077/262144) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (754203/262144) := imul_nn (751077/262144) (754203/262144) hT hL12 (by norm_num)
  have hd12 := dtrig _ (735/256) (1563/262144) (by norm_num) hx12
  have hc12 : (-9652309219/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9620273557/10000000000) := cos_encl2 _ (735/256) (isub (-9652309219/10000000000) (-9620273557/10000000000) (imul_py (-1204547129/1250000000) (-602262859/625000000) pt119.1 hd12.1 (by norm_num)) (imul_px (-15932187/10000000000) (15932187/10000000000) pt119.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (1307309581/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1364788993/5000000000) := sin_encl2 _ (735/256) (iadd (1307309581/5000000000) (1364788993/5000000000) (imul_nn (106882993/400000000) (2672122323/10000000000) pt119.2 hd12.1 (by norm_num)) (imul_nx (-57455663/10000000000) (57455663/10000000000) pt119.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2578198879/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2520234947/10000000000) := imul_px (-2578198879/10000000000) (-2520234947/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (684955011/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (182272313/2500000000) := imul_nn (684955011/10000000000) (182272313/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (-483350597/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-42135079/312500000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1595398541/500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (32507502121/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4209539/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4294749/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (775345/262144) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (778575/262144) := imul_nn (775345/262144) (778575/262144) hT hL13 (by norm_num)
  have hd13 := dtrig _ (3035/1024) (1615/262144) (by norm_num) hx13
  have hc13 : (-2463343803/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-983140513/1000000000) := cos_encl2 _ (3035/1024) (isub (-2463343803/2500000000) (-983140513/1000000000) (imul_py (-2460620891/2500000000) (-4921148389/5000000000) pt120.1 hd13.1 (by norm_num)) (imul_px (-85091/78125000) (85091/78125000) pt120.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (1707242769/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (1828550209/10000000000) := sin_encl2 _ (3035/1024) (iadd (1707242769/10000000000) (1828550209/10000000000) (imul_nn (1767879713/10000000000) (353582653/2000000000) pt120.2 hd13.1 (by norm_num)) (imul_nx (-3789809/625000000) (3789809/625000000) pt120.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-315291981/1250000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2466778953/10000000000) := imul_px (-315291981/1250000000) (-2466778953/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (428360999/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (234042531/5000000000) := imul_nn (428360999/10000000000) (234042531/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1113934559/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-3815101481/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (32336331819/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (32975587183/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (252793/1048576) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2064475/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14 : (398865/131072) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (400495/131072) := imul_nn (398865/131072) (400495/131072) hT hL14 (by norm_num)
  have hd14 := dtrig _ (6245/2048) (815/131072) (by norm_num) hx14
  have hc14 : (-9963185231/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9951533621/10000000000) := cos_encl2 _ (6245/2048) (isub (-9963185231/10000000000) (-9951533621/10000000000) (imul_py (-9957455673/10000000000) (-9957263179/10000000000) pt121.1 hd14.1 (by norm_num)) (imul_px (-2864779/5000000000) (2864779/5000000000) pt121.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (17190413/200000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (983368519/10000000000) := sin_encl2 _ (6245/2048) (iadd (17190413/200000000) (983368519/10000000000) (imul_nn (921435677/10000000000) (230363373/2500000000) pt121.2 hd14.1 (by norm_num)) (imul_nx (-61915027/10000000000) (61915027/10000000000) pt121.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-2451985697/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-2399137533/10000000000) := imul_px (-2451985697/10000000000) (-2399137533/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (207215121/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (48402303/2000000000) := imul_nn (207215121/10000000000) (48402303/2000000000) hp14 hs14 (by norm_num)
  have hS14 : (-6907723933/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-3107119507/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (1627177347/500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (16608799349/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3897023/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1990177/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15 : (3274071/1048576) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (3287721/1048576) := imul_nn (3274071/1048576) (3287721/1048576) hT hL15 (by norm_num)
  have hd15 := dtrig _ (801/256) (6825/1048576) (by norm_num) hx15
  have hc15 : (-10000021001/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-2499539441/2500000000) := cos_encl2 _ (801/256) (isub (-10000021001/10000000000) (-2499539441/2500000000) (imul_py (-9999195287/10000000000) (-4999491739/5000000000) pt122.1 hd15.1 (by norm_num)) (imul_px (-412857/5000000000) (412857/5000000000) pt122.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (61774909/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (47985917/2500000000) := sin_encl2 _ (801/256) (iadd (61774909/10000000000) (47985917/2500000000) (imul_nn (15857243/1250000000) (126860633/10000000000) pt122.2 hd15.1 (by norm_num)) (imul_nx (-13016607/2000000000) (13016607/2000000000) pt122.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-474496169/2000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-5805947/25000000) := imul_px (-474496169/2000000000) (-5805947/25000000) hp15 hc15 (by norm_num)
  have hi15 : (14349117/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (11384543/2500000000) := imul_nn (14349117/10000000000) (11384543/2500000000) hp15 hs15 (by norm_num)
  have hS15 : (-4640102389/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-4268308907/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (32557896057/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (3326313687/1000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3763775/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (961549/4194304) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16 : (1676195/524288) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (1683037/524288) := imul_nn (1676195/524288) (1683037/524288) hT hL16 (by norm_num)
  have hd16 := dtrig _ (6561/2048) (3421/524288) (by norm_num) hx16
  have hc16 : (-199696353/200000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-9976516623/10000000000) := cos_encl2 _ (6561/2048) (isub (-199696353/200000000) (-9976516623/10000000000) (imul_py (-9980773373/10000000000) (-99805609/100000000) pt123.1 hd16.1 (by norm_num)) (imul_nx (-4044277/10000000000) (4044277/10000000000) pt123.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-684933687/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-110934121/2000000000) := sin_encl2 _ (6561/2048) (iadd (-684933687/10000000000) (-110934121/2000000000) (imul_py (-77476093/1250000000) (-154948887/2500000000) pt123.2 hd16.1 (by norm_num)) (imul_nx (-65124943/10000000000) (65124943/10000000000) pt123.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-2289030893/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-2238116493/10000000000) := imul_px (-2289030893/10000000000) (-2238116493/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (-157021833/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-24886791/2000000000) := imul_px (-157021833/10000000000) (-24886791/2000000000) hp16 hs16 (by norm_num)
  have hS16 : (-11569235671/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-10774734307/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (2025054639/625000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (6627740583/2000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3642761/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (465537/2097152) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17 : (3425749/1048576) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (3440171/1048576) := imul_nn (3425749/1048576) (3440171/1048576) hT hL17 (by norm_num)
  have hd17 := dtrig _ (6705/2048) (7211/1048576) (by norm_num) hx17
  have hc17 : (-4960820681/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-618953693/625000000) := cos_encl2 _ (6705/2048) (isub (-4960820681/5000000000) (-618953693/625000000) (imul_py (-9912567423/10000000000) (-9912333027/10000000000) pt124.1 hd17.1 (by norm_num)) (imul_nx (-9073939/10000000000) (9073939/10000000000) pt124.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-346910117/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-625636447/5000000000) := sin_encl2 _ (6705/2048) (iadd (-346910117/2500000000) (-625636447/5000000000) (imul_py (-659736141/5000000000) (-32986027/250000000) pt124.2 hd17.1 (by norm_num)) (imul_nx (-34084093/5000000000) (34084093/5000000000) pt124.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-2202458933/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-2150249837/10000000000) := imul_px (-2202458933/10000000000) (-2150249837/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (-154017921/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-271683221/10000000000) := imul_px (-154017921/5000000000) (-271683221/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (-3442923651/2500000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-807811509/625000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (16046419191/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (16433509847/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (441529/2097152) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1806453/8388608) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18 : (3494861/1048576) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (3509299/1048576) := imul_nn (3494861/1048576) (3509299/1048576) hT hL18 (by norm_num)
  have hd18 := dtrig _ (855/256) (7219/1048576) (by norm_num) hx18
  have hc18 : (-4908842419/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-1223791683/1250000000) := cos_encl2 _ (855/256) (isub (-4908842419/5000000000) (-1223791683/1250000000) (imul_py (-2451031331/2500000000) (-4901946489/5000000000) pt125.1 hd18.1 (by norm_num)) (imul_nx (-6779757/5000000000) (6779757/5000000000) pt125.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-407409419/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-951002973/5000000000) := sin_encl2 _ (855/256) (iadd (-407409419/2000000000) (-951002973/5000000000) (imul_py (-1969549859/10000000000) (-984751591/5000000000) pt125.2 hd18.1 (by norm_num)) (imul_nx (-16874309/2500000000) (16874309/2500000000) pt125.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-2114198951/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-2061231681/10000000000) := imul_px (-2114198951/10000000000) (-2061231681/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (-438669901/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-8008869/200000000) := imul_px (-438669901/10000000000) (-8008869/200000000) hp18 hs18 (by norm_num)
  have hS18 : (-3177178711/2000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-599448633/400000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (31654168481/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (8116644061/2500000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3430769/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (219413/1048576) := rpow_mid 19 (by norm_num) rp69 rp70 h1 h2
  have hx19 : (890059/262144) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (893749/262144) := imul_nn (890059/262144) (893749/262144) hT hL19 (by norm_num)
  have hd19 := dtrig _ (871/256) (1845/262144) (by norm_num) hx19
  have hc19 : (-9680110843/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4821791059/5000000000) := cos_encl2 _ (871/256) (isub (-9680110843/10000000000) (-4821791059/5000000000) (imul_py (-9661966133/10000000000) (-2415431707/2500000000) pt126.1 hd19.1 (by norm_num)) (imul_nx (-1814471/1000000000) (1814471/1000000000) pt126.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-2646065357/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2509997417/10000000000) := sin_encl2 _ (871/256) (iadd (-2646065357/10000000000) (-2509997417/10000000000) (imul_py (-1289031657/5000000000) (-128899973/500000000) pt126.2 hd19.1 (by norm_num)) (imul_nx (-68002043/10000000000) (68002043/10000000000) pt126.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-63298409/312500000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-394402773/2000000000) := imul_px (-63298409/312500000) (-394402773/2000000000) hp19 hc19 (by norm_num)
  have hi19 : (-553685321/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-128317197/2500000000) := imul_px (-553685321/10000000000) (-128317197/2500000000) hp19 hs19 (by norm_num)
  have hS19 : (-17911442643/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-1695822969/1000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (777512079/250000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (499270429/156250000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3337207/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3416237/16777216) := rpow_mid 20 (by norm_num) rp72 rp73 h1 h2
  have hx20 : (1811077/524288) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (1818491/524288) := imul_nn (1811077/524288) (1818491/524288) hT hL20 (by norm_num)
  have hd20 := dtrig _ (7089/2048) (3707/524288) (by norm_num) hx20
  have hc20 : (-9515109333/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-9470411327/10000000000) := cos_encl2 _ (7089/2048) (isub (-9515109333/10000000000) (-9470411327/10000000000) (imul_py (-4746439487/5000000000) (-4746320843/5000000000) pt127.1 hd20.1 (by norm_num)) (imul_nx (-22230359/10000000000) (22230359/10000000000) pt127.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-1605600673/5000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-1538441583/5000000000) := sin_encl2 _ (7089/2048) (iadd (-1605600673/5000000000) (-1538441583/5000000000) (imul_py (-196505097/625000000) (-39300037/125000000) pt127.2 hd20.1 (by norm_num)) (imul_nx (-33559897/5000000000) (33559897/5000000000) pt127.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-1937500749/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-941894143/5000000000) := imul_px (-1937500749/10000000000) (-941894143/5000000000) hp20 hc20 (by norm_num)
  have hi20 : (-163469089/2500000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-612032177/10000000000) := imul_px (-163469089/2500000000) (-612032177/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-620279481/312500000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-2355252247/1250000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (7611651701/2500000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (31341275279/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3250579/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3328827/16777216) := rpow_mid 21 (by norm_num) rp75 rp76 h1 h2
  have hx21 : (3681251/1048576) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (3696669/1048576) := imul_nn (3681251/1048576) (3696669/1048576) hT hL21 (by norm_num)
  have hd21 := dtrig _ (7205/2048) (7709/1048576) (by norm_num) hx21
  have hc21 : (-1865339371/2000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-185447763/200000000) := cos_encl2 _ (7205/2048) (isub (-1865339371/2000000000) (-185447763/200000000) (imul_py (-1859933633/2000000000) (-232485421/250000000) pt128.1 hd21.1 (by norm_num)) (imul_nx (-2702869/1000000000) (2702869/1000000000) pt128.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-3744804691/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-901991333/2500000000) := sin_encl2 _ (7205/2048) (iadd (-3744804691/10000000000) (-901991333/2500000000) (imul_py (-367643469/1000000000) (-3676335333/10000000000) pt128.2 hd21.1 (by norm_num)) (imul_nx (-68370001/10000000000) (68370001/10000000000) pt128.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-1850543041/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-449130389/2500000000) := imul_px (-1850543041/10000000000) (-449130389/2500000000) hp21 hc21 (by norm_num)
  have hi21 : (-185754999/2500000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-699041863/10000000000) := imul_px (-185754999/2500000000) (-699041863/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-21699486433/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-5159634883/2500000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (3712948351/1250000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (3830279177/1250000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3170077/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3247567/16777216) := rpow_mid 22 (by norm_num) rp78 rp79 h1 h2
  have hx22 : (934375/262144) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (938265/262144) := imul_nn (934375/262144) (938265/262144) hT hL22 (by norm_num)
  have hd22 := dtrig _ (7315/2048) (1945/262144) (by norm_num) hx22
  have hc22 : (-9119829967/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-1811538941/2000000000) := cos_encl2 _ (7315/2048) (isub (-9119829967/10000000000) (-1811538941/2000000000) (imul_py (-9088887423/10000000000) (-9088637249/10000000000) pt129.1 hd22.1 (by norm_num)) (imul_nx (-1933909/625000000) (1933909/625000000) pt129.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-1059455627/2500000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-1025709037/2500000000) := sin_encl2 _ (7315/2048) (iadd (-1059455627/2500000000) (-1025709037/2500000000) (imul_py (-1042596681/2500000000) (-1042567983/2500000000) pt129.2 hd22.1 (by norm_num)) (imul_nx (-8429473/1250000000) (8429473/1250000000) pt129.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-1765326193/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-1711463311/10000000000) := imul_px (-1765326193/10000000000) (-1711463311/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-820315631/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-775236279/10000000000) := imul_px (-820315631/10000000000) (-775236279/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-11732406313/5000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-22350002843/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (28883271177/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (29866997137/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (1547509/8388608) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (3171775/16777216) := rpow_mid 23 (by norm_num) rp81 rp82 h1 h2
  have hx23 : (236953/65536) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (237927/65536) := imul_nn (236953/65536) (237927/65536) hT hL23 (by norm_num)
  have hd23 := dtrig _ (1855/512) (487/65536) (by norm_num) hx23
  have hc23 : (-4448817663/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-4414284539/5000000000) := cos_encl2 _ (1855/512) (isub (-4448817663/5000000000) (-4414284539/5000000000) (imul_py (-110790307/125000000) (-2215744961/2500000000) pt130.1 hd23.1 (by norm_num)) (imul_nx (-17205383/5000000000) (17205383/5000000000) pt130.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-469654863/1000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-4564694993/10000000000) := sin_encl2 _ (1855/512) (iadd (-469654863/1000000000) (-4564694993/10000000000) (imul_py (-4630685739/10000000000) (-1157639471/2500000000) pt130.2 hd23.1 (by norm_num)) (imul_nx (-65862891/10000000000) (65862891/10000000000) pt130.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-4205301/25000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-1628671897/10000000000) := imul_px (-4205301/25000000) (-1628671897/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-177578873/2000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-168416657/2000000000) := imul_px (-177578873/2000000000) (-168416657/2000000000) hp23 hs23 (by norm_num)
  have hS23 : (-12573466513/5000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-1198933737/500000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (6998844203/2500000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (7256228463/2500000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3024819/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (1550433/8388608) := rpow_mid 24 (by norm_num) rp132 rp133 h1 h2
  have hx24 : (3842709/1048576) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (3858795/1048576) := imul_nn (3842709/1048576) (3858795/1048576) hT hL24 (by norm_num)
  have hd24 := dtrig _ (7521/2048) (8043/1048576) (by norm_num) hx24
  have hc24 : (-2165749949/2500000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (-8585091229/10000000000) := cos_encl2 _ (7521/2048) (isub (-2165749949/2500000000) (-8585091229/10000000000) (imul_py (-2156043091/2500000000) (-8623918661/10000000000) pt131.1 hd24.1 (by norm_num)) (imul_nx (-4853429/1250000000) (4853429/1250000000) pt131.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24 : (-1025626363/2000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (-2497840577/5000000000) := sin_encl2 _ (7521/2048) (iadd (-1025626363/2000000000) (-2497840577/5000000000) (imul_py (-5061980941/10000000000) (-1265458007/2500000000) pt131.2 hd24.1 (by norm_num)) (imul_nx (-33075437/5000000000) (33075437/5000000000) pt131.1 hd24.2 (by norm_num)) (by norm_num))
  have hr24 : (-1601147743/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (-773917051/5000000000) := imul_px (-1601147743/10000000000) (-773917051/5000000000) hp24 hc24 (by norm_num)
  have hi24 : (-59238261/625000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (-900687651/10000000000) := imul_px (-59238261/625000000) (-900687651/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (-26748080769/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (-12763254421/5000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (6761891159/2500000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (28124226201/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (2958983/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (3034343/16777216) := rpow_mid 25 (by norm_num) rp135 rp136 h1 h2
  have hx25 : (3891917/1048576) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (3907891/1048576) := imul_nn (3891917/1048576) (3907891/1048576) hT hL25 (by norm_num)
  have hd25 := dtrig _ (7617/2048) (7987/1048576) (by norm_num) hx25
  have hc25 : (-336763947/400000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (-2083917489/2500000000) := cos_encl2 _ (7617/2048) (isub (-336763947/400000000) (-2083917489/2500000000) (imul_py (-8377505829/10000000000) (-4188631401/5000000000) pt134.1 hd25.1 (by norm_num)) (imul_nx (-20796423/5000000000) (20796423/5000000000) pt134.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25 : (-1381085547/2500000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (-539656091/1000000000) := sin_encl2 _ (7617/2048) (iadd (-1381085547/2500000000) (-539656091/1000000000) (imul_py (-5460530753/10000000000) (-1092074469/2000000000) pt134.2 hd25.1 (by norm_num)) (imul_nx (-12762287/2000000000) (12762287/2000000000) pt134.1 hd25.2 (by norm_num)) (by norm_num))
  have hr25 : (-1522686073/10000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (-1470154863/10000000000) := imul_px (-1522686073/10000000000) (-1470154863/10000000000) hp25 hc25 (by norm_num)
  have hi25 : (-999137703/10000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (-190357351/2000000000) := imul_px (-999137703/10000000000) (-190357351/2000000000) hp25 hs25 (by norm_num)
  have hS25 : (-14135383421/5000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (-5399332741/2000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (26048426933/10000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (13586219723/5000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (362135/2097152) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (2971773/16777216) := rpow_mid 26 (by norm_num) rp138 rp139 h1 h2
  have hx26 : (984873/262144) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (988887/262144) := imul_nn (984873/262144) (988887/262144) hT hL26 (by norm_num)
  have hd26 := dtrig _ (3855/1024) (2007/262144) (by norm_num) hx26
  have hc26 : (-8165666237/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-4038039293/5000000000) := cos_encl2 _ (3855/1024) (isub (-8165666237/10000000000) (-4038039293/5000000000) (imul_py (-8120991417/10000000000) (-4060376703/5000000000) pt137.1 hd26.1 (by norm_num)) (imul_nx (-2233741/500000000) (2233741/500000000) pt137.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26 : (-1474342477/2500000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (-1154569737/2000000000) := sin_encl2 _ (3855/1024) (iadd (-1474342477/2500000000) (-1154569737/2000000000) (imul_py (-2917597403/5000000000) (-5835023787/10000000000) pt137.2 hd26.1 (by norm_num)) (imul_nx (-31087551/5000000000) (31087551/5000000000) pt137.1 hd26.2 (by norm_num)) (by norm_num))
  have hr26 : (-1446396497/10000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-6972863/50000000) := imul_px (-1446396497/10000000000) (-6972863/50000000) hp26 hc26 (by norm_num)
  have hi26 : (-41784393/400000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (-996852187/10000000000) := imul_px (-41784393/400000000) (-996852187/10000000000) hp26 hs26 (by norm_num)
  have hS26 : (-29717163339/10000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (-5678247261/2000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (6250954277/2500000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (26175587259/10000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (177421/1048576) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (182049/1048576) := rpow_mid 27 (by norm_num) rp141 rp142 h1 h2
  have hx27 : (1992425/524288) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (2000663/524288) := imul_nn (1992425/524288) (2000663/524288) hT hL27 (by norm_num)
  have hd27 := dtrig _ (7799/2048) (4119/524288) (by norm_num) hx27
  have hc27 : (-7908395801/10000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-7811009407/10000000000) := cos_encl2 _ (7799/2048) (isub (-7908395801/10000000000) (-7811009407/10000000000) (imul_py (-7859823887/10000000000) (-7859581321/10000000000) pt140.1 hd27.1 (by norm_num)) (imul_nx (-24285957/5000000000) (24285957/5000000000) pt140.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27 : (-780529817/1250000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (-6120548381/10000000000) := sin_encl2 _ (7799/2048) (iadd (-780529817/1250000000) (-6120548381/10000000000) (imul_py (-6182488859/10000000000) (-3091149029/5000000000) pt140.2 hd27.1 (by norm_num)) (imul_nx (-61749677/10000000000) (61749677/10000000000) pt140.1 hd27.2 (by norm_num)) (by norm_num))
  have hr27 : (-1373019741/10000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-10325291/78125000) := imul_px (-1373019741/10000000000) (-10325291/78125000) hp27 hc27 (by norm_num)
  have hi27 : (-1084096319/10000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (-517804057/5000000000) := imul_px (-1084096319/10000000000) (-517804057/5000000000) hp27 hs27 (by norm_num)
  have hS27 : (-777254577/250000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (-29712873553/10000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (23919720789/10000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (5027995829/2000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (1391813/8388608) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (357131/2097152) := rpow_mid 28 (by norm_num) rp144 rp145 h1 h2
  have hx28 : (2014381/524288) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (2022739/524288) := imul_nn (2014381/524288) (2022739/524288) hT hL28 (by norm_num)
  have hd28 := dtrig _ (7885/2048) (4179/524288) (by norm_num) hx28
  have hc28 : (-119456581/156250000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-7541247957/10000000000) := cos_encl2 _ (7885/2048) (isub (-119456581/156250000) (-7541247957/10000000000) (imul_py (-379667759/500000000) (-7593113961/10000000000) pt143.1 hd28.1 (by norm_num)) (imul_nx (-12966501/2500000000) (12966501/2500000000) pt143.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28 : (-1641879533/2500000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (-6446261041/10000000000) := sin_encl2 _ (7885/2048) (iadd (-1641879533/2500000000) (-6446261041/10000000000) (imul_py (-6506992941/10000000000) (-813348279/1250000000) pt143.2 hd28.1 (by norm_num)) (imul_nx (-60525191/10000000000) (60525191/10000000000) pt143.1 hd28.2 (by norm_num)) (by norm_num))
  have hr28 : (-1301930183/10000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-125122153/1000000000) := imul_px (-1301930183/10000000000) (-125122153/1000000000) hp28 hc28 (by norm_num)
  have hi28 : (-1118404541/10000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (-33423267/312500000) := imul_px (-1118404541/10000000000) (-33423267/312500000) hp28 hs28 (by norm_num)
  have hS28 : (-32392113263/10000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (-30964095083/10000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (2850164531/1250000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (24070434601/10000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (2731465/16777216) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (350535/2097152) := rpow_mid 29 (by norm_num) rp147 rp148 h1 h2
  have hx29 : (4071151/1048576) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (4088081/1048576) := imul_nn (4071151/1048576) (4088081/1048576) hT hL29 (by norm_num)
  have hd29 := dtrig _ (249/64) (8465/1048576) (by norm_num) hx29
  have hc29 : (-3689225839/5000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-7268272011/10000000000) := cos_encl2 _ (249/64) (isub (-3689225839/5000000000) (-7268272011/10000000000) (imul_py (-1464696233/2000000000) (-1830810631/2500000000) pt146.1 hd29.1 (by norm_num)) (imul_nx (-54970513/10000000000) (54970513/10000000000) pt146.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29 : (-1373685117/2000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (-6749960923/10000000000) := sin_encl2 _ (249/64) (iadd (-1373685117/2000000000) (-6749960923/10000000000) (imul_py (-6809304197/10000000000) (-6809082311/10000000000) pt146.2 hd29.1 (by norm_num)) (imul_nx (-14780347/2500000000) (14780347/2500000000) pt146.1 hd29.2 (by norm_num)) (by norm_num))
  have hr29 : (-1233294277/10000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-1183332837/10000000000) := imul_px (-1233294277/10000000000) (-1183332837/10000000000) hp29 hc29 (by norm_num)
  have hi29 : (-574022189/5000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (-274736911/2500000000) := imul_px (-574022189/5000000000) (-274736911/2500000000) hp29 hs29 (by norm_num)
  have hS29 : (-1681270377/500000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (-401842849/125000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (2165327187/1000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (22971486957/10000000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (167625/1048576) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (1377113/8388608) := rpow_mid 30 (by norm_num) rp150 rp151 h1 h2
  have hx30 : (4112521/1048576) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (4129655/1048576) := imul_nn (4112521/1048576) (4129655/1048576) hT hL30 (by norm_num)
  have hd30 := dtrig _ (8049/2048) (8567/1048576) (by norm_num) hx30
  have hc30 : (-1776616531/2500000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-6990320403/10000000000) := cos_encl2 _ (8049/2048) (isub (-1776616531/2500000000) (-6990320403/10000000000) (imul_py (-881063861/1250000000) (-7048275639/10000000000) pt149.1 hd30.1 (by norm_num)) (imul_nx (-14488809/2500000000) (14488809/2500000000) pt149.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30 : (-1787785061/2500000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-351786451/500000000) := sin_encl2 _ (8049/2048) (iadd (-1787785061/2500000000) (-351786451/500000000) (imul_py (-443347063/625000000) (-221666133/312500000) pt149.2 hd30.1 (by norm_num)) (imul_nx (-14396809/2500000000) (14396809/2500000000) pt149.1 hd30.2 (by norm_num)) (by norm_num))
  have hr30 : (-291657653/2500000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-1117470223/10000000000) := imul_px (-291657653/2500000000) (-1117470223/10000000000) hp30 hc30 (by norm_num)
  have hi30 : (-293491131/2500000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-1124729229/10000000000) := imul_px (-293491131/2500000000) (-1124729229/10000000000) hp30 hs30 (by norm_num)
  have hS30 : (-4349004769/1250000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-33264898143/10000000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (10239653673/5000000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (682711179/312500000) := SI_step 29 hI29 hi30 (by norm_num)
  have hL31 := logb31
  have hp31 : (1317505/8388608) ≤ (((31:ℕ)):ℝ)^(-σ) ∧ (((31:ℕ)):ℝ)^(-σ) ≤ (338333/2097152) := rpow_mid 31 (by norm_num) rp153 rp154 h1 h2
  have hx31 : (518997/131072) ≤ t * Real.log (((31:ℕ)):ℝ) ∧ t * Real.log (((31:ℕ)):ℝ) ≤ (521131/131072) := imul_nn (518997/131072) (521131/131072) hT hL31 (by norm_num)
  have hd31 := dtrig _ (4063/1024) (1067/131072) (by norm_num) hx31
  have hc31 : (-6836753021/10000000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ≤ (-6716805441/10000000000) := cos_encl2 _ (4063/1024) (isub (-6836753021/10000000000) (-6716805441/10000000000) (imul_py (-3388445753/5000000000) (-1694166739/2500000000) pt152.1 hd31.1 (by norm_num)) (imul_nx (-11972303/2000000000) (11972303/2000000000) pt152.2 hd31.2 (by norm_num)) (by norm_num))
  have hs31 : (-7408652711/10000000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ≤ (-3649036809/5000000000) := sin_encl2 _ (4063/1024) (iadd (-7408652711/10000000000) (-3649036809/5000000000) (imul_py (-114898203/156250000) (-7353241337/10000000000) pt152.2 hd31.1 (by norm_num)) (imul_nx (-55167719/10000000000) (55167719/10000000000) pt152.1 hd31.2 (by norm_num)) (by norm_num))
  have hr31 : (-1102971631/10000000000) ≤ rr 31 σ t ∧ rr 31 σ t ≤ (-1054933637/10000000000) := imul_px (-1102971631/10000000000) (-1054933637/10000000000) hp31 hc31 (by norm_num)
  have hi31 : (-597618031/5000000000) ≤ ii 31 σ t ∧ ii 31 σ t ≤ (-57311347/500000000) := imul_px (-597618031/5000000000) (-57311347/500000000) hp31 hs31 (by norm_num)
  have hS31 : (-35895009783/10000000000) ≤ SR 31 σ t ∧ SR 31 σ t ≤ (-1715991589/500000000) := SR_step 30 hS30 hr31 (by norm_num)
  have hI31 : (4821017821/2500000000) ≤ SI 31 σ t ∧ SI 31 σ t ≤ (5175132697/2500000000) := SI_step 30 hI30 hi31 (by norm_num)
  have hL32 := logb32
  have hp32 : (2590297/16777216) ≤ (((32:ℕ)):ℝ)^(-σ) ∧ (((32:ℕ)):ℝ)^(-σ) ≤ (2661395/16777216) := rpow_mid 32 (by norm_num) rp156 rp157 h1 h2
  have hx32 : (523779/131072) ≤ t * Real.log (((32:ℕ)):ℝ) ∧ t * Real.log (((32:ℕ)):ℝ) ≤ (525949/131072) := imul_nn (523779/131072) (525949/131072) hT hL32 (by norm_num)
  have hd32 := dtrig _ (8201/2048) (1085/131072) (by norm_num) hx32
  have hc32 : (-3282999877/5000000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ≤ (-3220003997/5000000000) := cos_encl2 _ (8201/2048) (isub (-3282999877/5000000000) (-3220003997/5000000000) (imul_py (-6503115279/10000000000) (-6502892469/10000000000) pt155.1 hd32.1 (by norm_num)) (imul_nx (-2515379/400000000) (2515379/400000000) pt155.2 hd32.2 (by norm_num)) (by norm_num))
  have hs32 : (-7650508451/10000000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ≤ (-1885645997/2500000000) := sin_encl2 _ (8201/2048) (iadd (-7650508451/10000000000) (-1885645997/2500000000) (imul_py (-3798338179/5000000000) (-7596416081/10000000000) pt155.2 hd32.1 (by norm_num)) (imul_nx (-53832093/10000000000) (53832093/10000000000) pt155.1 hd32.2 (by norm_num)) (by norm_num))
  have hr32 : (-520787207/5000000000) ≤ rr 32 σ t ∧ rr 32 σ t ≤ (-994296871/10000000000) := imul_px (-520787207/5000000000) (-994296871/10000000000) hp32 hc32 (by norm_num)
  have hi32 : (-1213611659/10000000000) ≤ ii 32 σ t ∧ ii 32 σ t ≤ (-582263847/5000000000) := imul_px (-1213611659/10000000000) (-582263847/5000000000) hp32 hs32 (by norm_num)
  have hS32 : (-36936584197/10000000000) ≤ SR 32 σ t ∧ SR 32 σ t ≤ (-35314128651/10000000000) := SR_step 31 hS31 hr32 (by norm_num)
  have hI32 : (144563677/80000000) ≤ SI 32 σ t ∧ SI 32 σ t ≤ (9768001547/5000000000) := SI_step 31 hI31 hi32 (by norm_num)
  have hL33 := logb33
  have hp33 : (636921/4194304) ≤ (((33:ℕ)):ℝ)^(-σ) ∧ (((33:ℕ)):ℝ)^(-σ) ≤ (1309121/8388608) := rpow_mid 33 (by norm_num) rp159 rp160 h1 h2
  have hx33 : (4227625/1048576) ≤ t * Real.log (((33:ℕ)):ℝ) ∧ t * Real.log (((33:ℕ)):ℝ) ≤ (4244951/1048576) := imul_nn (4227625/1048576) (4244951/1048576) hT hL33 (by norm_num)
  have hd33 := dtrig _ (4137/1024) (8663/1048576) (by norm_num) hx33
  have hc33 : (-3146448989/5000000000) ≤ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ≤ (-1540853303/2500000000) := cos_encl2 _ (4137/1024) (isub (-3146448989/5000000000) (-1540853303/2500000000) (imul_py (-3114130937/5000000000) (-1557012329/2500000000) pt158.1 hd33.1 (by norm_num)) (imul_nx (-8079513/1250000000) (8079513/1250000000) pt158.2 hd33.2 (by norm_num)) (by norm_num))
  have hs33 : (-7875058281/10000000000) ≤ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ≤ (-242871233/312500000) := sin_encl2 _ (4137/1024) (iadd (-7875058281/10000000000) (-242871233/312500000) (imul_py (-782360237/1000000000) (-7823335367/10000000000) pt158.2 hd33.1 (by norm_num)) (imul_nx (-51455911/10000000000) (51455911/10000000000) pt158.1 hd33.2 (by norm_num)) (by norm_num))
  have hr33 : (-196413157/2000000000) ≤ rr 33 σ t ∧ rr 33 σ t ≤ (-233984429/2500000000) := imul_px (-196413157/2000000000) (-233984429/2500000000) hp33 hc33 (by norm_num)
  have hi33 : (-307244187/2500000000) ≤ ii 33 σ t ∧ ii 33 σ t ≤ (-1180189427/10000000000) := imul_px (-307244187/2500000000) (-1180189427/10000000000) hp33 hs33 (by norm_num)
  have hS33 : (-18959324991/5000000000) ≤ SR 33 σ t ∧ SR 33 σ t ≤ (-36250066367/10000000000) := SR_step 32 hS32 hr33 (by norm_num)
  have hI33 : (16841482877/10000000000) ≤ SI 33 σ t ∧ SI 33 σ t ≤ (18355813667/10000000000) := SI_step 32 hI32 hi33 (by norm_num)
  have hL34 := logb34
  have hp34 : (2507013/16777216) ≤ (((34:ℕ)):ℝ)^(-σ) ∧ (((34:ℕ)):ℝ)^(-σ) ≤ (1288523/8388608) := rpow_mid 34 (by norm_num) rp162 rp163 h1 h2
  have hx34 : (1065965/262144) ≤ t * Real.log (((34:ℕ)):ℝ) ∧ t * Real.log (((34:ℕ)):ℝ) ≤ (1070355/262144) := imul_nn (1065965/262144) (1070355/262144) hT hL34 (by norm_num)
  have hd34 := dtrig _ (8345/2048) (2195/262144) (by norm_num) hx34
  have hc34 : (-6020622699/10000000000) ≤ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ≤ (-5885859397/10000000000) := cos_encl2 _ (8345/2048) (isub (-6020622699/10000000000) (-5885859397/10000000000) (imul_py (-2976672699/5000000000) (-2976568349/5000000000) pt161.1 hd34.1 (by norm_num)) (imul_nx (-67277301/10000000000) (67277301/10000000000) pt161.2 hd34.2 (by norm_num)) (by norm_num))
  have hs34 : (-8084628223/10000000000) ≤ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ≤ (-1996162183/2500000000) := sin_encl2 _ (8345/2048) (iadd (-8084628223/10000000000) (-1996162183/2500000000) (imul_py (-8034779311/10000000000) (-2008624411/2500000000) pt161.2 hd34.1 (by norm_num)) (imul_nx (-3115557/625000000) (3115557/625000000) pt161.1 hd34.2 (by norm_num)) (by norm_num))
  have hr34 : (-231197799/2500000000) ≤ rr 34 σ t ∧ rr 34 σ t ≤ (-879521729/10000000000) := imul_px (-231197799/2500000000) (-879521729/10000000000) hp34 hc34 (by norm_num)
  have hi34 : (-620915259/5000000000) ≤ ii 34 σ t ∧ ii 34 σ t ≤ (-59657151/500000000) := imul_px (-620915259/5000000000) (-59657151/500000000) hp34 hs34 (by norm_num)
  have hS34 : (-19421720589/5000000000) ≤ SR 34 σ t ∧ SR 34 σ t ≤ (-290074907/78125000) := SR_step 33 hS33 hr34 (by norm_num)
  have hI34 : (15599652359/10000000000) ≤ SI 34 σ t ∧ SI 34 σ t ≤ (17162670647/10000000000) := SI_step 33 hI33 hi34 (by norm_num)
  have hL35 := logb35
  have hp35 : (2468143/16777216) ≤ (((35:ℕ)):ℝ)^(-σ) ∧ (((35:ℕ)):ℝ)^(-σ) ≤ (39651/262144) := rpow_mid 35 (by norm_num) rp165 rp166 h1 h2
  have hx35 : (2149263/524288) ≤ t * Real.log (((35:ℕ)):ℝ) ∧ t * Real.log (((35:ℕ)):ℝ) ≤ (2158193/524288) := imul_nn (2149263/524288) (2158193/524288) hT hL35 (by norm_num)
  have hd35 := dtrig _ (8413/2048) (4465/524288) (by norm_num) hx35
  have hc35 : (-1150681077/2000000000) ≤ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ≤ (-561305513/1000000000) := cos_encl2 _ (8413/2048) (isub (-1150681077/2000000000) (-561305513/1000000000) (imul_py (-1420833327/2500000000) (-5683127207/10000000000) pt164.1 hd35.1 (by norm_num)) (imul_nx (-70072077/10000000000) (70072077/10000000000) pt164.2 hd35.2 (by norm_num)) (by norm_num))
  have hs35 : (-2069096287/2500000000) ≤ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ≤ (-8179284693/10000000000) := sin_encl2 _ (8413/2048) (iadd (-2069096287/2500000000) (-8179284693/10000000000) (imul_py (-822798411/1000000000) (-8227685731/10000000000) pt164.2 hd35.1 (by norm_num)) (imul_nx (-24200519/5000000000) (24200519/5000000000) pt164.1 hd35.2 (by norm_num)) (by norm_num))
  have hr35 : (-174048063/2000000000) ≤ rr 35 σ t ∧ rr 35 σ t ≤ (-412876091/5000000000) := imul_px (-174048063/2000000000) (-412876091/5000000000) hp35 hc35 (by norm_num)
  have hi35 : (-625928779/5000000000) ≤ ii 35 σ t ∧ ii 35 σ t ≤ (-300819341/2500000000) := imul_px (-625928779/5000000000) (-300819341/2500000000) hp35 hs35 (by norm_num)
  have hS35 : (-39713681493/10000000000) ≤ SR 35 σ t ∧ SR 35 σ t ≤ (-18977670139/5000000000) := SR_step 34 hS34 hr35 (by norm_num)
  have hI35 : (14347794801/10000000000) ≤ SI 35 σ t ∧ SI 35 σ t ≤ (15959393283/10000000000) := SI_step 34 hI34 hi35 (by norm_num)
  have hL36 := logb36
  have hp36 : (2430945/16777216) ≤ (((36:ℕ)):ℝ)^(-σ) ∧ (((36:ℕ)):ℝ)^(-σ) ≤ (2499969/16777216) := rpow_mid 36 (by norm_num) rp168 rp169 h1 h2
  have hx36 : (4332933/1048576) ≤ t * Real.log (((36:ℕ)):ℝ) ∧ t * Real.log (((36:ℕ)):ℝ) ≤ (4350587/1048576) := imul_nn (4332933/1048576) (4350587/1048576) hT hL36 (by norm_num)
  have hd36 := dtrig _ (265/64) (8827/1048576) (by norm_num) hx36
  have hc36 : (-342622171/625000000) ≤ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ≤ (-133504491/250000000) := cos_encl2 _ (265/64) (isub (-342622171/625000000) (-133504491/250000000) (imul_py (-5411163053/10000000000) (-5410971323/10000000000) pt167.1 hd36.1 (by norm_num)) (imul_nx (-70791683/10000000000) (70791683/10000000000) pt167.2 hd36.2 (by norm_num)) (by norm_num))
  have hs36 : (-2113757319/2500000000) ≤ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ≤ (-8363628067/10000000000) := sin_encl2 _ (265/64) (iadd (-2113757319/2500000000) (-8363628067/10000000000) (imul_py (-1681895531/2000000000) (-1051147461/1250000000) pt167.2 hd36.1 (by norm_num)) (imul_nx (-45551621/10000000000) (45551621/10000000000) pt167.1 hd36.2 (by norm_num)) (by norm_num))
  have hr36 : (-816864783/10000000000) ≤ rr 36 σ t ∧ rr 36 σ t ≤ (-773768603/10000000000) := imul_px (-816864783/10000000000) (-773768603/10000000000) hp36 hc36 (by norm_num)
  have hi36 : (-1259881919/10000000000) ≤ ii 36 σ t ∧ ii 36 σ t ≤ (-1211853017/10000000000) := imul_px (-1259881919/10000000000) (-1211853017/10000000000) hp36 hs36 (by norm_num)
  have hS36 : (-10132636569/2500000000) ≤ SR 36 σ t ∧ SR 36 σ t ≤ (-38729108881/10000000000) := SR_step 35 hS35 hr36 (by norm_num)
  have hI36 : (6543956441/5000000000) ≤ SI 36 σ t ∧ SI 36 σ t ≤ (7373770133/5000000000) := SI_step 35 hI35 hi36 (by norm_num)
  have hL37 := logb37
  have hp37 : (299413/2097152) ≤ (((37:ℕ)):ℝ)^(-σ) ∧ (((37:ℕ)):ℝ)^(-σ) ≤ (615961/4194304) := rpow_mid 37 (by norm_num) rp171 rp172 h1 h2
  have hx37 : (2183051/524288) ≤ t * Real.log (((37:ℕ)):ℝ) ∧ t * Real.log (((37:ℕ)):ℝ) ≤ (2191989/524288) := imul_nn (2183051/524288) (2191989/524288) hT hL37 (by norm_num)
  have hd37 := dtrig _ (8545/2048) (4469/524288) (by norm_num) hx37
  have hc37 : (-1303672449/2500000000) ≤ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ≤ (-5068284093/10000000000) := cos_encl2 _ (8545/2048) (isub (-1303672449/2500000000) (-5068284093/10000000000) (imul_py (-5141580339/10000000000) (-102827871/200000000) pt170.1 hd37.1 (by norm_num)) (imul_nx (-73109457/10000000000) (73109457/10000000000) pt170.2 hd37.2 (by norm_num)) (by norm_num))
  have hs37 : (-8620781211/10000000000) ≤ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ≤ (-8532816563/10000000000) := sin_encl2 _ (8545/2048) (iadd (-8620781211/10000000000) (-8532816563/10000000000) (imul_py (-8576954683/10000000000) (-8576643091/10000000000) pt170.2 hd37.1 (by norm_num)) (imul_nx (-1369579/312500000) (1369579/312500000) pt170.1 hd37.2 (by norm_num)) (by norm_num))
  have hr37 : (-382905667/5000000000) ≤ rr 37 σ t ∧ rr 37 σ t ≤ (-28944209/400000000) := imul_px (-382905667/5000000000) (-28944209/400000000) hp37 hc37 (by norm_num)
  have hi37 : (-316504539/2500000000) ≤ ii 37 σ t ∧ ii 37 σ t ≤ (-243648167/2000000000) := imul_px (-316504539/2500000000) (-243648167/2000000000) hp37 hs37 (by norm_num)
  have hS37 : (-4129635761/1000000000) ≤ SR 37 σ t ∧ SR 37 σ t ≤ (-19726357053/5000000000) := SR_step 36 hS36 hr37 (by norm_num)
  have hI37 : (5910947363/5000000000) ≤ SI 37 σ t ∧ SI 37 σ t ≤ (13529299431/10000000000) := SI_step 36 hI36 hi37 (by norm_num)
  have e1 := imul_nx (1136577213/625000000) (1935766763/1000000000) hM hS37 (by norm_num)
  have e2 := imul_nn (2726424471/2000000000) (7832195999/5000000000) hT hI37 (by norm_num)
  have e3 := icmul (-14167509679/5000000000) (-1070935733/400000000) (((37:ℕ)):ℝ) (by positivity) hr37 (by norm_num)
  have hPR : (696467681/2000000000) ≤ PRe 37 σ t ∧ PRe 37 σ t ≤ (8248666303/10000000000) := iadd (696467681/2000000000) (8248666303/10000000000) (iadd (31817357763/10000000000) (8755514907/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-23906719523/5000000000) (-45493910953/10000000000) hT hS37 (by norm_num)
  have f2 := imul_py (-6341859109/10000000000) (-27245773/50000000) hM hI37 (by norm_num)
  have f3 := icmul (-11710667943/2500000000) (-9014982179/2000000000) (((37:ℕ)):ℝ) (by positivity) hi37 (by norm_num)
  have hPI : (2710626449/10000000000) ≤ PIm 37 σ t ∧ PIm 37 σ t ≤ (961327491/1250000000) := isub (2710626449/10000000000) (961327491/1250000000) (isub (-21182142223/5000000000) (-9788012961/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (696467681/2000000000)^2 ≤ PRe 37 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (2710626449/10000000000)^2 ≤ PIm 37 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 37 σ t (17/32) (69/128) (741/640) (615961/4194304) (696467681/2000000000) (2710626449/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp37.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx5 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (69/128)) (h3 : (741/640) ≤ t) (h4 : t ≤ (93/80)) : ZC σ t := by
  refine ⟨39, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (741/640) ≤ t ∧ t ≤ (93/80) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-59/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11546379/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (420759/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (422505/524288) := imul_nn (420759/524288) (422505/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1647/2048) (873/524288) (by norm_num) hx2
  have hc2 : (692487937/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (347443791/500000000) := cos_encl2 _ (1647/2048) (isub (692487937/1000000000) (347443791/500000000) (imul_nn (3468436393/5000000000) (1734220601/2500000000) pt173.1 hd2.1 (by norm_num)) (imul_px (-1499177/1250000000) (1499177/1250000000) pt173.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3595596559/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (288572181/400000000) := sin_encl2 _ (1647/2048) (iadd (3595596559/5000000000) (288572181/400000000) (imul_nn (1800685957/2500000000) (1440550763/2000000000) pt173.2 hd2.1 (by norm_num)) (imul_px (-1155071/1000000000) (1155071/1000000000) pt173.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (38126603/80000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4808309991/10000000000) := imul_nn (38126603/80000000) (4808309991/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (4949107241/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2495987367/5000000000) := imul_nn (4949107241/10000000000) (2495987367/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (118126603/80000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14808309991/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4949107241/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2495987367/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (2319859/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1333465/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1339175/1048576) := imul_nn (1333465/1048576) (1339175/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1305/1024) (2855/1048576) (by norm_num) hx3
  have hc3 : (2894570157/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (736665381/2500000000) := cos_encl2 _ (1305/1024) (isub (2894570157/10000000000) (736665381/2500000000) (imul_nn (2920610427/10000000000) (1460310627/5000000000) pt174.1 hd3.1 (by norm_num)) (imul_px (-2604027/1000000000) (2604027/1000000000) pt174.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4778002973/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (598246599/625000000) := sin_encl2 _ (1305/1024) (iadd (4778002973/5000000000) (598246599/625000000) (imul_nn (9563958039/10000000000) (9563993491/10000000000) pt174.2 hd3.1 (by norm_num)) (imul_px (-7952093/10000000000) (7952093/10000000000) pt174.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (800489739/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1643840631/10000000000) := imul_nn (800489739/5000000000) (1643840631/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (5285402869/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5339857643/10000000000) := imul_nn (5285402869/10000000000) (5339857643/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (16366804853/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8226075311/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1023451011/1000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10331832377/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7946425/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (420759/262144) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (422505/262144) := imul_nn (420759/262144) (422505/262144) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1647/1024) (873/262144) (by norm_num) hx4
  have hc4 : (-40921127/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-6853033/200000000) := cos_encl2 _ (1647/1024) (isub (-40921127/1000000000) (-6853033/200000000) (imul_py (-375932503/10000000000) (-375930417/10000000000) pt175.1 hd4.1 (by norm_num)) (imul_px (-33278767/10000000000) (33278767/10000000000) pt175.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (2497905971/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4997091591/5000000000) := sin_encl2 _ (1647/1024) (iadd (2497905971/2500000000) (4997091591/5000000000) (imul_nn (4996437913/5000000000) (249823281/250000000) pt175.2 hd4.1 (by norm_num)) (imul_nx (-625971/5000000000) (625971/5000000000) pt175.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-12245693/625000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-162294843/10000000000) := imul_px (-12245693/625000000) (-162294843/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4732471097/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4785232767/10000000000) := imul_nn (4732471097/10000000000) (4785232767/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (3234174753/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (16289855779/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14966981207/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1889633143/1250000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7045815/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (15265/8192) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (15327/8192) := imul_nn (15265/8192) (15327/8192) hT hL5 (by norm_num)
  have hd5 := dtrig _ (239/128) (31/8192) (by norm_num) hx5
  have hc5 : (-2956898231/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2884493773/10000000000) := cos_encl2 _ (239/128) (isub (-2956898231/10000000000) (-2884493773/10000000000) (imul_py (-2920706459/10000000000) (-584137109/2000000000) pt176.1 hd5.1 (by norm_num)) (imul_px (-9047943/2500000000) (9047943/2500000000) pt176.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (597052907/625000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (191500399/200000000) := sin_encl2 _ (239/128) (iadd (597052907/625000000) (191500399/200000000) (imul_nn (9563898991/10000000000) (9563967471/10000000000) pt176.2 hd5.1 (by norm_num)) (imul_nx (-11052479/10000000000) (11052479/10000000000) pt176.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-314375507/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-302845381/2500000000) := imul_px (-314375507/2500000000) (-302845381/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (4011844947/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (509004963/1250000000) := imul_nn (4011844947/10000000000) (509004963/1250000000) hp5 hs5 (by norm_num)
  have hS5 : (14913371737/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (3015694851/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (9489413077/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1199319053/625000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3193137/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (2175067/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2184101/1048576) := imul_nn (2175067/1048576) (2184101/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4257/2048) (4517/1048576) (by norm_num) hx6
  have hc6 : (-980069977/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-120625547/250000000) := cos_encl2 _ (4257/2048) (isub (-980069977/2000000000) (-120625547/250000000) (imul_py (-2431354221/5000000000) (-4862663323/10000000000) pt177.1 hd6.1 (by norm_num)) (imul_px (-37641443/10000000000) (37641443/10000000000) pt177.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (871705301/1000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4379514361/5000000000) := sin_encl2 _ (4257/2048) (iadd (871705301/1000000000) (4379514361/5000000000) (imul_nn (1092250041/1250000000) (2184520351/2500000000) pt177.2 hd6.1 (by norm_num)) (imul_nx (-10473659/5000000000) (10473659/5000000000) pt177.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1891622279/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-367330453/2000000000) := imul_px (-1891622279/10000000000) (-367330453/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (829540029/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (6603791/19531250) := imul_nn (829540029/2500000000) (6603791/19531250) hp6 hs6 (by norm_num)
  have hS6 : (6510874729/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1324182199/1000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (2229698627/1000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (282128073/125000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5877045/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (1180973/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1186003/524288) := imul_nn (1180973/524288) (1186003/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4623/2048) (2515/524288) (by norm_num) hx7
  have hc7 : (-6375657341/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1260275951/2000000000) := cos_encl2 _ (4623/2048) (isub (-6375657341/10000000000) (-1260275951/2000000000) (imul_py (-6338555013/10000000000) (-6338482083/10000000000) pt178.1 hd7.1 (by norm_num)) (imul_px (-4637791/1250000000) (4637791/1250000000) pt178.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (7704019951/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (776492081/1000000000) := sin_encl2 _ (4623/2048) (iadd (7704019951/10000000000) (776492081/1000000000) (imul_nn (1546885177/2000000000) (1933628719/2500000000) pt178.2 hd7.1 (by norm_num)) (imul_nx (-15202967/5000000000) (15202967/5000000000) pt178.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-283450221/1250000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1103684079/5000000000) := imul_px (-283450221/1250000000) (-1103684079/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (674677967/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (10787949/39062500) := imul_nn (674677967/2500000000) (10787949/39062500) hp7 hs7 (by norm_num)
  have hS7 : (1075414769/1000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1379306729/1250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (12497849069/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1583247549/625000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (683609/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (347403/1048576) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (2524555/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2535029/1048576) := imul_nn (2524555/1048576) (2535029/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4941/2048) (5237/1048576) (by norm_num) hx8
  have hc8 : (-936463873/1250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7425080627/10000000000) := cos_encl2 _ (4941/2048) (isub (-936463873/1250000000) (-7425080627/10000000000) (imul_py (-7458442317/10000000000) (-3729174647/5000000000) pt179.1 hd8.1 (by norm_num)) (imul_px (-33268667/10000000000) (33268667/10000000000) pt179.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (6623870493/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (6698454349/10000000000) := sin_encl2 _ (4941/2048) (iadd (6623870493/10000000000) (6698454349/10000000000) (imul_nn (6661120881/10000000000) (6661203961/10000000000) pt179.2 hd8.1 (by norm_num)) (imul_nx (-9312597/2500000000) (9312597/2500000000) pt179.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2482073661/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-484070963/2000000000) := imul_px (-2482073661/10000000000) (-484070963/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (2159184209/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1109630173/5000000000) := imul_nn (2159184209/10000000000) (1109630173/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (8272074029/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (8614099017/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (27154882347/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2755122113/1000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2566217/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5221301/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (1333775/524288) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1339377/524288) := imul_nn (1333775/524288) (1339377/524288) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5221/2048) (2801/524288) (by norm_num) hx9
  have hc9 : (-1040818199/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8266778249/10000000000) := cos_encl2 _ (5221/2048) (isub (-1040818199/1250000000) (-8266778249/10000000000) (imul_py (-8296721123/10000000000) (-4148301359/5000000000) pt180.1 hd9.1 (by norm_num)) (imul_px (-29824469/10000000000) (29824469/10000000000) pt180.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (5538105299/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (5626835161/10000000000) := sin_encl2 _ (5221/2048) (iadd (5538105299/10000000000) (5626835161/10000000000) (imul_nn (1116486079/2000000000) (1116502013/2000000000) pt180.2 hd9.1 (by norm_num)) (imul_nx (-5540637/1250000000) (5540637/1250000000) pt180.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2591335823/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2528947219/10000000000) := imul_px (-2591335823/10000000000) (-2528947219/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (847100017/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (54723397/312500000) := imul_nn (847100017/5000000000) (54723397/312500000) hp9 hs9 (by norm_num)
  have hS9 : (2840369103/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (3042575899/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (28849082381/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (14651184917/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (151533/524288) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4937079/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (2795463/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2806841/1048576) := imul_nn (2795463/1048576) (2806841/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5471/2048) (5689/1048576) (by norm_num) hx10
  have hc10 : (-4469665569/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8890037741/10000000000) := cos_encl2 _ (5471/2048) (isub (-4469665569/5000000000) (-8890037741/10000000000) (imul_py (-8914750043/10000000000) (-2228654709/2500000000) pt181.1 hd10.1 (by norm_num)) (imul_px (-4916219/2000000000) (4916219/2000000000) pt181.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (896453113/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (572383171/1250000000) := sin_encl2 _ (5471/2048) (iadd (896453113/2000000000) (572383171/1250000000) (imul_nn (36245057/80000000) (566337351/1250000000) pt181.2 hd10.1 (by norm_num)) (imul_nx (-302291/62500000) (302291/62500000) pt181.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-1315301181/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-1284727181/5000000000) := imul_px (-1315301181/5000000000) (-1284727181/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (647746227/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1347494571/10000000000) := imul_nn (647746227/5000000000) (1347494571/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (762533961/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (878924359/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (6028914967/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (6129972881/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1151553/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4693321/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (1455383/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1461481/524288) := imul_nn (1455383/524288) (1461481/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5697/2048) (3049/524288) (by norm_num) hx11
  have hc11 : (-37519839/40000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-9338844273/10000000000) := cos_encl2 _ (5697/2048) (isub (-37519839/40000000) (-9338844273/10000000000) (imul_py (-9359481147/10000000000) (-2339830719/2500000000) pt182.1 hd11.1 (by norm_num)) (imul_px (-20478603/10000000000) (20478603/10000000000) pt182.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (433361213/1250000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (357580949/1000000000) := sin_encl2 _ (5697/2048) (iadd (433361213/1250000000) (357580949/1000000000) (imul_nn (3521319823/10000000000) (3521379371/10000000000) pt182.2 hd11.1 (by norm_num)) (imul_nx (-54430119/10000000000) (54430119/10000000000) pt182.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-1311992469/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2563994917/10000000000) := imul_px (-1311992469/5000000000) (-2563994917/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (951840219/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1000310289/10000000000) := imul_nn (951840219/10000000000) (1000310289/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (213075453/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (951702519/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (15548207527/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (15825087347/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1098787/4194304) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4481311/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (1508335/524288) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1514513/524288) := imul_nn (1508335/524288) (1514513/524288) hT hL12 (by norm_num)
  have hd12 := dtrig _ (369/128) (3089/524288) (by norm_num) hx12
  have hc12 : (-1936421157/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-301618237/312500000) := cos_encl2 _ (369/128) (isub (-1936421157/2000000000) (-301618237/312500000) (imul_py (-9667028579/10000000000) (-966686079/1000000000) pt183.1 hd12.1 (by norm_num)) (imul_px (-7538603/5000000000) (7538603/5000000000) pt183.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (62550363/250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (523194267/2000000000) := sin_encl2 _ (369/128) (iadd (62550363/250000000) (523194267/2000000000) (imul_nn (2558970719/10000000000) (79969223/312500000) pt183.2 hd12.1 (by norm_num)) (imul_nx (-56956199/10000000000) (56956199/10000000000) pt183.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2586157749/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-632122417/2500000000) := imul_px (-2586157749/10000000000) (-632122417/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (327727917/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (349372063/5000000000) := imul_nn (327727917/5000000000) (349372063/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-2160006843/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-1576787149/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3968983861/1250000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1617445941/500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4209539/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4294749/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (778415/262144) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (781649/262144) := imul_nn (778415/262144) (781649/262144) hT hL13 (by norm_num)
  have hd13 := dtrig _ (3047/1024) (1617/262144) (by norm_num) hx13
  have hc13 : (-1974543587/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9852144437/10000000000) := cos_encl2 _ (3047/1024) (isub (-1974543587/2000000000) (-9852144437/10000000000) (imul_py (-9862525001/10000000000) (-9862337371/10000000000) pt184.1 hd13.1 (by norm_num)) (imul_px (-5096467/5000000000) (5096467/5000000000) pt184.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (397896453/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (214161071/1250000000) := sin_encl2 _ (3047/1024) (iadd (397896453/2500000000) (214161071/1250000000) (imul_nn (1652421471/10000000000) (1652452909/10000000000) pt184.2 hd13.1 (by norm_num)) (imul_nx (-60835659/10000000000) (60835659/10000000000) pt184.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2527287333/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-617995653/2500000000) := imul_px (-2527287333/10000000000) (-617995653/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (79868347/2000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (219289791/5000000000) := imul_nn (79868347/2000000000) (219289791/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-146477943/312500000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-4048769761/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (32151212623/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (16393749201/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (252793/1048576) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2064475/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14 : (3203549/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3216931/1048576) := imul_nn (3203549/1048576) (3216931/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (3135/1024) (6691/1048576) (by norm_num) hx14
  have hc14 : (-4986532757/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9962655001/10000000000) := cos_encl2 _ (3135/1024) (isub (-4986532757/5000000000) (-9962655001/10000000000) (imul_py (-4983980863/5000000000) (-9967758789/10000000000) pt185.1 hd14.1 (by norm_num)) (imul_px (-1275947/2500000000) (1275947/2500000000) pt185.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (23006709/312500000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (863442797/10000000000) := sin_encl2 _ (3135/1024) (iadd (23006709/312500000) (863442797/10000000000) (imul_nn (3999103/50000000) (159967377/2000000000) pt185.2 hd14.1 (by norm_num)) (imul_nx (-7950739/1250000000) (7950739/1250000000) pt185.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-3835027/15625000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-24018187/100000000) := imul_px (-3835027/15625000) (-24018187/100000000) hp14 hc14 (by norm_num)
  have hi14 : (709953/40000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (212497243/10000000000) := imul_nn (709953/40000000) (212497243/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-223178483/312500000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-6450588461/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (32328700873/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (6599999129/2000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3897023/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1990177/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15 : (3287385/1048576) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (3301031/1048576) := imul_nn (3287385/1048576) (3301031/1048576) hT hL15 (by norm_num)
  have hd15 := dtrig _ (3217/1024) (6823/1048576) (by norm_num) hx15
  have hc15 : (-500000029/500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-4999893859/5000000000) := cos_encl2 _ (3217/1024) (isub (-500000029/500000000) (-4999893859/5000000000) (imul_py (-1) (-4999894149/5000000000) pt186.1 hd15.1 (by norm_num)) (imul_nx (-29/500000000) (29/500000000) pt186.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (-65158289/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (4061257/625000000) := sin_encl2 _ (3217/1024) (iadd (-65158289/10000000000) (4061257/625000000) (imul_py (-8909/1000000000) (-89087/10000000000) pt186.2 hd15.1 (by norm_num)) (imul_nx (-65069199/10000000000) (65069199/10000000000) pt186.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-2372476001/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-1161378703/5000000000) := imul_px (-2372476001/10000000000) (-1161378703/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (-15458647/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (123331/80000000) := imul_px (-15458647/10000000000) (123331/80000000) hp15 hs15 (by norm_num)
  have hS15 : (-9514187457/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-8773345867/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (16156621113/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (1650770601/500000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3763775/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (961549/4194304) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16 : (3366073/1048576) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3380039/1048576) := imul_nn (3366073/1048576) (3380039/1048576) hT hL16 (by norm_num)
  have hd16 := dtrig _ (1647/512) (6983/1048576) (by norm_num) hx16
  have hc16 : (-9976738463/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-9966510319/10000000000) := cos_encl2 _ (1647/512) (isub (-9976738463/10000000000) (-9966510319/10000000000) (imul_py (-9971734951/10000000000) (-9971513831/10000000000) pt187.1 hd16.1 (by norm_num)) (imul_nx (-625439/1250000000) (625439/1250000000) pt187.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-408870189/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-342455011/5000000000) := sin_encl2 _ (1647/512) (iadd (-408870189/5000000000) (-342455011/5000000000) (imul_py (-751333531/10000000000) (-751316869/10000000000) pt187.2 hd16.1 (by norm_num)) (imul_nx (-66406847/10000000000) (66406847/10000000000) pt187.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-228717873/1000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-447174339/2000000000) := imul_px (-228717873/1000000000) (-447174339/2000000000) hp16 hc16 (by norm_num)
  have hi16 : (-2343349/125000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-153651667/10000000000) := imul_px (-2343349/125000000) (-153651667/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (-11801366187/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-5504608781/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (16062887153/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (32861760353/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3642761/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (465537/2097152) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17 : (3439675/1048576) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (3453893/1048576) := imul_nn (3439675/1048576) (3453893/1048576) hT hL17 (by norm_num)
  have hd17 := dtrig _ (1683/512) (7109/1048576) (by norm_num) hx17
  have hc17 : (-990414189/1000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-2471063237/2500000000) := cos_encl2 _ (1683/512) (isub (-990414189/1000000000) (-2471063237/2500000000) (imul_py (-1978862223/2000000000) (-9894083723/10000000000) pt188.1 hd17.1 (by norm_num)) (imul_nx (-393231/400000000) (393231/400000000) pt188.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-303423453/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-276584719/2000000000) := sin_encl2 _ (1683/512) (iadd (-303423453/2000000000) (-276584719/2000000000) (imul_py (-1450037093/10000000000) (-1450003767/10000000000) pt188.2 hd17.1 (by norm_num)) (imul_nx (-16770043/2500000000) (16770043/2500000000) pt188.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-2198574307/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-26826539/125000000) := imul_px (-2198574307/10000000000) (-26826539/125000000) hp17 hc17 (by norm_num)
  have hi17 : (-336777793/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-300267943/10000000000) := imul_px (-336777793/10000000000) (-300267943/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (-6999970247/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-6577670341/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (31788996513/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3256149241/1000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (441529/2097152) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1806453/8388608) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18 : (877267/262144) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (880941/262144) := imul_nn (877267/262144) (880941/262144) hT hL18 (by norm_num)
  have hd18 := dtrig _ (1717/512) (1837/262144) (by norm_num) hx18
  have hc18 : (-2447755561/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9761302601/10000000000) := cos_encl2 _ (1717/512) (isub (-2447755561/2500000000) (-9761302601/10000000000) (imul_py (-9776282443/10000000000) (-4888021201/5000000000) pt189.1 hd18.1 (by norm_num)) (imul_nx (-14739801/10000000000) (14739801/10000000000) pt189.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-1085955327/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-81393699/400000000) := sin_encl2 _ (1717/512) (iadd (-1085955327/5000000000) (-81393699/400000000) (imul_py (-525850597/2500000000) (-2103350741/10000000000) pt189.2 hd18.1 (by norm_num)) (imul_nx (-34254133/5000000000) (34254133/5000000000) pt189.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-527114317/2500000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1027559799/5000000000) := imul_px (-527114317/2500000000) (-1027559799/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (-233856113/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-26775657/625000000) := imul_px (-233856113/5000000000) (-26775657/625000000) hp18 hs18 (by norm_num)
  have hS18 : (-8054198881/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-380261507/250000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (31321284287/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (16066540949/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3430769/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (219413/1048576) := rpow_mid 19 (by norm_num) rp69 rp70 h1 h2
  have hx19 : (3574709/1048576) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (3589195/1048576) := imul_nn (3574709/1048576) (3589195/1048576) hT hL19 (by norm_num)
  have hd19 := dtrig _ (1749/512) (7243/1048576) (by norm_num) hx19
  have hc19 : (-9644535919/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9606868997/10000000000) := cos_encl2 _ (1749/512) (isub (-9644535919/10000000000) (-9606868997/10000000000) (imul_py (-4812908639/5000000000) (-4812793819/5000000000) pt190.1 hd19.1 (by norm_num)) (imul_nx (-18718641/10000000000) (18718641/10000000000) pt190.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-694101357/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2643360821/10000000000) := sin_encl2 _ (1749/512) (iadd (-694101357/2500000000) (-2643360821/10000000000) (imul_py (-54198309/200000000) (-2709850799/10000000000) pt190.2 hd19.1 (by norm_num)) (imul_nx (-33244989/5000000000) (33244989/5000000000) pt190.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-2018105087/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-245563301/1250000000) := imul_px (-2018105087/10000000000) (-245563301/1250000000) hp19 hc19 (by norm_num)
  have hi19 : (-58095879/1000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-540540239/10000000000) := imul_px (-58095879/1000000000) (-540540239/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-18126502849/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-536717709/312500000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (30740325497/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (31592541659/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3337207/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3416237/16777216) := rpow_mid 20 (by norm_num) rp72 rp73 h1 h2
  have hx20 : (3636981/1048576) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (3651851/1048576) := imul_nn (3636981/1048576) (3651851/1048576) hT hL20 (by norm_num)
  have hd20 := dtrig _ (3559/1024) (7435/1048576) (by norm_num) hx20
  have hc20 : (-9470652261/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-4711963207/5000000000) := cos_encl2 _ (3559/1024) (isub (-9470652261/10000000000) (-4711963207/5000000000) (imul_py (-9447408083/10000000000) (-295224081/312500000) pt191.1 hd20.1 (by norm_num)) (imul_nx (-11622089/5000000000) (11622089/5000000000) pt191.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-3345169999/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-16055563/50000000) := sin_encl2 _ (3559/1024) (iadd (-3345169999/10000000000) (-16055563/50000000) (imul_py (-409772813/1250000000) (-655620019/2000000000) pt191.2 hd20.1 (by norm_num)) (imul_nx (-13397499/2000000000) (13397499/2000000000) pt191.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-1928448241/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-187454183/1000000000) := imul_px (-1928448241/10000000000) (-187454183/1000000000) hp20 hc20 (by norm_num)
  have hi20 : (-340577767/5000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-638732161/10000000000) := imul_px (-340577767/5000000000) (-638732161/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-2005495109/1000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-9524754259/5000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (30059169963/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (15476904749/5000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3250579/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3328827/16777216) := rpow_mid 21 (by norm_num) rp75 rp76 h1 h2
  have hx21 : (3696215/1048576) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (3711401/1048576) := imul_nn (3696215/1048576) (3711401/1048576) hT hL21 (by norm_num)
  have hd21 := dtrig _ (3617/1024) (7593/1048576) (by norm_num) hx21
  have hc21 : (-4637125767/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9218863423/10000000000) := cos_encl2 _ (3617/1024) (isub (-4637125767/5000000000) (-9218863423/10000000000) (imul_py (-9246678693/10000000000) (-1155804533/1250000000) pt192.1 hd21.1 (by norm_num)) (imul_nx (-27572841/10000000000) (27572841/10000000000) pt192.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-968675993/2500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-935172283/2500000000) := sin_encl2 _ (3617/1024) (iadd (-968675993/2500000000) (-935172283/2500000000) (imul_py (-951936617/2500000000) (-951911659/2500000000) pt192.2 hd21.1 (by norm_num)) (imul_nx (-1046211/156250000) (1046211/156250000) pt192.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-1840137179/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-1786151161/10000000000) := imul_px (-1840137179/10000000000) (-1786151161/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-384396887/5000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-724757047/10000000000) := imul_px (-384396887/5000000000) (-724757047/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-21895088269/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-20835659679/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (29290376189/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (30229052451/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3170077/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3247567/16777216) := rpow_mid 22 (by norm_num) rp78 rp79 h1 h2
  have hx22 : (3752369/1048576) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (3767887/1048576) := imul_nn (3752369/1048576) (3767887/1048576) hT hL22 (by norm_num)
  have hd22 := dtrig _ (459/128) (7759/1048576) (by norm_num) hx22
  have hc22 : (-4530366549/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-281152171/312500000) := cos_encl2 _ (459/128) (isub (-4530366549/5000000000) (-281152171/312500000) (imul_py (-9028924877/10000000000) (-9028677693/10000000000) pt193.1 hd22.1 (by norm_num)) (imul_nx (-31808221/10000000000) (31808221/10000000000) pt193.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-4365474457/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-2115868323/5000000000) := sin_encl2 _ (459/128) (iadd (-4365474457/10000000000) (-2115868323/5000000000) (imul_py (-2149332197/5000000000) (-4298546709/10000000000) pt193.2 hd22.1 (by norm_num)) (imul_nx (-66810063/10000000000) (66810063/10000000000) pt193.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-219235851/1250000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-6640509/39062500) := imul_px (-219235851/1250000000) (-6640509/39062500) hp22 hc22 (by norm_num)
  have hi22 : (-845025229/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-799592197/10000000000) := imul_px (-845025229/10000000000) (-799592197/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-23648975077/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-22535629983/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (355566887/125000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (14714730127/5000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (1547509/8388608) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (3171775/16777216) := rpow_mid 23 (by norm_num) rp81 rp82 h1 h2
  have hx23 : (951665/262144) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (955535/262144) := imul_nn (951665/262144) (955535/262144) hT hL23 (by norm_num)
  have hd23 := dtrig _ (3725/1024) (1935/262144) (by norm_num) hx23
  have hc23 : (-4414789773/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-8759068411/10000000000) := cos_encl2 _ (3725/1024) (isub (-4414789773/5000000000) (-8759068411/10000000000) (imul_py (-2198610943/2500000000) (-1758840837/2000000000) pt194.1 hd23.1 (by norm_num)) (imul_nx (-17567887/5000000000) (17567887/5000000000) pt194.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-482493233/1000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-2347485673/5000000000) := sin_encl2 _ (3725/1024) (iadd (-482493233/1000000000) (-2347485673/5000000000) (imul_py (-4760016677/10000000000) (-4759886999/10000000000) pt194.2 hd23.1 (by norm_num)) (imul_nx (-64915653/10000000000) (64915653/10000000000) pt194.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-1669254283/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-1615850591/10000000000) := imul_px (-1669254283/10000000000) (-1615850591/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-912165627/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-433058167/5000000000) := imul_px (-912165627/10000000000) (-433058167/5000000000) hp23 hs23 (by norm_num)
  have hS23 : (-316477867/125000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-12075740287/5000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (27533185333/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (357041799/125000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3024819/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (1550433/8388608) := rpow_mid 24 (by norm_num) rp132 rp133 h1 h2
  have hx24 : (120571/32768) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (121061/32768) := imul_nn (120571/32768) (121061/32768) hT hL24 (by norm_num)
  have hd24 := dtrig _ (7551/2048) (245/32768) (by norm_num) hx24
  have hc24 : (-8587887557/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (-8510072779/10000000000) := cos_encl2 _ (7551/2048) (isub (-8587887557/10000000000) (-8510072779/10000000000) (imul_py (-66789841/78125000) (-534303793/625000000) pt195.1 hd24.1 (by norm_num)) (imul_nx (-38787909/10000000000) (38787909/10000000000) pt195.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24 : (-5251683957/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (-5123699019/10000000000) := sin_encl2 _ (7551/2048) (iadd (-5251683957/10000000000) (-5123699019/10000000000) (imul_py (-5187763991/10000000000) (-1037523797/2000000000) pt195.2 hd24.1 (by norm_num)) (imul_nx (-31959983/5000000000) (31959983/5000000000) pt195.1 hd24.2 (by norm_num)) (by norm_num))
  have hr24 : (-1587265047/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (-1534308781/10000000000) := imul_px (-1587265047/10000000000) (-1534308781/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (-485323913/5000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (-923768409/10000000000) := imul_px (-485323913/5000000000) (-923768409/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (-26905494407/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (-5137157871/2000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (26562537507/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (27639575511/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (2958983/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (3034343/16777216) := rpow_mid 25 (by norm_num) rp135 rp136 h1 h2
  have hx25 : (15265/4096) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (15327/4096) := imul_nn (15265/4096) (15327/4096) hT hL25 (by norm_num)
  have hd25 := dtrig _ (239/64) (31/4096) (by norm_num) hx25
  have hc25 : (-4168088487/5000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (-8251375001/10000000000) := cos_encl2 _ (239/64) (isub (-4168088487/5000000000) (-8251375001/10000000000) (imul_py (-8293894757/10000000000) (-4146828609/5000000000) pt196.1 hd25.1 (by norm_num)) (imul_nx (-42282217/10000000000) (42282217/10000000000) pt196.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25 : (-564947949/1000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (-5523777131/10000000000) := sin_encl2 _ (239/64) (iadd (-564947949/1000000000) (-5523777131/10000000000) (imul_py (-5586708313/10000000000) (-1396637077/2500000000) pt196.2 hd25.1 (by norm_num)) (imul_nx (-62771177/10000000000) (62771177/10000000000) pt196.1 hd25.2 (by norm_num)) (by norm_num))
  have hr25 : (-188461097/1250000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (-291057567/2000000000) := imul_px (-188461097/1250000000) (-291057567/2000000000) hp25 hc25 (by norm_num)
  have hi25 : (-1021770153/10000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (-97422377/1000000000) := imul_px (-1021770153/10000000000) (-97422377/1000000000) hp25 hs25 (by norm_num)
  have hS25 : (-28413183183/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (-2714107719/1000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (12770383677/5000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (26665351741/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (362135/2097152) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (2971773/16777216) := rpow_mid 26 (by norm_num) rp138 rp139 h1 h2
  have hx26 : (3955263/1048576) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (3971521/1048576) := imul_nn (3955263/1048576) (3971521/1048576) hT hL26 (by norm_num)
  have hd26 := dtrig _ (7741/2048) (8129/1048576) (by norm_num) hx26
  have hc26 : (-1009740423/1250000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-7985312787/10000000000) := cos_encl2 _ (7741/2048) (isub (-1009740423/1250000000) (-7985312787/10000000000) (imul_py (-8031738763/10000000000) (-125492147/156250000) pt197.1 hd26.1 (by norm_num)) (imul_nx (-46184621/10000000000) (46184621/10000000000) pt197.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26 : (-376232013/625000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (-5895002383/10000000000) := sin_encl2 _ (7741/2048) (iadd (-376232013/625000000) (-5895002383/10000000000) (imul_py (-5957446807/10000000000) (-744658473/1250000000) pt197.2 hd26.1 (by norm_num)) (imul_nx (-62265401/10000000000) (62265401/10000000000) pt197.1 hd26.2 (by norm_num)) (by norm_num))
  have hr26 : (-1430854477/10000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-689449607/5000000000) := imul_px (-1430854477/10000000000) (-689449607/5000000000) hp26 hc26 (by norm_num)
  have hi26 : (-1066280497/10000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (-1017945617/10000000000) := imul_px (-1066280497/10000000000) (-1017945617/10000000000) hp26 hs26 (by norm_num)
  have hS26 : (-1492201883/500000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (-7129994101/2500000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (24474486857/10000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (6411851531/2500000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (177421/1048576) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (182049/1048576) := rpow_mid 27 (by norm_num) rp141 rp142 h1 h2
  have hx27 : (4001325/1048576) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (4017619/1048576) := imul_nn (4001325/1048576) (4017619/1048576) hT hL27 (by norm_num)
  have hd27 := dtrig _ (7831/2048) (8147/1048576) (by norm_num) hx27
  have hc27 : (-3905625323/5000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-241032783/312500000) := cos_encl2 _ (7831/2048) (isub (-3905625323/5000000000) (-241032783/312500000) (imul_py (-7762266997/10000000000) (-1552406541/2000000000) pt198.1 hd27.1 (by norm_num)) (imul_nx (-48983649/10000000000) (48983649/10000000000) pt198.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27 : (-3182424259/5000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (-6244039043/10000000000) := sin_encl2 _ (7831/2048) (iadd (-3182424259/5000000000) (-6244039043/10000000000) (imul_py (-6304538927/10000000000) (-3152174317/5000000000) pt198.2 hd27.1 (by norm_num)) (imul_nx (-60309591/10000000000) (60309591/10000000000) pt198.1 hd27.2 (by norm_num)) (by norm_num))
  have hr27 : (-16951923/125000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-40783193/312500000) := imul_px (-16951923/125000000) (-40783193/312500000) hp27 hc27 (by norm_num)
  have hi27 : (-276259019/2500000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (-1056502963/10000000000) := imul_px (-276259019/2500000000) (-1056502963/10000000000) hp27 hs27 (by norm_num)
  have hS27 : (-62400383/20000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (-1491251929/500000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (23369450781/10000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (24590903161/10000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (1391813/8388608) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (357131/2097152) := rpow_mid 28 (by norm_num) rp144 rp145 h1 h2
  have hx28 : (126411/32768) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (126933/32768) := imul_nn (126411/32768) (126933/32768) hT hL28 (by norm_num)
  have hd28 := dtrig _ (7917/2048) (261/32768) (by norm_num) hx28
  have hc28 : (-94294101/125000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-1859438899/2500000000) := cos_encl2 _ (7917/2048) (isub (-94294101/125000000) (-1859438899/2500000000) (imul_py (-7490760647/10000000000) (-7490523029/10000000000) pt199.1 hd28.1 (by norm_num)) (imul_nx (-52767433/10000000000) (52767433/10000000000) pt199.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28 : (-83556307/125000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (-1641241319/2500000000) := sin_encl2 _ (7917/2048) (iadd (-83556307/125000000) (-1641241319/2500000000) (imul_py (-6624839993/10000000000) (-6624629843/10000000000) pt199.2 hd28.1 (by norm_num)) (imul_nx (-59664567/10000000000) (59664567/10000000000) pt199.1 hd28.2 (by norm_num)) (by norm_num))
  have hr28 : (-642306263/5000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-77128149/625000000) := imul_px (-642306263/5000000000) (-77128149/625000000) hp28 hc28 (by norm_num)
  have hi28 : (-1138326549/10000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (-1089239599/10000000000) := imul_px (-1138326549/10000000000) (-1089239599/10000000000) hp28 hs28 (by norm_num)
  have hS28 : (-16242402013/5000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (-7764772241/2500000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (2778890529/1250000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (11750831781/5000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (2731465/16777216) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (350535/2097152) := rpow_mid 29 (by norm_num) rp147 rp148 h1 h2
  have hx29 : (255505/65536) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (256559/65536) := imul_nn (255505/65536) (256559/65536) hT hL29 (by norm_num)
  have hd29 := dtrig _ (8001/2048) (527/65536) (by norm_num) hx29
  have hc29 : (-1453702593/2000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-286275351/400000000) := cos_encl2 _ (8001/2048) (isub (-1453702593/2000000000) (-286275351/400000000) (imul_py (-7212814973/10000000000) (-7212581767/10000000000) pt200.1 hd29.1 (by norm_num)) (imul_nx (-6962249/1250000000) (6962249/1250000000) pt200.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29 : (-1396884289/2000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (-6868195499/10000000000) := sin_encl2 _ (8001/2048) (iadd (-1396884289/2000000000) (-6868195499/10000000000) (imul_py (-1385284089/2000000000) (-6926196499/10000000000) pt200.2 hd29.1 (by norm_num)) (imul_nx (-58001/10000000) (58001/10000000) pt200.1 hd29.2 (by norm_num)) (by norm_num))
  have hr29 : (-1214918229/10000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-1165197941/10000000000) := imul_px (-1214918229/10000000000) (-1165197941/10000000000) hp29 hc29 (by norm_num)
  have hi29 : (-1167432867/10000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (-1118197179/10000000000) := imul_px (-1167432867/10000000000) (-1118197179/10000000000) hp29 hs29 (by norm_num)
  have hS29 : (-6739944451/2000000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (-6444857381/2000000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (4212738273/2000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (22383466383/10000000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (167625/1048576) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (1377113/8388608) := rpow_mid 30 (by norm_num) rp150 rp151 h1 h2
  have hx30 : (4128987/1048576) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (4145957/1048576) := imul_nn (4128987/1048576) (4145957/1048576) hT hL30 (by norm_num)
  have hd30 := dtrig _ (8081/2048) (8485/1048576) (by norm_num) hx30
  have hc30 : (-6995102891/10000000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-6878306469/10000000000) := cos_encl2 _ (8081/2048) (isub (-6995102891/10000000000) (-6878306469/10000000000) (imul_py (-1387363647/2000000000) (-55492729/80000000) pt201.1 hd30.1 (by norm_num)) (imul_nx (-3642791/625000000) (3642791/625000000) pt201.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30 : (-7258947839/10000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-1786611893/2500000000) := sin_encl2 _ (8081/2048) (iadd (-7258947839/10000000000) (-1786611893/2500000000) (imul_py (-1440563123/2000000000) (-1800644949/2500000000) pt201.2 hd30.1 (by norm_num)) (imul_nx (-438533/78125000) (438533/78125000) pt201.1 hd30.2 (by norm_num)) (by norm_num))
  have hr30 : (-229669741/2000000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-549781857/5000000000) := imul_px (-229669741/2000000000) (-549781857/5000000000) hp30 hc30 (by norm_num)
  have hi30 : (-595831361/5000000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-1142428659/10000000000) := imul_px (-595831361/5000000000) (-1142428659/10000000000) hp30 hs30 (by norm_num)
  have hS30 : (-435600887/125000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-33323850619/10000000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (19872028643/10000000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (5310259431/2500000000) := SI_step 29 hI29 hi30 (by norm_num)
  have hL31 := logb31
  have hp31 : (1317505/8388608) ≤ (((31:ℕ)):ℝ)^(-σ) ∧ (((31:ℕ)):ℝ)^(-σ) ≤ (338333/2097152) := rpow_mid 31 (by norm_num) rp153 rp154 h1 h2
  have hx31 : (4168889/1048576) ≤ t * Real.log (((31:ℕ)):ℝ) ∧ t * Real.log (((31:ℕ)):ℝ) ≤ (4185927/1048576) := imul_nn (4168889/1048576) (4185927/1048576) hT hL31 (by norm_num)
  have hd31 := dtrig _ (8159/2048) (8519/1048576) (by norm_num) hx31
  have hc31 : (-3359074889/5000000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ≤ (-6596686729/10000000000) := cos_encl2 _ (8159/2048) (isub (-3359074889/5000000000) (-6596686729/10000000000) (imul_py (-416095507/625000000) (-1331461679/2000000000) pt202.1 hd31.1 (by norm_num)) (imul_nx (-30310833/5000000000) (30310833/5000000000) pt202.2 hd31.2 (by norm_num)) (by norm_num))
  have hs31 : (-1878952931/2500000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ≤ (-7407389269/10000000000) := sin_encl2 _ (8159/2048) (iadd (-1878952931/2500000000) (-7407389269/10000000000) (imul_py (-59693789/80000000) (-932684671/1250000000) pt202.2 hd31.1 (by norm_num)) (imul_nx (-54088099/10000000000) (54088099/10000000000) pt202.1 hd31.2 (by norm_num)) (by norm_num))
  have hr31 : (-1083837399/10000000000) ≤ rr 31 σ t ∧ rr 31 σ t ≤ (-259016983/2500000000) := imul_px (-1083837399/10000000000) (-259016983/2500000000) hp31 hc31 (by norm_num)
  have hi31 : (-1212523999/10000000000) ≤ ii 31 σ t ∧ ii 31 σ t ≤ (-1163395929/10000000000) := imul_px (-1212523999/10000000000) (-1163395929/10000000000) hp31 hs31 (by norm_num)
  have hS31 : (-35931908359/10000000000) ≤ SR 31 σ t ∧ SR 31 σ t ≤ (-34359918551/10000000000) := SR_step 30 hS30 hr31 (by norm_num)
  have hI31 : (4664876161/2500000000) ≤ SI 31 σ t ∧ SI 31 σ t ≤ (4015528359/2000000000) := SI_step 30 hI30 hi31 (by norm_num)
  have hL32 := logb32
  have hp32 : (2590297/16777216) ≤ (((32:ℕ)):ℝ)^(-σ) ∧ (((32:ℕ)):ℝ)^(-σ) ≤ (2661395/16777216) := rpow_mid 32 (by norm_num) rp156 rp157 h1 h2
  have hx32 : (4207591/1048576) ≤ t * Real.log (((32:ℕ)):ℝ) ∧ t * Real.log (((32:ℕ)):ℝ) ≤ (4225049/1048576) := imul_nn (4207591/1048576) (4225049/1048576) hT hL32 (by norm_num)
  have hd32 := dtrig _ (8235/2048) (8729/1048576) (by norm_num) hx32
  have hc32 : (-6440237681/10000000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ≤ (-6311757841/10000000000) := cos_encl2 _ (8235/2048) (isub (-6440237681/10000000000) (-6311757841/10000000000) (imul_py (-6376108227/10000000000) (-1275177459/2000000000) pt203.1 hd32.1 (by norm_num)) (imul_nx (-32064727/5000000000) (32064727/5000000000) pt203.2 hd32.2 (by norm_num)) (by norm_num))
  have hs32 : (-969583141/1250000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ≤ (-1912560201/2500000000) := sin_encl2 _ (8235/2048) (iadd (-969583141/1250000000) (-1912560201/2500000000) (imul_py (-770358643/1000000000) (-3851659751/5000000000) pt203.2 hd32.1 (by norm_num)) (imul_nx (-26539349/5000000000) (26539349/5000000000) pt203.1 hd32.2 (by norm_num)) (by norm_num))
  have hr32 : (-1021624587/10000000000) ≤ rr 32 σ t ∧ rr 32 σ t ≤ (-243623963/2500000000) := imul_px (-1021624587/10000000000) (-243623963/2500000000) hp32 hc32 (by norm_num)
  have hi32 : (-1230451453/10000000000) ≤ ii 32 σ t ∧ ii 32 σ t ≤ (-73821827/625000000) := imul_px (-1230451453/10000000000) (-73821827/625000000) hp32 hs32 (by norm_num)
  have hS32 : (-18476766473/5000000000) ≤ SR 32 σ t ∧ SR 32 σ t ≤ (-35334414403/10000000000) := SR_step 31 hS31 hr32 (by norm_num)
  have hI32 : (17429053191/10000000000) ≤ SI 32 σ t ∧ SI 32 σ t ≤ (18896492563/10000000000) := SI_step 31 hI31 hi32 (by norm_num)
  have hL33 := logb33
  have hp33 : (636921/4194304) ≤ (((33:ℕ)):ℝ)^(-σ) ∧ (((33:ℕ)):ℝ)^(-σ) ≤ (1309121/8388608) := rpow_mid 33 (by norm_num) rp159 rp160 h1 h2
  have hx33 : (2122475/524288) ≤ t * Real.log (((33:ℕ)):ℝ) ∧ t * Real.log (((33:ℕ)):ℝ) ≤ (2131221/524288) := imul_nn (2122475/524288) (2131221/524288) hT hL33 (by norm_num)
  have hd33 := dtrig _ (2077/512) (4373/524288) (by norm_num) hx33
  have hc33 : (-6163634327/10000000000) ≤ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ≤ (-3015602329/5000000000) := cos_encl2 _ (2077/512) (isub (-6163634327/10000000000) (-3015602329/5000000000) (imul_py (-762190693/1250000000) (-6097313441/10000000000) pt204.1 hd33.1 (by norm_num)) (imul_nx (-66108783/10000000000) (66108783/10000000000) pt204.2 hd33.2 (by norm_num)) (by norm_num))
  have hs33 : (-7976776843/10000000000) ≤ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ≤ (-246087007/312500000) := sin_encl2 _ (2077/512) (iadd (-7976776843/10000000000) (-246087007/312500000) (imul_py (-1585183677/2000000000) (-3962821341/5000000000) pt204.2 hd33.1 (by norm_num)) (imul_nx (-25429229/5000000000) (25429229/5000000000) pt204.1 hd33.2 (by norm_num)) (by norm_num))
  have hr33 : (-961892979/10000000000) ≤ rr 33 σ t ∧ rr 33 σ t ≤ (-28620667/312500000) := imul_px (-961892979/10000000000) (-28620667/312500000) hp33 hc33 (by norm_num)
  have hi33 : (-311212721/2500000000) ≤ ii 33 σ t ∧ ii 33 σ t ≤ (-1195815907/10000000000) := imul_px (-311212721/2500000000) (-1195815907/10000000000) hp33 hs33 (by norm_num)
  have hS33 : (-1516617037/400000000) ≤ SR 33 σ t ∧ SR 33 σ t ≤ (-36250275747/10000000000) := SR_step 32 hS32 hr33 (by norm_num)
  have hI33 : (16184202307/10000000000) ≤ SI 33 σ t ∧ SI 33 σ t ≤ (1106292291/625000000) := SI_step 32 hI32 hi33 (by norm_num)
  have hL34 := logb34
  have hp34 : (2507013/16777216) ≤ (((34:ℕ)):ℝ)^(-σ) ∧ (((34:ℕ)):ℝ)^(-σ) ≤ (1288523/8388608) := rpow_mid 34 (by norm_num) rp162 rp163 h1 h2
  have hx34 : (4281193/1048576) ≤ t * Real.log (((34:ℕ)):ℝ) ∧ t * Real.log (((34:ℕ)):ℝ) ≤ (4298903/1048576) := imul_nn (4281193/1048576) (4298903/1048576) hT hL34 (by norm_num)
  have hd34 := dtrig _ (8379/2048) (8855/1048576) (by norm_num) hx34
  have hc34 : (-588781849/1000000000) ≤ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ≤ (-1437564127/2500000000) := cos_encl2 _ (8379/2048) (isub (-588781849/1000000000) (-1437564127/2500000000) (imul_py (-5819141247/10000000000) (-5818933751/10000000000) pt205.1 hd34.1 (by norm_num)) (imul_nx (-68677243/10000000000) (68677243/10000000000) pt205.2 hd34.2 (by norm_num)) (by norm_num))
  have hs34 : (-1636328759/2000000000) ≤ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ≤ (-1616614201/2000000000) := sin_encl2 _ (8379/2048) (iadd (-1636328759/2000000000) (-1616614201/2000000000) (imul_py (-1016562799/1250000000) (-1016526551/1250000000) pt205.2 hd34.1 (by norm_num)) (imul_nx (-49141403/10000000000) (49141403/10000000000) pt205.1 hd34.2 (by norm_num)) (by norm_num))
  have hr34 : (-18087839/200000000) ≤ rr 34 σ t ∧ rr 34 σ t ≤ (-10740733/125000000) := imul_px (-18087839/200000000) (-10740733/125000000) hp34 hc34 (by norm_num)
  have hi34 : (-1256732489/10000000000) ≤ ii 34 σ t ∧ ii 34 σ t ≤ (-1207850223/10000000000) := imul_px (-1256732489/10000000000) (-1207850223/10000000000) hp34 hs34 (by norm_num)
  have hS34 : (-310558543/80000000) ≤ SR 34 σ t ∧ SR 34 σ t ≤ (-37109534387/10000000000) := SR_step 33 hS33 hr34 (by norm_num)
  have hI34 : (7463734909/5000000000) ≤ SI 34 σ t ∧ SI 34 σ t ≤ (16492826433/10000000000) := SI_step 33 hI33 hi34 (by norm_num)
  have hL35 := logb35
  have hp35 : (2468143/16777216) ≤ (((35:ℕ)):ℝ)^(-σ) ∧ (((35:ℕ)):ℝ)^(-σ) ≤ (39651/262144) := rpow_mid 35 (by norm_num) rp165 rp166 h1 h2
  have hx35 : (4316385/1048576) ≤ t * Real.log (((35:ℕ)):ℝ) ∧ t * Real.log (((35:ℕ)):ℝ) ≤ (4334367/1048576) := imul_nn (4316385/1048576) (4334367/1048576) hT hL35 (by norm_num)
  have hd35 := dtrig _ (33/8) (8991/1048576) (by norm_num) hx35
  have hc35 : (-701658559/1250000000) ≤ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ≤ (-5470318331/10000000000) := cos_encl2 _ (33/8) (isub (-701658559/1250000000) (-5470318331/10000000000) (imul_py (-1108379053/2000000000) (-2770845769/5000000000) pt206.1 hd35.1 (by norm_num)) (imul_nx (-71373207/10000000000) (71373207/10000000000) pt206.2 hd35.2 (by norm_num)) (by norm_num))
  have hs35 : (-8371424049/10000000000) ≤ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ≤ (-8276080247/10000000000) := sin_encl2 _ (33/8) (iadd (-8371424049/10000000000) (-8276080247/10000000000) (imul_py (-4161952573/5000000000) (-166471983/200000000) pt206.2 hd35.1 (by norm_num)) (imul_nx (-47518903/10000000000) (47518903/10000000000) pt206.1 hd35.2 (by norm_num)) (by norm_num))
  have hr35 : (-849043687/10000000000) ≤ rr 35 σ t ∧ rr 35 σ t ≤ (-402376887/5000000000) := imul_px (-849043687/10000000000) (-402376887/5000000000) hp35 hc35 (by norm_num)
  have hi35 : (-253246563/2000000000) ≤ ii 35 σ t ∧ ii 35 σ t ≤ (-304379307/2500000000) := imul_px (-253246563/2000000000) (-304379307/2500000000) hp35 hs35 (by norm_num)
  have hS35 : (-19834430781/5000000000) ≤ SR 35 σ t ∧ SR 35 σ t ≤ (-37914288161/10000000000) := SR_step 34 hS34 hr35 (by norm_num)
  have hI35 : (13661237003/10000000000) ≤ SI 35 σ t ∧ SI 35 σ t ≤ (3055061841/2000000000) := SI_step 34 hI34 hi35 (by norm_num)
  have hL36 := logb36
  have hp36 : (2430945/16777216) ≤ (((36:ℕ)):ℝ)^(-σ) ∧ (((36:ℕ)):ℝ)^(-σ) ≤ (2499969/16777216) := rpow_mid 36 (by norm_num) rp168 rp169 h1 h2
  have hx36 : (4350135/1048576) ≤ t * Real.log (((36:ℕ)):ℝ) ∧ t * Real.log (((36:ℕ)):ℝ) ≤ (4368201/1048576) := imul_nn (4350135/1048576) (4368201/1048576) hT hL36 (by norm_num)
  have hd36 := dtrig _ (4257/1024) (9033/1048576) (by norm_num) hx36
  have hc36 : (-1336005241/2500000000) ≤ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ≤ (-2598705053/5000000000) := cos_encl2 _ (4257/1024) (isub (-1336005241/2500000000) (-2598705053/5000000000) (imul_py (-5270813323/10000000000) (-5270617747/10000000000) pt207.1 hd36.1 (by norm_num)) (imul_nx (-73207641/10000000000) (73207641/10000000000) pt207.2 hd36.2 (by norm_num)) (by norm_num))
  have hs36 : (-4271777037/5000000000) ≤ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ≤ (-8452427481/10000000000) := sin_encl2 _ (4257/1024) (iadd (-4271777037/5000000000) (-8452427481/10000000000) (imul_py (-8498148441/10000000000) (-4248916557/5000000000) pt207.2 hd36.1 (by norm_num)) (imul_nx (-45405633/10000000000) (45405633/10000000000) pt207.1 hd36.2 (by norm_num)) (by norm_num))
  have hr36 : (-99538913/1250000000) ≤ rr 36 σ t ∧ rr 36 σ t ≤ (-188270481/2500000000) := imul_px (-99538913/1250000000) (-188270481/2500000000) hp36 hc36 (by norm_num)
  have hi36 : (-636536489/5000000000) ≤ ii 36 σ t ∧ ii 36 σ t ≤ (-612359831/5000000000) := imul_px (-636536489/5000000000) (-612359831/5000000000) hp36 hs36 (by norm_num)
  have hS36 : (-20232586433/5000000000) ≤ SR 36 σ t ∧ SR 36 σ t ≤ (-7733474017/2000000000) := SR_step 35 hS35 hr36 (by norm_num)
  have hI36 : (495526561/400000000) ≤ SI 36 σ t ∧ SI 36 σ t ≤ (14050589543/10000000000) := SI_step 35 hI35 hi36 (by norm_num)
  have hL37 := logb37
  have hp37 : (299413/2097152) ≤ (((37:ℕ)):ℝ)^(-σ) ∧ (((37:ℕ)):ℝ)^(-σ) ≤ (615961/4194304) := rpow_mid 37 (by norm_num) rp171 rp172 h1 h2
  have hx37 : (2191925/524288) ≤ t * Real.log (((37:ℕ)):ℝ) ∧ t * Real.log (((37:ℕ)):ℝ) ≤ (2201035/524288) := imul_nn (2191925/524288) (2201035/524288) hT hL37 (by norm_num)
  have hd37 := dtrig _ (2145/512) (4555/524288) (by norm_num) hx37
  have hc37 : (-126738167/250000000) ≤ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ≤ (-4918800523/10000000000) := cos_encl2 _ (2145/512) (isub (-126738167/250000000) (-4918800523/10000000000) (imul_py (-998851569/2000000000) (-2497034679/5000000000) pt208.1 hd37.1 (by norm_num)) (imul_nx (-15053767/2000000000) (15053767/2000000000) pt208.2 hd37.2 (by norm_num)) (by norm_num))
  have hs37 : (-4353478357/5000000000) ≤ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ≤ (-861984979/1000000000) := sin_encl2 _ (2145/512) (iadd (-4353478357/5000000000) (-861984979/1000000000) (imul_py (-541472921/625000000) (-1082904971/1250000000) pt208.2 hd37.1 (by norm_num)) (imul_nx (-21694989/5000000000) (21694989/5000000000) pt208.1 hd37.2 (by norm_num)) (by norm_num))
  have hr37 : (-744493181/10000000000) ≤ rr 37 σ t ∧ rr 37 σ t ≤ (-702263269/10000000000) := imul_px (-744493181/10000000000) (-702263269/10000000000) hp37 hc37 (by norm_num)
  have hi37 : (-1278673593/10000000000) ≤ ii 37 σ t ∧ ii 37 σ t ≤ (-615333339/5000000000) := imul_px (-1278673593/10000000000) (-615333339/5000000000) hp37 hs37 (by norm_num)
  have hS37 : (-41209666047/10000000000) ≤ SR 37 σ t ∧ SR 37 σ t ≤ (-19684816677/5000000000) := SR_step 36 hS36 hr37 (by norm_num)
  have hI37 : (43396447/39062500) ≤ SI 37 σ t ∧ SI 37 σ t ≤ (2563984573/2000000000) := SI_step 36 hI36 hi37 (by norm_num)
  have hL38 := logb38
  have hp38 : (590279/4194304) ≤ (((38:ℕ)):ℝ)^(-σ) ∧ (((38:ℕ)):ℝ)^(-σ) ≤ (2429183/16777216) := rpow_mid 38 (by norm_num) rp210 rp211 h1 h2
  have hx38 : (4416227/1048576) ≤ t * Real.log (((38:ℕ)):ℝ) ∧ t * Real.log (((38:ℕ)):ℝ) ≤ (4434205/1048576) := imul_nn (4416227/1048576) (4434205/1048576) hT hL38 (by norm_num)
  have hd38 := dtrig _ (8643/2048) (8989/1048576) (by norm_num) hx38
  have hc38 : (-4800981649/10000000000) ≤ Real.cos (t * Real.log (((38:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((38:ℕ)):ℝ)) ≤ (-290606653/625000000) := cos_encl2 _ (8643/2048) (isub (-4800981649/10000000000) (-290606653/625000000) (imul_py (-2362715433/5000000000) (-4725257231/10000000000) pt209.1 hd38.1 (by norm_num)) (imul_nx (-75550783/10000000000) (75550783/10000000000) pt209.2 hd38.2 (by norm_num)) (by norm_num))
  have hs38 : (-4426792409/5000000000) ≤ Real.sin (t * Real.log (((38:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((38:ℕ)):ℝ)) ≤ (-877224273/1000000000) := sin_encl2 _ (8643/2048) (iadd (-4426792409/5000000000) (-877224273/1000000000) (imul_py (-8813075691/10000000000) (-8812751857/10000000000) pt209.2 hd38.1 (by norm_num)) (imul_nx (-40509127/10000000000) (40509127/10000000000) pt209.1 hd38.2 (by norm_num)) (by norm_num))
  have hr38 : (-139027393/2000000000) ≤ rr 38 σ t ∧ rr 38 σ t ≤ (-654369371/10000000000) := imul_px (-139027393/2000000000) (-654369371/10000000000) hp38 hc38 (by norm_num)
  have hi38 : (-160239471/1250000000) ≤ ii 38 σ t ∧ ii 38 σ t ≤ (-4938193/40000000) := imul_px (-160239471/1250000000) (-4938193/40000000) hp38 hs38 (by norm_num)
  have hS38 : (-10476200753/2500000000) ≤ SR 38 σ t ∧ SR 38 σ t ≤ (-1600960109/400000000) := SR_step 37 hS37 hr38 (by norm_num)
  have hI38 : (1228446833/1250000000) ≤ SI 38 σ t ∧ SI 38 σ t ≤ (2317074923/2000000000) := SI_step 37 hI37 hi38 (by norm_num)
  have hL39 := logb39
  have hp39 : (2328285/16777216) ≤ (((39:ℕ)):ℝ)^(-σ) ∧ (((39:ℕ)):ℝ)^(-σ) ≤ (598973/4194304) := rpow_mid 39 (by norm_num) rp213 rp214 h1 h2
  have hx39 : (4447763/1048576) ≤ t * Real.log (((39:ℕ)):ℝ) ∧ t * Real.log (((39:ℕ)):ℝ) ≤ (4466157/1048576) := imul_nn (4447763/1048576) (4466157/1048576) hT hL39 (by norm_num)
  have hd39 := dtrig _ (8705/2048) (9197/1048576) (by norm_num) hx39
  have hc39 : (-2267511201/5000000000) ≤ Real.cos (t * Real.log (((39:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((39:ℕ)):ℝ)) ≤ (-17100839/39062500) := cos_encl2 _ (8705/2048) (isub (-2267511201/5000000000) (-17100839/39062500) (imul_py (-4456504303/10000000000) (-4456332883/10000000000) pt212.1 hd39.1 (by norm_num)) (imul_nx (-78518099/10000000000) (78518099/10000000000) pt212.2 hd39.2 (by norm_num)) (by norm_num))
  have hs39 : (-8991158421/10000000000) ≤ Real.sin (t * Real.log (((39:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((39:ℕ)):ℝ)) ≤ (-8912638593/10000000000) := sin_encl2 _ (8705/2048) (iadd (-8991158421/10000000000) (-8912638593/10000000000) (imul_py (-8952070677/10000000000) (-8951726337/10000000000) pt212.2 hd39.1 (by norm_num)) (imul_nx (-305373/78125000) (305373/78125000) pt212.1 hd39.2 (by norm_num)) (by norm_num))
  have hr39 : (-161907433/2500000000) ≤ rr 39 σ t ∧ rr 39 σ t ≤ (-151884563/2500000000) := imul_px (-161907433/2500000000) (-151884563/2500000000) hp39 hc39 (by norm_num)
  have hi39 : (-160499249/1250000000) ≤ ii 39 σ t ∧ ii 39 σ t ≤ (-309216421/2500000000) := imul_px (-160499249/1250000000) (-309216421/2500000000) hp39 hs39 (by norm_num)
  have hS39 : (-5319054093/1250000000) ≤ SR 39 σ t ∧ SR 39 σ t ≤ (-40631540977/10000000000) := SR_step 38 hS38 hr39 (by norm_num)
  have hI39 : (16686681/19531250) ≤ SI 39 σ t ∧ SI 39 σ t ≤ (10348508931/10000000000) := SI_step 38 hI38 hi39 (by norm_num)
  have e1 := imul_nx (18728600919/10000000000) (19946452849/10000000000) hM hS39 (by norm_num)
  have e2 := imul_nn (618241531/625000000) (12030141633/10000000000) hT hI39 (by norm_num)
  have e3 := icmul (-6314389887/2500000000) (-5923497957/2500000000) (((39:ℕ)):ℝ) (by positivity) hr39 (by norm_num)
  have hPR : (3362905867/10000000000) ≤ PRe 39 σ t ∧ PRe 39 σ t ≤ (4141301327/5000000000) := iadd (3362905867/10000000000) (4141301327/5000000000) (iadd (5724093083/2000000000) (15988297241/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-9893440613/2000000000) (-47043706037/10000000000) hT hS39 (by norm_num)
  have f2 := imul_py (-2425431781/5000000000) (-984514179/2500000000) hM hI39 (by norm_num)
  have f3 := icmul (-6259470711/1250000000) (-12059440419/2500000000) (((39:ℕ)):ℝ) (by positivity) hi39 (by norm_num)
  have hPI : (2708615327/10000000000) ≤ PIm 39 σ t ∧ PIm 39 σ t ≤ (7882923213/10000000000) := isub (2708615327/10000000000) (7882923213/10000000000) (isub (-45529146349/10000000000) (-1687713699/400000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3362905867/10000000000)^2 ≤ PRe 39 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (2708615327/10000000000)^2 ≤ PIm 39 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 39 σ t (17/32) (69/128) (93/80) (598973/4194304) (3362905867/10000000000) (2708615327/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp39.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx6 (σ t : ℝ) (h1 : (69/128) ≤ σ) (h2 : σ ≤ (35/64)) (h3 : (369/320) ≤ t) (h4 : t ≤ (741/640)) : ZC σ t := by
  refine ⟨15, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (369/320) ≤ t ∧ t ≤ (741/640) := ⟨h3, h4⟩
  have hM : (-59/128) ≤ σ - 1 ∧ σ - 1 ≤ (-29/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (721649/1048576) := rpow_mid 2 (by norm_num) rp83 rp84 h1 h2
  have hx2 : (837841/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (841519/1048576) := imul_nn (837841/1048576) (841519/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (205/256) (1839/1048576) (by norm_num) hx2
  have hc2 : (1737214833/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (871756401/1250000000) := cos_encl2 _ (205/256) (isub (1737214833/2500000000) (871756401/1250000000) (imul_nn (1740362479/2500000000) (435091289/625000000) pt109.1 hd2.1 (by norm_num)) (imul_px (-1573823/1250000000) (1573823/1250000000) pt109.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (179169541/250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (17978027/25000000) := sin_encl2 _ (205/256) (iadd (179169541/250000000) (17978027/25000000) (imul_nn (7178990699/10000000000) (7179001741/10000000000) pt109.2 hd2.1 (by norm_num)) (imul_px (-12209059/10000000000) (12209059/10000000000) pt109.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2378250761/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4799668389/10000000000) := imul_nn (2378250761/5000000000) (4799668389/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (4905669571/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (989824311/2000000000) := imul_nn (4905669571/10000000000) (989824311/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (7378250761/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14799668389/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4905669571/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (989824311/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9279441/16777216) := rpow_mid 3 (by norm_num) rp85 rp86 h1 h2
  have hx3 : (1328375/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1334025/1048576) := imul_nn (1328375/1048576) (1334025/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (325/256) (2825/1048576) (by norm_num) hx3
  have hc3 : (588309351/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2993013353/10000000000) := cos_encl2 _ (325/256) (isub (588309351/2000000000) (2993013353/10000000000) (imul_nn (2967274669/10000000000) (2967285439/10000000000) pt110.1 hd3.1 (by norm_num)) (imul_px (-12863957/5000000000) (12863957/5000000000) pt110.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9541589779/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (597350809/625000000) := sin_encl2 _ (325/256) (iadd (9541589779/10000000000) (597350809/625000000) (imul_nn (298424501/312500000) (9549618691/10000000000) pt110.2 hd3.1 (by norm_num)) (imul_px (-7994253/10000000000) (7994253/10000000000) pt110.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1613057933/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (331085811/2000000000) := imul_nn (1613057933/10000000000) (331085811/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (2616163939/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1057258909/2000000000) := imul_nn (2616163939/5000000000) (1057258909/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (3273911891/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (4113774361/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (10137997449/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (102354161/100000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3973215/8388608) := rpow_mid 4 (by norm_num) rp87 rp88 h1 h2
  have hx4 : (838111/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (841761/524288) := imul_nn (838111/524288) (841761/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3281/2048) (1825/524288) (by norm_num) hx4
  have hc4 : (-21705361/625000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-55539931/2000000000) := cos_encl2 _ (3281/2048) (isub (-21705361/625000000) (-55539931/2000000000) (imul_py (-312493663/10000000000) (-39061471/1250000000) pt111.1 hd4.1 (by norm_num)) (imul_px (-34792113/10000000000) (34792113/10000000000) pt111.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4996983937/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2499050989/2500000000) := sin_encl2 _ (3281/2048) (iadd (4996983937/5000000000) (2499050989/2500000000) (imul_nn (9995055637/10000000000) (9995116193/10000000000) pt111.2 hd4.1 (by norm_num)) (imul_nx (-1087763/10000000000) (1087763/10000000000) pt111.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-10280617/625000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-130113879/10000000000) := imul_px (-10280617/625000000) (-130113879/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (468259111/1000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (23673217/50000000) := imul_nn (468259111/1000000000) (23673217/50000000) hp4 hs4 (by norm_num)
  have hS4 : (16205069583/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3264996713/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14820588559/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (29940119/20000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1761455/4194304) := rpow_mid 5 (by norm_num) rp89 rp90 h1 h2
  have hx5 : (973017/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (977191/524288) := imul_nn (973017/524288) (977191/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3809/2048) (2087/524288) (by norm_num) hx5
  have hc5 : (-2888734967/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2812402759/10000000000) := cos_encl2 _ (3809/2048) (isub (-2888734967/10000000000) (-2812402759/10000000000) (imul_py (-712645039/2500000000) (-285055757/1000000000) pt112.1 hd5.1 (by norm_num)) (imul_px (-38154811/10000000000) (38154811/10000000000) pt112.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9573679583/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9596449773/10000000000) := sin_encl2 _ (3809/2048) (iadd (9573679583/10000000000) (9596449773/10000000000) (imul_nn (9585026707/10000000000) (9585102649/10000000000) pt112.2 hd5.1 (by norm_num)) (imul_nx (-2836781/2500000000) (2836781/2500000000) pt112.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-303290883/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-583173967/5000000000) := imul_px (-303290883/2500000000) (-583173967/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (3970356441/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2015079789/5000000000) := imul_nn (3970356441/10000000000) (2015079789/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (14991906051/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (15158635631/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (3758189/2000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9500109539/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6386279/16777216) := rpow_mid 6 (by norm_num) rp91 rp92 h1 h2
  have hx6 : (1083233/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1087647/524288) := imul_nn (1083233/524288) (1087647/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (265/128) (2207/524288) (by norm_num) hx6
  have hc6 : (-2413480303/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-950602929/2000000000) := cos_encl2 _ (265/128) (isub (-2413480303/5000000000) (-950602929/2000000000) (imul_py (-2395004423/5000000000) (-957993281/2000000000) pt113.1 hd6.1 (by norm_num)) (imul_px (-461897/125000000) (461897/125000000) pt113.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4378951387/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (2199576953/2500000000) := sin_encl2 _ (265/128) (iadd (4378951387/5000000000) (2199576953/2500000000) (imul_nn (1755613281/2000000000) (8778144181/10000000000) pt113.2 hd6.1 (by norm_num)) (imul_nx (-20163631/10000000000) (20163631/10000000000) pt113.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-459347921/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-35681861/200000000) := imul_px (-459347921/2500000000) (-35681861/200000000) hp6 hc6 (by norm_num)
  have hi6 : (32873691/100000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3349092509/10000000000) := imul_nn (32873691/100000000) (3349092509/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (13154514367/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (13374542581/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (220783141/100000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22349311587/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2938525/8388608) := rpow_mid 7 (by norm_num) rp93 rp94 h1 h2
  have hx7 : (588219/262144) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (590661/262144) := imul_nn (588219/262144) (590661/262144) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4605/2048) (1221/262144) (by norm_num) hx7
  have hc7 : (-252264617/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-6233980429/10000000000) := cos_encl2 _ (4605/2048) (isub (-252264617/400000000) (-6233980429/10000000000) (imul_py (-195947873/312500000) (-3135131959/5000000000) pt114.1 hd7.1 (by norm_num)) (imul_px (-36283489/10000000000) (36283489/10000000000) pt114.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (7760635269/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (781913099/1000000000) := sin_encl2 _ (4605/2048) (iadd (7760635269/10000000000) (781913099/1000000000) (imul_nn (7789840879/10000000000) (389496269/500000000) pt114.2 hd7.1 (by norm_num)) (imul_nx (-2920561/1000000000) (2920561/1000000000) pt114.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-2209204089/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-2150811117/10000000000) := imul_px (-2209204089/10000000000) (-2150811117/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (669382139/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2739037501/10000000000) := imul_nn (669382139/2500000000) (2739037501/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (5472655139/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1402966433/1250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (773620083/312500000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (784010909/312500000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5468877/16777216) := rpow_mid 8 (by norm_num) rp95 rp96 h1 h2
  have hx8 : (1257167/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1262385/524288) := imul_nn (1257167/524288) (1262385/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4921/2048) (2609/524288) (by norm_num) hx8
  have hc8 : (-3713272861/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1471887303/2000000000) := cos_encl2 _ (4921/2048) (isub (-3713272861/5000000000) (-1471887303/2000000000) (imul_py (-924129611/1250000000) (-7392945349/10000000000) pt115.1 hd8.1 (by norm_num)) (imul_px (-16754417/5000000000) (16754417/5000000000) pt115.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (6696848383/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (6770511293/10000000000) := sin_encl2 _ (4921/2048) (iadd (6696848383/10000000000) (6770511293/10000000000) (imul_nn (134672763/200000000) (3366860763/5000000000) pt115.2 hd8.1 (by norm_num)) (imul_nx (-36789767/10000000000) (36789767/10000000000) pt115.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2420834607/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-147518679/625000000) := imul_px (-2420834607/10000000000) (-147518679/625000000) hp8 hc8 (by norm_num)
  have hi8 : (536948841/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (441397351/2000000000) := imul_nn (536948841/2500000000) (441397351/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (8524475671/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (44317163/50000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1345181901/500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (27295335843/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5045083/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5132439/16777216) := rpow_mid 9 (by norm_num) rp97 rp98 h1 h2
  have hx9 : (1328375/524288) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1334025/524288) := imul_nn (1328375/524288) (1334025/524288) hT hL9 (by norm_num)
  have hd9 := dtrig _ (325/128) (2825/524288) (by norm_num) hx9
  have hc9 : (-8269580251/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4104193497/5000000000) := cos_encl2 _ (325/128) (isub (-8269580251/10000000000) (-4104193497/5000000000) (imul_py (-329561737/400000000) (-411946191/500000000) pt116.1 hd9.1 (by norm_num)) (imul_px (-15268413/5000000000) (15268413/5000000000) pt116.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (2811406259/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (2855841503/5000000000) := sin_encl2 _ (325/128) (iadd (2811406259/5000000000) (2855841503/5000000000) (imul_nn (2833603313/5000000000) (2833644449/5000000000) pt116.2 hd9.1 (by norm_num)) (imul_nx (-11098527/2500000000) (11098527/2500000000) pt116.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-158112929/625000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-617086793/2500000000) := imul_px (-158112929/625000000) (-617086793/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (1690838089/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1747302093/10000000000) := imul_nn (1690838089/10000000000) (1747302093/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (5994668807/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1598771357/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (28594476109/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (1815164871/625000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2381303/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4849061/16777216) := rpow_mid 10 (by norm_num) rp99 rp100 h1 h2
  have hx10 : (2784145/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2795631/1048576) := imul_nn (2784145/1048576) (2795631/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5449/2048) (5743/1048576) (by norm_num) hx10
  have hc10 : (-4445452241/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-1105012071/1250000000) := cos_encl2 _ (5449/2048) (isub (-4445452241/5000000000) (-1105012071/1250000000) (imul_py (-8865567011/10000000000) (-8865434039/10000000000) pt117.1 hd10.1 (by norm_num)) (imul_px (-25337471/10000000000) (25337471/10000000000) pt117.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (2288786903/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2337377879/5000000000) := sin_encl2 _ (5449/2048) (iadd (2288786903/5000000000) (2337377879/5000000000) (imul_nn (578266261/1250000000) (1156549869/2500000000) pt117.2 hd10.1 (by norm_num)) (imul_nx (-24278141/5000000000) (24278141/5000000000) pt117.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-642426881/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-627367153/2500000000) := imul_px (-642426881/2500000000) (-627367153/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (1299451617/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1351128569/10000000000) := imul_nn (1299451617/10000000000) (1351128569/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (3424961283/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (242851051/625000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (14946963863/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (6078753301/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1130181/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4606217/16777216) := rpow_mid 11 (by norm_num) rp101 rp102 h1 h2
  have hx11 : (362375/131072) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (363897/131072) := imul_nn (362375/131072) (363897/131072) hT hL11 (by norm_num)
  have hd11 := dtrig _ (2837/1024) (761/131072) (by norm_num) hx11
  have hc11 : (-934039901/1000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-185962679/200000000) := cos_encl2 _ (2837/1024) (isub (-934039901/1000000000) (-185962679/200000000) (imul_py (-4659672509/5000000000) (-4659593971/5000000000) pt118.1 hd11.1 (by norm_num)) (imul_px (-2631749/1250000000) (2631749/1250000000) pt118.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (893024377/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (3680374291/10000000000) := sin_encl2 _ (2837/1024) (iadd (893024377/2500000000) (3680374291/10000000000) (imul_nn (3626205339/10000000000) (181313323/500000000) pt118.2 hd11.1 (by norm_num)) (imul_nx (-54107831/10000000000) (54107831/10000000000) pt118.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2564424557/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2505439359/10000000000) := imul_px (-2564424557/10000000000) (-2505439359/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (192504727/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (505226929/5000000000) := imul_nn (192504727/2000000000) (505226929/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (430268363/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1380177457/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (30856451361/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (31404220363/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2155323/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4395153/16777216) := rpow_mid 12 (by norm_num) rp103 rp104 h1 h2
  have hx12 : (751077/262144) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (754203/262144) := imul_nn (751077/262144) (754203/262144) hT hL12 (by norm_num)
  have hd12 := dtrig _ (735/256) (1563/262144) (by norm_num) hx12
  have hc12 : (-9652309219/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9620273557/10000000000) := cos_encl2 _ (735/256) (isub (-9652309219/10000000000) (-9620273557/10000000000) (imul_py (-1204547129/1250000000) (-602262859/625000000) pt119.1 hd12.1 (by norm_num)) (imul_px (-15932187/10000000000) (15932187/10000000000) pt119.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (1307309581/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1364788993/5000000000) := sin_encl2 _ (735/256) (iadd (1307309581/5000000000) (1364788993/5000000000) (imul_nn (106882993/400000000) (2672122323/10000000000) pt119.2 hd12.1 (by norm_num)) (imul_nx (-57455663/10000000000) (57455663/10000000000) pt119.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-1264315123/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2471780403/10000000000) := imul_px (-1264315123/5000000000) (-2471780403/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (83973241/1250000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (715071731/10000000000) := imul_nn (83973241/1250000000) (715071731/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-20851169/125000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-545801473/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (31528237289/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (16059646047/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4126025/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (526193/2097152) := rpow_mid 13 (by norm_num) rp105 rp106 h1 h2
  have hx13 : (775345/262144) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (778575/262144) := imul_nn (775345/262144) (778575/262144) hT hL13 (by norm_num)
  have hd13 := dtrig _ (3035/1024) (1615/262144) (by norm_num) hx13
  have hc13 : (-2463343803/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-983140513/1000000000) := cos_encl2 _ (3035/1024) (isub (-2463343803/2500000000) (-983140513/1000000000) (imul_py (-2460620891/2500000000) (-4921148389/5000000000) pt120.1 hd13.1 (by norm_num)) (imul_px (-85091/78125000) (85091/78125000) pt120.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (1707242769/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (1828550209/10000000000) := sin_encl2 _ (3035/1024) (iadd (1707242769/10000000000) (1828550209/10000000000) (imul_nn (1767879713/10000000000) (353582653/2000000000) pt120.2 hd13.1 (by norm_num)) (imul_nx (-3789809/625000000) (3789809/625000000) pt120.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2472294361/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-483567993/2000000000) := imul_px (-2472294361/10000000000) (-483567993/2000000000) hp13 hc13 (by norm_num)
  have hi13 : (52482831/1250000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (229399281/5000000000) := imul_nn (52482831/1250000000) (229399281/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-4140387881/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-3509442911/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (31948099937/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1018065333/312500000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3962149/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4044693/16777216) := rpow_mid 14 (by norm_num) rp107 rp108 h1 h2
  have hx14 : (398865/131072) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (400495/131072) := imul_nn (398865/131072) (400495/131072) hT hL14 (by norm_num)
  have hd14 := dtrig _ (6245/2048) (815/131072) (by norm_num) hx14
  have hc14 : (-9963185231/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9951533621/10000000000) := cos_encl2 _ (6245/2048) (isub (-9963185231/10000000000) (-9951533621/10000000000) (imul_py (-9957455673/10000000000) (-9957263179/10000000000) pt121.1 hd14.1 (by norm_num)) (imul_px (-2864779/5000000000) (2864779/5000000000) pt121.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (17190413/200000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (983368519/10000000000) := sin_encl2 _ (6245/2048) (iadd (17190413/200000000) (983368519/10000000000) (imul_nn (921435677/10000000000) (230363373/2500000000) pt121.2 hd14.1 (by norm_num)) (imul_nx (-61915027/10000000000) (61915027/10000000000) pt121.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-2401949499/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-146886181/625000000) := imul_px (-2401949499/10000000000) (-146886181/625000000) hp14 hc14 (by norm_num)
  have hi14 : (202986531/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (237072931/10000000000) := imul_nn (202986531/10000000000) (237072931/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-327116869/500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-5859621807/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (8037771617/2500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (32815163587/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3815441/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (974257/4194304) := rpow_mid 15 (by norm_num) rp215 rp216 h1 h2
  have hx15 : (3274071/1048576) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (3287721/1048576) := imul_nn (3274071/1048576) (3287721/1048576) hT hL15 (by norm_num)
  have hd15 := dtrig _ (801/256) (6825/1048576) (by norm_num) hx15
  have hc15 : (-10000021001/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-2499539441/2500000000) := cos_encl2 _ (801/256) (isub (-10000021001/10000000000) (-2499539441/2500000000) (imul_py (-9999195287/10000000000) (-4999491739/5000000000) pt122.1 hd15.1 (by norm_num)) (imul_px (-412857/5000000000) (412857/5000000000) pt122.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (61774909/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (47985917/2500000000) := sin_encl2 _ (801/256) (iadd (61774909/10000000000) (47985917/2500000000) (imul_nn (15857243/1250000000) (126860633/10000000000) pt122.2 hd15.1 (by norm_num)) (imul_nx (-13016607/2000000000) (13016607/2000000000) pt122.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-92912583/400000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-2273761097/10000000000) := imul_px (-92912583/400000000) (-2273761097/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (7024363/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (22292431/5000000000) := imul_nn (7024363/5000000000) (22292431/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (-1773030391/2000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-1016672863/1250000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (16082567597/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (32859748449/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have e1 := imul_nx (460679891/1250000000) (204314049/500000000) hM hS15 (by norm_num)
  have e2 := imul_nn (463630269/125000000) (19022713751/5000000000) hT hI15 (by norm_num)
  have e3 := icmul (-278737749/80000000) (-6821283291/2000000000) (((15:ℕ)):ℝ) (by positivity) hr15 (by norm_num)
  have hPR : (5933642023/10000000000) ≤ PRe 15 σ t ∧ PRe 15 σ t ≤ (8025292027/10000000000) := iadd (5933642023/10000000000) (8025292027/10000000000) (iadd (5096982581/1250000000) (21065854241/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-2566045937/2500000000) (-9378807161/10000000000) hT hS15 (by norm_num)
  have f2 := imul_py (-15146290301/10000000000) (-3643706721/2500000000) hM hI15 (by norm_num)
  have f3 := icmul (21073089/1000000000) (66877293/1000000000) (((15:ℕ)):ℝ) (by positivity) hi15 (by norm_num)
  have hPI : (1820935103/5000000000) ≤ PIm 15 σ t ∧ PIm 15 σ t ≤ (22227009/40000000) := isub (1820935103/5000000000) (22227009/40000000) (isub (67353799/156250000) (288374157/500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (5933642023/10000000000)^2 ≤ PRe 15 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1820935103/5000000000)^2 ≤ PIm 15 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 15 σ t (69/128) (35/64) (741/640) (974257/4194304) (5933642023/10000000000) (1820935103/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp15.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx7 (σ t : ℝ) (h1 : (69/128) ≤ σ) (h2 : σ ≤ (35/64)) (h3 : (741/640) ≤ t) (h4 : t ≤ (93/80)) : ZC σ t := by
  refine ⟨15, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (741/640) ≤ t ∧ t ≤ (93/80) := ⟨h3, h4⟩
  have hM : (-59/128) ≤ σ - 1 ∧ σ - 1 ≤ (-29/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (721649/1048576) := rpow_mid 2 (by norm_num) rp83 rp84 h1 h2
  have hx2 : (420759/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (422505/524288) := imul_nn (420759/524288) (422505/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1647/2048) (873/524288) (by norm_num) hx2
  have hc2 : (692487937/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (347443791/500000000) := cos_encl2 _ (1647/2048) (isub (692487937/1000000000) (347443791/500000000) (imul_nn (3468436393/5000000000) (1734220601/2500000000) pt173.1 hd2.1 (by norm_num)) (imul_px (-1499177/1250000000) (1499177/1250000000) pt173.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3595596559/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (288572181/400000000) := sin_encl2 _ (1647/2048) (iadd (3595596559/5000000000) (288572181/400000000) (imul_nn (1800685957/2500000000) (1440550763/2000000000) pt173.2 hd2.1 (by norm_num)) (imul_px (-1155071/1000000000) (1155071/1000000000) pt173.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4740087213/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4782342231/10000000000) := imul_nn (4740087213/10000000000) (4782342231/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (4922379253/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2482507537/5000000000) := imul_nn (4922379253/10000000000) (2482507537/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (14740087213/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14782342231/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4922379253/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2482507537/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9279441/16777216) := rpow_mid 3 (by norm_num) rp85 rp86 h1 h2
  have hx3 : (1333465/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1339175/1048576) := imul_nn (1333465/1048576) (1339175/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1305/1024) (2855/1048576) (by norm_num) hx3
  have hc3 : (2894570157/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (736665381/2500000000) := cos_encl2 _ (1305/1024) (isub (2894570157/10000000000) (736665381/2500000000) (imul_nn (2920610427/10000000000) (1460310627/5000000000) pt174.1 hd3.1 (by norm_num)) (imul_px (-2604027/1000000000) (2604027/1000000000) pt174.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4778002973/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (598246599/625000000) := sin_encl2 _ (1305/1024) (iadd (4778002973/5000000000) (598246599/625000000) (imul_nn (9563958039/10000000000) (9563993491/10000000000) pt174.2 hd3.1 (by norm_num)) (imul_px (-7952093/10000000000) (7952093/10000000000) pt174.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (317459469/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1629791961/10000000000) := imul_nn (317459469/2000000000) (1629791961/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (5240233281/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5294221897/10000000000) := imul_nn (5240233281/10000000000) (5294221897/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (8163692279/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1025758387/625000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (5081306267/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10259236971/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3973215/8388608) := rpow_mid 4 (by norm_num) rp87 rp88 h1 h2
  have hx4 : (420759/262144) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (422505/262144) := imul_nn (420759/262144) (422505/262144) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1647/1024) (873/262144) (by norm_num) hx4
  have hc4 : (-40921127/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-6853033/200000000) := cos_encl2 _ (1647/1024) (isub (-40921127/1000000000) (-6853033/200000000) (imul_py (-375932503/10000000000) (-375930417/10000000000) pt175.1 hd4.1 (by norm_num)) (imul_px (-33278767/10000000000) (33278767/10000000000) pt175.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (2497905971/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4997091591/5000000000) := sin_encl2 _ (1647/1024) (iadd (2497905971/2500000000) (4997091591/5000000000) (imul_nn (4996437913/5000000000) (249823281/250000000) pt175.2 hd4.1 (by norm_num)) (imul_nx (-625971/5000000000) (625971/5000000000) pt175.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-193820519/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-802733/50000000) := imul_px (-193820519/10000000000) (-802733/50000000) hp4 hc4 (by norm_num)
  have hi4 : (4681492853/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4733686273/10000000000) := imul_nn (4681492853/10000000000) (4733686273/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (16133564039/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2031448449/1250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14844105387/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3748230811/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1761455/4194304) := rpow_mid 5 (by norm_num) rp89 rp90 h1 h2
  have hx5 : (15265/8192) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (15327/8192) := imul_nn (15265/8192) (15327/8192) hT hL5 (by norm_num)
  have hd5 := dtrig _ (239/128) (31/8192) (by norm_num) hx5
  have hc5 : (-2956898231/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2884493773/10000000000) := cos_encl2 _ (239/128) (isub (-2956898231/10000000000) (-2884493773/10000000000) (imul_py (-2920706459/10000000000) (-584137109/2000000000) pt176.1 hd5.1 (by norm_num)) (imul_px (-9047943/2500000000) (9047943/2500000000) pt176.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (597052907/625000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (191500399/200000000) := sin_encl2 _ (239/128) (iadd (597052907/625000000) (191500399/200000000) (imul_nn (9563898991/10000000000) (9563967471/10000000000) pt176.2 hd5.1 (by norm_num)) (imul_nx (-11052479/10000000000) (11052479/10000000000) pt176.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-1241789621/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1196245219/10000000000) := imul_px (-1241789621/10000000000) (-1196245219/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (990429159/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (502644979/1250000000) := imul_nn (990429159/2500000000) (502644979/1250000000) hp5 hs5 (by norm_num)
  have hS5 : (7445887209/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (15055342373/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (18805822023/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (4753520769/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6386279/16777216) := rpow_mid 6 (by norm_num) rp91 rp92 h1 h2
  have hx6 : (2175067/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2184101/1048576) := imul_nn (2175067/1048576) (2184101/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4257/2048) (4517/1048576) (by norm_num) hx6
  have hc6 : (-980069977/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-120625547/250000000) := cos_encl2 _ (4257/2048) (isub (-980069977/2000000000) (-120625547/250000000) (imul_py (-2431354221/5000000000) (-4862663323/10000000000) pt177.1 hd6.1 (by norm_num)) (imul_px (-37641443/10000000000) (37641443/10000000000) pt177.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (871705301/1000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4379514361/5000000000) := sin_encl2 _ (4257/2048) (iadd (871705301/1000000000) (4379514361/5000000000) (imul_nn (1092250041/1250000000) (2184520351/2500000000) pt177.2 hd6.1 (by norm_num)) (imul_nx (-10473659/5000000000) (10473659/5000000000) pt177.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-466331863/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1811121709/10000000000) := imul_px (-466331863/2500000000) (-1811121709/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (81800893/250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3334140849/10000000000) := imul_nn (81800893/250000000) (3334140849/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (6513223483/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1655527583/1250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (22077857743/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (893928957/400000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2938525/8388608) := rpow_mid 7 (by norm_num) rp93 rp94 h1 h2
  have hx7 : (1180973/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1186003/524288) := imul_nn (1180973/524288) (1186003/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4623/2048) (2515/524288) (by norm_num) hx7
  have hc7 : (-6375657341/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1260275951/2000000000) := cos_encl2 _ (4623/2048) (isub (-6375657341/10000000000) (-1260275951/2000000000) (imul_py (-6338555013/10000000000) (-6338482083/10000000000) pt178.1 hd7.1 (by norm_num)) (imul_px (-4637791/1250000000) (4637791/1250000000) pt178.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (7704019951/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (776492081/1000000000) := sin_encl2 _ (4623/2048) (iadd (7704019951/10000000000) (776492081/1000000000) (imul_nn (1546885177/2000000000) (1933628719/2500000000) pt178.2 hd7.1 (by norm_num)) (imul_nx (-15202967/5000000000) (15202967/5000000000) pt178.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-558347359/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-434812967/2000000000) := imul_px (-558347359/2500000000) (-434812967/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (2657995473/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (340005963/1250000000) := imul_nn (2657995473/10000000000) (340005963/1250000000) hp7 hs7 (by norm_num)
  have hS7 : (1079305753/1000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (11070155829/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (772995413/312500000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (25068271629/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5468877/16777216) := rpow_mid 8 (by norm_num) rp95 rp96 h1 h2
  have hx8 : (2524555/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2535029/1048576) := imul_nn (2524555/1048576) (2535029/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4941/2048) (5237/1048576) (by norm_num) hx8
  have hc8 : (-936463873/1250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7425080627/10000000000) := cos_encl2 _ (4941/2048) (isub (-936463873/1250000000) (-7425080627/10000000000) (imul_py (-7458442317/10000000000) (-3729174647/5000000000) pt179.1 hd8.1 (by norm_num)) (imul_px (-33268667/10000000000) (33268667/10000000000) pt179.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (6623870493/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (6698454349/10000000000) := sin_encl2 _ (4941/2048) (iadd (6623870493/10000000000) (6698454349/10000000000) (imul_nn (6661120881/10000000000) (6661203961/10000000000) pt179.2 hd8.1 (by norm_num)) (imul_nx (-9312597/2500000000) (9312597/2500000000) pt179.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1221038279/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-595338017/2500000000) := imul_px (-1221038279/5000000000) (-595338017/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (212439009/1000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2183498319/10000000000) := imul_nn (212439009/1000000000) (2183498319/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (2087745243/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (8688803761/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (13430121653/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (6812942487/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5045083/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5132439/16777216) := rpow_mid 9 (by norm_num) rp97 rp98 h1 h2
  have hx9 : (1333775/524288) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1339377/524288) := imul_nn (1333775/524288) (1339377/524288) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5221/2048) (2801/524288) (by norm_num) hx9
  have hc9 : (-1040818199/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8266778249/10000000000) := cos_encl2 _ (5221/2048) (isub (-1040818199/1250000000) (-8266778249/10000000000) (imul_py (-8296721123/10000000000) (-4148301359/5000000000) pt180.1 hd9.1 (by norm_num)) (imul_px (-29824469/10000000000) (29824469/10000000000) pt180.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (5538105299/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (5626835161/10000000000) := sin_encl2 _ (5221/2048) (iadd (5538105299/10000000000) (5626835161/10000000000) (imul_nn (1116486079/2000000000) (1116502013/2000000000) pt180.2 hd9.1 (by norm_num)) (imul_nx (-5540637/1250000000) (5540637/1250000000) pt180.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-1273616771/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2485906029/10000000000) := imul_px (-1273616771/5000000000) (-2485906029/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (1665365749/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1721345677/10000000000) := imul_nn (1665365749/10000000000) (1721345677/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (580374743/1000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1550724433/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (5705121811/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (9271397/3200000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2381303/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4849061/16777216) := rpow_mid 10 (by norm_num) rp99 rp100 h1 h2
  have hx10 : (2795463/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2806841/1048576) := imul_nn (2795463/1048576) (2806841/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5471/2048) (5689/1048576) (by norm_num) hx10
  have hc10 : (-4469665569/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8890037741/10000000000) := cos_encl2 _ (5471/2048) (isub (-4469665569/5000000000) (-8890037741/10000000000) (imul_py (-8914750043/10000000000) (-2228654709/2500000000) pt181.1 hd10.1 (by norm_num)) (imul_px (-4916219/2000000000) (4916219/2000000000) pt181.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (896453113/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (572383171/1250000000) := sin_encl2 _ (5471/2048) (iadd (896453113/2000000000) (572383171/1250000000) (imul_nn (36245057/80000000) (566337351/1250000000) pt181.2 hd10.1 (by norm_num)) (imul_nx (-302291/62500000) (302291/62500000) pt181.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-1291852057/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-157727849/625000000) := imul_px (-1291852057/5000000000) (-157727849/625000000) hp10 hc10 (by norm_num)
  have hi10 : (1272396139/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (82716969/625000000) := imul_nn (1272396139/10000000000) (82716969/625000000) hp10 hs10 (by norm_num)
  have hS10 : (805010829/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (919813037/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (14899002597/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (30296587129/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1130181/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4606217/16777216) := rpow_mid 11 (by norm_num) rp101 rp102 h1 h2
  have hx11 : (1455383/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1461481/524288) := imul_nn (1455383/524288) (1461481/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5697/2048) (3049/524288) (by norm_num) hx11
  have hc11 : (-37519839/40000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-9338844273/10000000000) := cos_encl2 _ (5697/2048) (isub (-37519839/40000000) (-9338844273/10000000000) (imul_py (-9359481147/10000000000) (-2339830719/2500000000) pt182.1 hd11.1 (by norm_num)) (imul_px (-20478603/10000000000) (20478603/10000000000) pt182.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (433361213/1250000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (357580949/1000000000) := sin_encl2 _ (5697/2048) (iadd (433361213/1250000000) (357580949/1000000000) (imul_nn (3521319823/10000000000) (3521379371/10000000000) pt182.2 hd11.1 (by norm_num)) (imul_nx (-54430119/10000000000) (54430119/10000000000) pt182.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-515057207/2000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-503281801/2000000000) := imul_px (-515057207/2000000000) (-503281801/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (186834949/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (98174539/1000000000) := imul_nn (186834949/2000000000) (98174539/1000000000) hp11 hs11 (by norm_num)
  have hS11 : (644757281/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1162843143/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (30732179939/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (31278332519/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2155323/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4395153/16777216) := rpow_mid 12 (by norm_num) rp103 rp104 h1 h2
  have hx12 : (1508335/524288) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1514513/524288) := imul_nn (1508335/524288) (1514513/524288) hT hL12 (by norm_num)
  have hd12 := dtrig _ (369/128) (3089/524288) (by norm_num) hx12
  have hc12 : (-1936421157/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-301618237/312500000) := cos_encl2 _ (369/128) (isub (-1936421157/2000000000) (-301618237/312500000) (imul_py (-9667028579/10000000000) (-966686079/1000000000) pt183.1 hd12.1 (by norm_num)) (imul_px (-7538603/5000000000) (7538603/5000000000) pt183.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (62550363/250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (523194267/2000000000) := sin_encl2 _ (369/128) (iadd (62550363/250000000) (523194267/2000000000) (imul_nn (2558970719/10000000000) (79969223/312500000) pt183.2 hd12.1 (by norm_num)) (imul_nx (-56956199/10000000000) (56956199/10000000000) pt183.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2536436099/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-38748069/156250000) := imul_px (-2536436099/10000000000) (-38748069/156250000) hp12 hc12 (by norm_num)
  have hi12 : (160713477/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (342655011/5000000000) := imul_nn (160713477/2500000000) (342655011/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-945839409/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-1317033273/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (31375033847/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (31963642541/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4126025/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (526193/2097152) := rpow_mid 13 (by norm_num) rp105 rp106 h1 h2
  have hx13 : (778415/262144) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (781649/262144) := imul_nn (778415/262144) (781649/262144) hT hL13 (by norm_num)
  have hd13 := dtrig _ (3047/1024) (1617/262144) (by norm_num) hx13
  have hc13 : (-1974543587/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9852144437/10000000000) := cos_encl2 _ (3047/1024) (isub (-1974543587/2000000000) (-9852144437/10000000000) (imul_py (-9862525001/10000000000) (-9862337371/10000000000) pt184.1 hd13.1 (by norm_num)) (imul_px (-5096467/5000000000) (5096467/5000000000) pt184.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (397896453/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (214161071/1250000000) := sin_encl2 _ (3047/1024) (iadd (397896453/2500000000) (214161071/1250000000) (imul_nn (1652421471/10000000000) (1652452909/10000000000) pt184.2 hd13.1 (by norm_num)) (imul_nx (-60835659/10000000000) (60835659/10000000000) pt184.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-619286903/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-605735097/2500000000) := imul_px (-619286903/2500000000) (-605735097/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (391419103/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (429878451/10000000000) := imul_nn (391419103/10000000000) (429878451/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-436882643/1000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-3739973661/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (635329059/200000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1012297531/312500000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3962149/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4044693/16777216) := rpow_mid 14 (by norm_num) rp107 rp108 h1 h2
  have hx14 : (3203549/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3216931/1048576) := imul_nn (3203549/1048576) (3216931/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (3135/1024) (6691/1048576) (by norm_num) hx14
  have hc14 : (-4986532757/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9962655001/10000000000) := cos_encl2 _ (3135/1024) (isub (-4986532757/5000000000) (-9962655001/10000000000) (imul_py (-4983980863/5000000000) (-9967758789/10000000000) pt185.1 hd14.1 (by norm_num)) (imul_px (-1275947/2500000000) (1275947/2500000000) pt185.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (23006709/312500000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (863442797/10000000000) := sin_encl2 _ (3135/1024) (iadd (23006709/312500000) (863442797/10000000000) (imul_nn (3999103/50000000) (159967377/2000000000) pt185.2 hd14.1 (by norm_num)) (imul_nx (-7950739/1250000000) (7950739/1250000000) pt185.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-1202165731/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-2352805349/10000000000) := imul_px (-1202165731/5000000000) (-2352805349/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (173866289/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (10408047/500000000) := imul_nn (173866289/10000000000) (10408047/500000000) hp14 hs14 (by norm_num)
  have hS14 : (-1693289473/2500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-609277901/1000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (31940319239/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (8150420483/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3815441/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (974257/4194304) := rpow_mid 15 (by norm_num) rp215 rp216 h1 h2
  have hx15 : (3287385/1048576) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (3301031/1048576) := imul_nn (3287385/1048576) (3301031/1048576) hT hL15 (by norm_num)
  have hd15 := dtrig _ (3217/1024) (6823/1048576) (by norm_num) hx15
  have hc15 : (-500000029/500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-4999893859/5000000000) := cos_encl2 _ (3217/1024) (isub (-500000029/500000000) (-4999893859/5000000000) (imul_py (-1) (-4999894149/5000000000) pt186.1 hd15.1 (by norm_num)) (imul_nx (-29/500000000) (29/500000000) pt186.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (-65158289/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (4061257/625000000) := sin_encl2 _ (3217/1024) (iadd (-65158289/10000000000) (4061257/625000000) (imul_py (-8909/1000000000) (-89087/10000000000) pt186.2 hd15.1 (by norm_num)) (imul_nx (-65069199/10000000000) (65069199/10000000000) pt186.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-2322809831/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-2274131777/10000000000) := imul_px (-2322809831/10000000000) (-2274131777/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-15135031/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (3773411/2500000000) := imul_px (-15135031/10000000000) (3773411/2500000000) hp15 hs15 (by norm_num)
  have hS15 : (-9095967723/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-8366910787/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (1995324013/625000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (4077096947/1250000000) := SI_step 14 hI14 hi15 (by norm_num)
  have e1 := imul_nx (75825129/200000000) (4192672623/10000000000) hM hS15 (by norm_num)
  have e2 := imul_nn (1848168867/500000000) (4739625201/1250000000) hT hI15 (by norm_num)
  have e3 := icmul (-6968429493/2000000000) (-6822395331/2000000000) (((15:ℕ)):ℝ) (by positivity) hr15 (by norm_num)
  have hPR : (236499453/400000000) ≤ PRe 15 σ t ∧ PRe 15 σ t ≤ (999712197/1250000000) := iadd (236499453/400000000) (999712197/1250000000) (iadd (4075463379/1000000000) (42109674231/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-5287031239/5000000000) (-1937462779/2000000000) hT hS15 (by norm_num)
  have f2 := imul_py (-15034294993/10000000000) (-7233049547/5000000000) hM hI15 (by norm_num)
  have f3 := icmul (-45405093/2000000000) (11320233/500000000) (((15:ℕ)):ℝ) (by positivity) hi15 (by norm_num)
  have hPI : (916407989/2500000000) ≤ PIm 15 σ t ∧ PIm 15 σ t ≤ (5574006563/10000000000) := isub (916407989/2500000000) (5574006563/10000000000) (isub (486504577/1250000000) (2673490549/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (236499453/400000000)^2 ≤ PRe 15 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (916407989/2500000000)^2 ≤ PIm 15 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 15 σ t (69/128) (35/64) (93/80) (974257/4194304) (236499453/400000000) (916407989/2500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp15.2 hdR hdI (by norm_num)

theorem cover (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (35/64)) (h3 : (183/160) ≤ t) (h4 : t ≤ (93/80)) : ZC σ t := by
  rcases le_total t (369/320) with g1 | g1
  · 
    rcases le_total σ (69/128) with g2 | g2
    · 
      rcases le_total t (147/128) with g3 | g3
      · 
        exact bx0 σ t h1 g2 h3 g3
      · 
        exact bx1 σ t h1 g2 g3 g1
    · 
      rcases le_total t (147/128) with g4 | g4
      · 
        exact bx2 σ t g2 h2 h3 g4
      · 
        exact bx3 σ t g2 h2 g4 g1
  · 
    rcases le_total σ (69/128) with g5 | g5
    · 
      rcases le_total t (741/640) with g6 | g6
      · 
        exact bx4 σ t h1 g5 g1 g6
      · 
        exact bx5 σ t h1 g5 g6 h4
    · 
      rcases le_total t (741/640) with g7 | g7
      · 
        exact bx6 σ t g5 h2 g1 g7
      · 
        exact bx7 σ t g5 h2 g7 h4

theorem zeta_ne_zero_rect (s : ℂ) : (17/32) ≤ s.re → s.re ≤ (35/64) → (183/160) ≤ |s.im| → |s.im| ≤ (93/80) → riemannZeta s ≠ 0 := by
  intro h1 h2 h0 h3
  exact zeta_of_ZC s (by linarith) (by linarith) (cover s.re |s.im| h1 h2 h0 h3)

end RB_T120_c71
end EM

#print axioms EM.RB_T120_c71.zeta_ne_zero_rect
