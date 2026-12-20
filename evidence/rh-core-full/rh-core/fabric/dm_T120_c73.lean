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

namespace RB_T120_c73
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

theorem pt0 : ((864027893/1250000000) ≤ Real.cos (827/1024) ∧ Real.cos (827/1024) ≤ (1382444629/2000000000)) ∧ ((3613210871/5000000000) ≤ Real.sin (827/1024) ∧ Real.sin (827/1024) ≤ (7226421743/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (11831203/16777216) ≤ (((2:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (129/256) 129 256 (11831203/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 128 256 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((2869210267/10000000000) ≤ Real.cos (2621/2048) ∧ Real.cos (2621/2048) ≤ (717302567/2500000000)) ∧ ((1197442799/1250000000) ≤ Real.sin (2621/2048) ∧ Real.sin (2621/2048) ≤ (9579542393/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (602803/1048576) ≤ (((3:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (129/256) 129 256 (602803/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 128 256 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((-109839049/2500000000) ≤ Real.cos (3307/2048) ∧ Real.cos (3307/2048) ≤ (-87871239/2000000000)) ∧ ((2497585911/2500000000) ≤ Real.sin (3307/2048) ∧ Real.sin (3307/2048) ≤ (1998068729/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (4171651/8388608) ≤ (((4:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (129/256) 129 256 (4171651/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 128 256 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-747669021/2500000000) ≤ Real.cos (3839/2048) ∧ Real.cos (3839/2048) ≤ (-2990676083/10000000000)) ∧ ((2385579811/2500000000) ≤ Real.sin (3839/2048) ∧ Real.sin (3839/2048) ≤ (1908463849/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (3727987/8388608) ≤ (((5:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (129/256) 129 256 (3727987/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 128 256 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((-987014597/2000000000) ≤ Real.cos (2137/1024) ∧ Real.cos (2137/1024) ≤ (-616884123/1250000000)) ∧ ((8697416549/10000000000) ≤ Real.sin (2137/1024) ∧ Real.sin (2137/1024) ≤ (173948331/200000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (850187/2097152) ≤ (((6:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (129/256) 129 256 (850187/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 128 256 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-3205018481/5000000000) ≤ Real.cos (2321/1024) ∧ Real.cos (2321/1024) ≤ (-6410036961/10000000000)) ∧ ((1918844479/2500000000) ≤ Real.sin (2321/1024) ∧ Real.sin (2321/1024) ≤ (7675377917/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (6293171/16777216) ≤ (((7:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (129/256) 129 256 (6293171/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 128 256 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-376156823/500000000) ≤ Real.cos (4961/2048) ∧ Real.cos (4961/2048) ≤ (-7523136459/10000000000)) ∧ ((6588051139/10000000000) ≤ Real.sin (4961/2048) ∧ Real.sin (4961/2048) ≤ (329402557/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (5883653/16777216) ≤ (((8:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (129/256) 129 256 (5883653/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 8 (by norm_num) (1/2) 128 256 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((-8353526489/10000000000) ≤ Real.cos (2621/1024) ∧ Real.cos (2621/1024) ≤ (-1044190811/1250000000)) ∧ ((5497144277/10000000000) ≤ Real.sin (2621/1024) ∧ Real.sin (2621/1024) ≤ (2748572139/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (5544609/16777216) ≤ (((9:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (129/256) 129 256 (5544609/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (699051/2097152) :=
  rpow_hi 9 (by norm_num) (1/2) 128 256 (699051/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((-8962904371/10000000000) ≤ Real.cos (5493/2048) ∧ Real.cos (5493/2048) ≤ (-896290437/1000000000)) ∧ ((2217337663/5000000000) ≤ Real.sin (5493/2048) ∧ Real.sin (5493/2048) ≤ (4434675327/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (2628957/8388608) ≤ (((10:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (129/256) 129 256 (2628957/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (331589/1048576) :=
  rpow_hi 10 (by norm_num) (1/2) 128 256 (331589/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-4699218419/5000000000) ≤ Real.cos (715/256) ∧ Real.cos (715/256) ≤ (-9398436837/10000000000)) ∧ ((3416048157/10000000000) ≤ Real.sin (715/256) ∧ Real.sin (715/256) ≤ (1708024079/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (2505679/8388608) ≤ (((11:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (129/256) 129 256 (2505679/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5058523/16777216) :=
  rpow_hi 11 (by norm_num) (1/2) 128 256 (5058523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-9696352577/10000000000) ≤ Real.cos (741/256) ∧ Real.cos (741/256) ≤ (-151505509/156250000)) ∧ ((97822261/400000000) ≤ Real.sin (741/256) ∧ Real.sin (741/256) ≤ (1222778263/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (4796379/16777216) ≤ (((12:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (129/256) 129 256 (4796379/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (151349/524288) :=
  rpow_hi 12 (by norm_num) (1/2) 128 256 (151349/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-4940980619/5000000000) ≤ Real.cos (6119/2048) ∧ Real.cos (6119/2048) ≤ (-9881961237/10000000000)) ∧ ((1531940631/10000000000) ≤ Real.sin (6119/2048) ∧ Real.sin (6119/2048) ≤ (191492579/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (4606771/16777216) ≤ (((13:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (129/256) 129 256 (4606771/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4653165/16777216) :=
  rpow_hi 13 (by norm_num) (1/2) 128 256 (4653165/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((-997731237/1000000000) ≤ Real.cos (787/256) ∧ Real.cos (787/256) ≤ (-9977312369/10000000000)) ∧ ((1051921/15625000) ≤ Real.sin (787/256) ∧ Real.sin (787/256) ≤ (673229441/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (4437911/16777216) ≤ (((14:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 14 (by norm_num) (129/256) 129 256 (4437911/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2241951/8388608) :=
  rpow_hi 14 (by norm_num) (1/2) 128 256 (2241951/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((-399967721/400000000) ≤ Real.cos (1615/512) ∧ Real.cos (1615/512) ≤ (-156237391/156250000)) ∧ ((-127038797/10000000000) ≤ Real.sin (1615/512) ∧ Real.sin (1615/512) ≤ (-31759699/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (2143137/8388608) ≤ (((15:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 15 (by norm_num) (129/256) 129 256 (2143137/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4331861/16777216) :=
  rpow_hi 15 (by norm_num) (1/2) 128 256 (4331861/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((-9961393227/10000000000) ≤ Real.cos (3307/1024) ∧ Real.cos (3307/1024) ≤ (-4980696613/5000000000)) ∧ ((-219465969/2500000000) ≤ Real.sin (3307/1024) ∧ Real.sin (3307/1024) ≤ (-7022911/80000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (4149121/16777216) ≤ (((16:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 16 (by norm_num) (129/256) 129 256 (4149121/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((16:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2097153/8388608) :=
  rpow_hi 16 (by norm_num) (1/2) 128 256 (2097153/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((-987433513/1000000000) ≤ Real.cos (6759/2048) ∧ Real.cos (6759/2048) ≤ (-9874335129/10000000000)) ∧ ((-1580349881/10000000000) ≤ Real.sin (6759/2048) ∧ Real.sin (6759/2048) ≤ (-39508747/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (4024285/16777216) ≤ (((17:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 17 (by norm_num) (129/256) 129 256 (4024285/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((17:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4069075/16777216) :=
  rpow_hi 17 (by norm_num) (1/2) 128 256 (4069075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((-4873851631/5000000000) ≤ Real.cos (6895/2048) ∧ Real.cos (6895/2048) ≤ (-9747703261/10000000000)) ∧ ((-174383/781250) ≤ Real.sin (6895/2048) ∧ Real.sin (6895/2048) ≤ (-2232102399/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (3910029/16777216) ≤ (((18:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 18 (by norm_num) (129/256) 129 256 (3910029/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((18:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1977215/8388608) :=
  rpow_hi 18 (by norm_num) (1/2) 128 256 (1977215/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((-9587869191/10000000000) ≤ Real.cos (439/128) ∧ Real.cos (439/128) ≤ (-958786919/1000000000)) ∧ ((-2774669/9765625) ≤ Real.sin (439/128) ∧ Real.sin (439/128) ≤ (-568252211/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (3804939/16777216) ≤ (((19:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 19 (by norm_num) (129/256) 129 256 (3804939/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((19:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (15035/65536) :=
  rpow_hi 19 (by norm_num) (1/2) 128 256 (15035/65536) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((-9400042923/10000000000) ≤ Real.cos (7147/2048) ∧ Real.cos (7147/2048) ≤ (-4700021461/5000000000)) ∧ ((-42645327/125000000) ≤ Real.sin (7147/2048) ∧ Real.sin (7147/2048) ≤ (-3411626159/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (3707853/16777216) ≤ (((20:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 20 (by norm_num) (129/256) 129 256 (3707853/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((20:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1875751/8388608) :=
  rpow_hi 20 (by norm_num) (1/2) 128 256 (1875751/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((-9191835199/10000000000) ≤ Real.cos (7263/2048) ∧ Real.cos (7263/2048) ≤ (-4595917599/5000000000)) ∧ ((-3938294769/10000000000) ≤ Real.sin (7263/2048) ∧ Real.sin (7263/2048) ≤ (-246143423/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp58 : (904451/4194304) ≤ (((21:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 21 (by norm_num) (129/256) 129 256 (904451/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((21:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3661091/16777216) :=
  rpow_hi 21 (by norm_num) (1/2) 128 256 (3661091/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt60 : ((-8964989731/10000000000) ≤ Real.cos (3687/1024) ∧ Real.cos (3687/1024) ≤ (-896498973/1000000000)) ∧ ((-4430458117/10000000000) ≤ Real.sin (3687/1024) ∧ Real.sin (3687/1024) ≤ (-1107614529/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp61 : (3533983/16777216) ≤ (((22:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 22 (by norm_num) (129/256) 129 256 (3533983/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((22:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3576917/16777216) :=
  rpow_hi 22 (by norm_num) (1/2) 128 256 (3576917/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt63 : ((-4361887967/5000000000) ≤ Real.cos (935/256) ∧ Real.cos (935/256) ≤ (-8723775933/10000000000)) ∧ ((-1222081561/2500000000) ≤ Real.sin (935/256) ∧ Real.sin (935/256) ≤ (-4888326243/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp64 : (3455703/16777216) ≤ (((23:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 23 (by norm_num) (129/256) 129 256 (3455703/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((23:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1749147/8388608) :=
  rpow_hi 23 (by norm_num) (1/2) 128 256 (1749147/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt66 : ((-1693919511/2000000000) ≤ Real.cos (3791/1024) ∧ Real.cos (3791/1024) ≤ (-4234798777/5000000000)) ∧ ((-5316570067/10000000000) ≤ Real.sin (3791/1024) ∧ Real.sin (3791/1024) ≤ (-2658285033/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp67 : (3382381/16777216) ≤ (((24:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 24 (by norm_num) (129/256) 129 256 (3382381/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((24:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3424637/16777216) :=
  rpow_hi 24 (by norm_num) (1/2) 128 256 (3424637/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt69 : ((-4104191711/5000000000) ≤ Real.cos (7679/2048) ∧ Real.cos (7679/2048) ≤ (-8208383421/10000000000)) ∧ ((-5711605869/10000000000) ≤ Real.sin (7679/2048) ∧ Real.sin (7679/2048) ≤ (-1427901467/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp70 : (1656757/8388608) ≤ (((25:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 25 (by norm_num) (129/256) 129 256 (1656757/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (((25:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1677723/8388608) :=
  rpow_hi 25 (by norm_num) (1/2) 128 256 (1677723/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt72 : ((-7937677027/10000000000) ≤ Real.cos (7773/2048) ∧ Real.cos (7773/2048) ≤ (-3968838513/5000000000)) ∧ ((-3041105203/5000000000) ≤ Real.sin (7773/2048) ∧ Real.sin (7773/2048) ≤ (-1216442081/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp73 : (1624335/8388608) ≤ (((26:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 26 (by norm_num) (129/256) 129 256 (1624335/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((26:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3290285/16777216) :=
  rpow_hi 26 (by norm_num) (1/2) 128 256 (3290285/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt75 : ((-3831407531/5000000000) ≤ Real.cos (7863/2048) ∧ Real.cos (7863/2048) ≤ (-7662815061/10000000000)) ∧ ((-803131229/1250000000) ≤ Real.sin (7863/2048) ∧ Real.sin (7863/2048) ≤ (-6425049831/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp76 : (199217/1048576) ≤ (((27:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 27 (by norm_num) (129/256) 129 256 (199217/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (((27:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3228779/16777216) :=
  rpow_hi 27 (by norm_num) (1/2) 128 256 (3228779/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt78 : ((-3693168677/5000000000) ≤ Real.cos (7949/2048) ∧ Real.cos (7949/2048) ≤ (-7386337353/10000000000)) ∧ ((-3370534843/5000000000) ≤ Real.sin (7949/2048) ∧ Real.sin (7949/2048) ≤ (-1348213937/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp79 : (3129591/16777216) ≤ (((28:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 28 (by norm_num) (129/256) 129 256 (3129591/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (((28:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1585299/8388608) :=
  rpow_hi 28 (by norm_num) (1/2) 128 256 (1585299/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt81 : ((-1775928401/2500000000) ≤ Real.cos (8033/2048) ∧ Real.cos (8033/2048) ≤ (-7103713603/10000000000)) ∧ ((-35191353/50000000) ≤ Real.sin (8033/2048) ∧ Real.sin (8033/2048) ≤ (-7038270599/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp82 : (1537369/8388608) ≤ (((29:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 29 (by norm_num) (129/256) 129 256 (1537369/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (((29:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3115453/16777216) :=
  rpow_hi 29 (by norm_num) (1/2) 128 256 (3115453/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt84 : ((-6819861753/10000000000) ≤ Real.cos (4057/1024) ∧ Real.cos (4057/1024) ≤ (-852482719/1250000000)) ∧ ((-91420633/125000000) ≤ Real.sin (4057/1024) ∧ Real.sin (4057/1024) ≤ (-7313650639/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp85 : (3022657/16777216) ≤ (((30:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 30 (by norm_num) (129/256) 129 256 (3022657/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (((30:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3063089/16777216) :=
  rpow_hi 30 (by norm_num) (1/2) 128 256 (3063089/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt87 : ((-6536436209/10000000000) ≤ Real.cos (4) ∧ Real.cos (4) ≤ (-408527263/625000000)) ∧ ((-3784012477/5000000000) ≤ Real.sin (4) ∧ Real.sin (4) ≤ (-7568024953/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp88 : (743281/4194304) ≤ (((31:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 31 (by norm_num) (129/256) 129 256 (743281/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (((31:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3013279/16777216) :=
  rpow_hi 31 (by norm_num) (1/2) 128 256 (3013279/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt90 : ((-3125577911/5000000000) ≤ Real.cos (2067/512) ∧ Real.cos (2067/512) ≤ (-6251155821/10000000000)) ∧ ((-195133049/250000000) ≤ Real.sin (2067/512) ∧ Real.sin (2067/512) ≤ (-7805321959/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp91 : (2925937/16777216) ≤ (((32:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 32 (by norm_num) (129/256) 129 256 (2925937/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (((32:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2965823/16777216) :=
  rpow_hi 32 (by norm_num) (1/2) 128 256 (2965823/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt93 : ((-2984513481/5000000000) ≤ Real.cos (8341/2048) ∧ Real.cos (8341/2048) ≤ (-5969026961/10000000000)) ∧ ((-4011568183/5000000000) ≤ Real.sin (8341/2048) ∧ Real.sin (8341/2048) ≤ (-1604627273/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp94 : (1440459/8388608) ≤ (((33:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 33 (by norm_num) (129/256) 129 256 (1440459/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (((33:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2920541/16777216) :=
  rpow_hi 33 (by norm_num) (1/2) 128 256 (2920541/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt96 : ((-5687350201/10000000000) ≤ Real.cos (2103/512) ∧ Real.cos (2103/512) ≤ (-28436751/50000000)) ∧ ((-32129719/39062500) ≤ Real.sin (2103/512) ∧ Real.sin (2103/512) ≤ (-8225208063/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp97 : (177369/1048576) ≤ (((34:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 34 (by norm_num) (129/256) 129 256 (177369/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (((34:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2877271/16777216) :=
  rpow_hi 34 (by norm_num) (1/2) 128 256 (2877271/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt99 : ((-5402948093/10000000000) ≤ Real.cos (4241/1024) ∧ Real.cos (4241/1024) ≤ (-1350737023/2500000000)) ∧ ((-8414757983/10000000000) ≤ Real.sin (4241/1024) ∧ Real.sin (4241/1024) ≤ (-4207378991/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp100 : (174797/1048576) ≤ (((35:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 35 (by norm_num) (129/256) 129 256 (174797/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (((35:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1417935/8388608) :=
  rpow_hi 35 (by norm_num) (1/2) 128 256 (1417935/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt102 : ((-2562409339/5000000000) ≤ Real.cos (8549/2048) ∧ Real.cos (8549/2048) ≤ (-5124818677/10000000000)) ∧ ((-4293490233/5000000000) ≤ Real.sin (8549/2048) ∧ Real.sin (8549/2048) ≤ (-1717396093/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp103 : (2757331/16777216) ≤ (((36:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 36 (by norm_num) (129/256) 129 256 (2757331/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (((36:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2796205/16777216) :=
  rpow_hi 36 (by norm_num) (1/2) 128 256 (2796205/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt105 : ((-1212436871/2500000000) ≤ Real.cos (4307/1024) ∧ Real.cos (4307/1024) ≤ (-4849747483/10000000000)) ∧ ((-2186320387/2500000000) ≤ Real.sin (4307/1024) ∧ Real.sin (4307/1024) ≤ (-8745281547/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp106 : (679881/4194304) ≤ (((37:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 37 (by norm_num) (129/256) 129 256 (679881/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp107 : (((37:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (172385/1048576) :=
  rpow_hi 37 (by norm_num) (1/2) 128 256 (172385/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt108 : ((-4574134067/10000000000) ≤ Real.cos (4339/1024) ∧ Real.cos (4339/1024) ≤ (-2287067033/5000000000)) ∧ ((-8892541681/10000000000) ≤ Real.sin (4339/1024) ∧ Real.sin (4339/1024) ≤ (-111156771/125000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp109 : (1341611/8388608) ≤ (((38:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 38 (by norm_num) (129/256) 129 256 (1341611/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (((38:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1360813/8388608) :=
  rpow_hi 38 (by norm_num) (1/2) 128 256 (1360813/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt111 : ((-4302871487/10000000000) ≤ Real.cos (2185/512) ∧ Real.cos (2185/512) ≤ (-2151435743/5000000000)) ∧ ((-9026920681/10000000000) ≤ Real.sin (2185/512) ∧ Real.sin (2185/512) ≤ (-225673017/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp112 : (1324165/8388608) ≤ (((39:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 39 (by norm_num) (129/256) 129 256 (1324165/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (((39:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2686507/16777216) :=
  rpow_hi 39 (by norm_num) (1/2) 128 256 (2686507/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt114 : ((-403660229/1000000000) ≤ Real.cos (275/64) ∧ Real.cos (275/64) ≤ (-4036602289/10000000000)) ∧ ((-114363621/125000000) ≤ Real.sin (275/64) ∧ Real.sin (275/64) ≤ (-9149089679/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp115 : (1307379/8388608) ≤ (((40:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 40 (by norm_num) (129/256) 129 256 (1307379/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp116 : (((40:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2652713/16777216) :=
  rpow_hi 40 (by norm_num) (1/2) 128 256 (2652713/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt117 : ((-942847849/2500000000) ≤ Real.cos (8859/2048) ∧ Real.cos (8859/2048) ≤ (-754278279/2000000000)) ∧ ((-4630783059/5000000000) ≤ Real.sin (8859/2048) ∧ Real.sin (8859/2048) ≤ (-9261566117/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp118 : (322803/2097152) ≤ (((41:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 41 (by norm_num) (129/256) 129 256 (322803/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp119 : (((41:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2620163/16777216) :=
  rpow_hi 41 (by norm_num) (1/2) 128 256 (2620163/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt120 : ((-1753811853/5000000000) ≤ Real.cos (8917/2048) ∧ Real.cos (8917/2048) ≤ (-701524741/2000000000)) ∧ ((-4682322499/5000000000) ≤ Real.sin (8917/2048) ∧ Real.sin (8917/2048) ≤ (-9364644997/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp121 : (318907/2097152) ≤ (((42:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 42 (by norm_num) (129/256) 129 256 (318907/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp122 : (((42:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2588783/16777216) :=
  rpow_hi 42 (by norm_num) (1/2) 128 256 (2588783/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt123 : ((-3250279893/10000000000) ≤ Real.cos (8973/2048) ∧ Real.cos (8973/2048) ≤ (-812569973/2500000000)) ∧ ((-9457043969/10000000000) ≤ Real.sin (8973/2048) ∧ Real.sin (8973/2048) ≤ (-18470789/19531250)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp124 : (78787/524288) ≤ (((43:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 43 (by norm_num) (129/256) 129 256 (78787/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp125 : (((43:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (319813/2097152) :=
  rpow_hi 43 (by norm_num) (1/2) 128 256 (319813/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt126 : ((-599033013/2000000000) ≤ Real.cos (2257/512) ∧ Real.cos (2257/512) ≤ (-374395633/1250000000)) ∧ ((-1908182237/2000000000) ≤ Real.sin (2257/512) ∧ Real.sin (2257/512) ≤ (-596306949/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp127 : (2492145/16777216) ≤ (((44:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 44 (by norm_num) (129/256) 129 256 (2492145/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp128 : (((44:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2529263/16777216) :=
  rpow_hi 44 (by norm_num) (1/2) 128 256 (2529263/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt129 : ((-85852543/312500000) ≤ Real.cos (9081/2048) ∧ Real.cos (9081/2048) ≤ (-21978251/80000000)) ∧ ((-9615219449/10000000000) ≤ Real.sin (9081/2048) ∧ Real.sin (9081/2048) ≤ (-1201902431/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp130 : (2464083/16777216) ≤ (((45:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 45 (by norm_num) (129/256) 129 256 (2464083/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp131 : (((45:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1250501/8388608) :=
  rpow_hi 45 (by norm_num) (1/2) 128 256 (1250501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt132 : ((-1248778943/5000000000) ≤ Real.cos (4567/1024) ∧ Real.cos (4567/1024) ≤ (-499511577/2000000000)) ∧ ((-9683088589/10000000000) ≤ Real.sin (4567/1024) ∧ Real.sin (4567/1024) ≤ (-2420772147/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp133 : (2436943/16777216) ≤ (((46:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 46 (by norm_num) (129/256) 129 256 (2436943/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp134 : (((46:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (618417/4194304) :=
  rpow_hi 46 (by norm_num) (1/2) 128 256 (618417/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt135 : ((-1127838423/5000000000) ≤ Real.cos (9185/2048) ∧ Real.cos (9185/2048) ≤ (-451135369/2000000000)) ∧ ((-974227499/1000000000) ≤ Real.sin (9185/2048) ∧ Real.sin (9185/2048) ≤ (-9742274989/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp136 : (602669/4194304) ≤ (((47:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 47 (by norm_num) (129/256) 129 256 (602669/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp137 : (((47:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2447211/16777216) :=
  rpow_hi 47 (by norm_num) (1/2) 128 256 (2447211/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt138 : ((-252147469/1250000000) ≤ Real.cos (9235/2048) ∧ Real.cos (9235/2048) ≤ (-2017179751/10000000000)) ∧ ((-391777459/400000000) ≤ Real.sin (9235/2048) ∧ Real.sin (9235/2048) ≤ (-4897218237/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp139 : (2385237/16777216) ≤ (((48:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 48 (by norm_num) (129/256) 129 256 (2385237/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp140 : (((48:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2421585/16777216) :=
  rpow_hi 48 (by norm_num) (1/2) 128 256 (2421585/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt141 : ((-111392827/625000000) ≤ Real.cos (2321/512) ∧ Real.cos (2321/512) ≤ (-1782285231/10000000000)) ∧ ((-9839891227/10000000000) ≤ Real.sin (2321/512) ∧ Real.sin (2321/512) ≤ (-4919945613/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp142 : (1180291/8388608) ≤ (((49:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 49 (by norm_num) (129/256) 129 256 (1180291/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp143 : (((49:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (599187/4194304) :=
  rpow_hi 49 (by norm_num) (1/2) 128 256 (599187/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt144 : ((-193296313/1250000000) ≤ Real.cos (9333/2048) ∧ Real.cos (9333/2048) ≤ (-1546370503/10000000000)) ∧ ((-9879713471/10000000000) ≤ Real.sin (9333/2048) ∧ Real.sin (9333/2048) ≤ (-987971347/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp145 : (73021/524288) ≤ (((50:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 50 (by norm_num) (129/256) 129 256 (73021/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp146 : (((50:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2372659/16777216) :=
  rpow_hi 50 (by norm_num) (1/2) 128 256 (2372659/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt147 : ((-659625753/5000000000) ≤ Real.cos (2345/512) ∧ Real.cos (2345/512) ≤ (-263850301/2000000000)) ∧ ((-1239074601/1250000000) ≤ Real.sin (2345/512) ∧ Real.sin (2345/512) ≤ (-9912596807/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp148 : (2313471/16777216) ≤ (((51:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 51 (by norm_num) (129/256) 129 256 (2313471/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp149 : (((51:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2349283/16777216) :=
  rpow_hi 51 (by norm_num) (1/2) 128 256 (2349283/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt150 : ((-548145623/5000000000) ≤ Real.cos (4713/1024) ∧ Real.cos (4713/1024) ≤ (-219258249/2000000000)) ∧ ((-4969862813/5000000000) ≤ Real.sin (4713/1024) ∧ Real.sin (4713/1024) ≤ (-15903561/16000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp151 : (2290945/16777216) ≤ (((52:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 52 (by norm_num) (129/256) 129 256 (2290945/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp152 : (((52:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (290823/2097152) :=
  rpow_hi 52 (by norm_num) (1/2) 128 256 (290823/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt153 : ((-872777937/10000000000) ≤ Real.cos (37/8) ∧ Real.cos (37/8) ≤ (-54548621/625000000)) ∧ ((-79694721/80000000) ≤ Real.sin (37/8) ∧ Real.sin (37/8) ≤ (-2490460031/2500000000)) :=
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

theorem rp242 : (1213857/8388608) ≤ (((45:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 45 (by norm_num) (65/128) 130 256 (1213857/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp243 : (((45:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (308011/2097152) :=
  rpow_hi 45 (by norm_num) (129/256) 129 256 (308011/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt244 : ((6891022353/10000000000) ≤ Real.cos (415/512) ∧ Real.cos (415/512) ≤ (3445511177/5000000000)) ∧ ((3623320677/5000000000) ≤ Real.sin (415/512) ∧ Real.sin (415/512) ≤ (1449328271/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt245 : ((141120057/500000000) ≤ Real.cos (2631/2048) ∧ Real.cos (2631/2048) ≤ (2822401141/10000000000)) ∧ ((1918687591/2000000000) ≤ Real.sin (2631/2048) ∧ Real.sin (2631/2048) ≤ (2398359489/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt246 : ((-251381093/5000000000) ≤ Real.cos (415/256) ∧ Real.cos (415/256) ≤ (-100552437/2000000000)) ∧ ((1248419189/1250000000) ≤ Real.sin (415/256) ∧ Real.sin (415/256) ≤ (9987353513/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt247 : ((-3065133427/10000000000) ≤ Real.cos (3855/2048) ∧ Real.cos (3855/2048) ≤ (-1532566713/5000000000)) ∧ ((4759331809/5000000000) ≤ Real.sin (3855/2048) ∧ Real.sin (3855/2048) ≤ (9518663619/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt248 : ((-626415441/1250000000) ≤ Real.cos (1073/512) ∧ Real.cos (1073/512) ≤ (-5011323527/10000000000)) ∧ ((4326853259/5000000000) ≤ Real.sin (1073/512) ∧ Real.sin (1073/512) ≤ (8653706519/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt249 : ((-810120901/1250000000) ≤ Real.cos (4661/2048) ∧ Real.cos (4661/2048) ≤ (-6480967207/10000000000)) ∧ ((1903895087/2500000000) ≤ Real.sin (4661/2048) ∧ Real.sin (4661/2048) ≤ (7615580349/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt250 : ((-3793556573/5000000000) ≤ Real.cos (4981/2048) ∧ Real.cos (4981/2048) ≤ (-1517422629/2000000000)) ∧ ((6514270037/10000000000) ≤ Real.sin (4981/2048) ∧ Real.sin (4981/2048) ≤ (3257135019/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt251 : ((-8409453551/10000000000) ≤ Real.cos (5263/2048) ∧ Real.cos (5263/2048) ≤ (-168189071/200000000)) ∧ ((5411200511/10000000000) ≤ Real.sin (5263/2048) ∧ Real.sin (5263/2048) ≤ (10568751/19531250)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt252 : ((-4505012219/5000000000) ≤ Real.cos (5515/2048) ∧ Real.cos (5515/2048) ≤ (-9010024437/10000000000)) ∧ ((271133757/625000000) ≤ Real.sin (5515/2048) ∧ Real.sin (5515/2048) ≤ (4338140113/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt253 : ((-4718103589/5000000000) ≤ Real.cos (5743/2048) ∧ Real.cos (5743/2048) ≤ (-9436207177/10000000000)) ∧ ((662057221/2000000000) ≤ Real.sin (5743/2048) ∧ Real.sin (5743/2048) ≤ (1655143053/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt254 : ((-4862172499/5000000000) ≤ Real.cos (93/32) ∧ Real.cos (93/32) ≤ (-9724344997/10000000000)) ∧ ((2331762073/10000000000) ≤ Real.sin (93/32) ∧ Real.sin (93/32) ≤ (1165881037/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt255 : ((-9899924967/10000000000) ≤ Real.cos (3) ∧ Real.cos (3) ≤ (-4949962483/5000000000)) ∧ ((17640001/125000000) ≤ Real.sin (3) ∧ Real.sin (3) ≤ (1411200081/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt256 : ((-499239347/500000000) ≤ Real.cos (6321/2048) ∧ Real.cos (6321/2048) ≤ (-9984786939/10000000000)) ∧ ((275694471/5000000000) ≤ Real.sin (6321/2048) ∧ Real.sin (6321/2048) ≤ (551388943/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt257 : ((-2499193623/2500000000) ≤ Real.cos (3243/1024) ∧ Real.cos (3243/1024) ≤ (-9996774491/10000000000)) ∧ ((-25396803/1000000000) ≤ Real.sin (3243/1024) ∧ Real.sin (3243/1024) ≤ (-253968029/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt258 : ((-4974477247/5000000000) ≤ Real.cos (6641/2048) ∧ Real.cos (6641/2048) ≤ (-9948954493/10000000000)) ∧ ((-201822149/2000000000) ≤ Real.sin (6641/2048) ∧ Real.sin (6641/2048) ≤ (-126138843/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt259 : ((-492632147/500000000) ≤ Real.cos (3393/1024) ∧ Real.cos (3393/1024) ≤ (-9852642939/10000000000)) ∧ ((-1710387997/10000000000) ≤ Real.sin (3393/1024) ∧ Real.sin (3393/1024) ≤ (-427596999/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt260 : ((-9716276181/10000000000) ≤ Real.cos (6923/2048) ∧ Real.cos (6923/2048) ≤ (-485813809/500000000)) ∧ ((-118257951/500000000) ≤ Real.sin (6923/2048) ∧ Real.sin (6923/2048) ≤ (-2365159019/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt261 : ((-9546676619/10000000000) ≤ Real.cos (7053/2048) ∧ Real.cos (7053/2048) ≤ (-4773338309/5000000000)) ∧ ((-1488368699/5000000000) ≤ Real.sin (7053/2048) ∧ Real.sin (7053/2048) ≤ (-2976737397/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt262 : ((-1870504507/2000000000) ≤ Real.cos (7175/2048) ∧ Real.cos (7175/2048) ≤ (-4676261267/5000000000)) ∧ ((-1769909761/5000000000) ≤ Real.sin (7175/2048) ∧ Real.sin (7175/2048) ≤ (-3539819521/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt263 : ((-9135148681/10000000000) ≤ Real.cos (1823/512) ∧ Real.cos (1823/512) ≤ (-228378717/250000000)) ∧ ((-2034026707/5000000000) ≤ Real.sin (1823/512) ∧ Real.sin (1823/512) ≤ (-4068053413/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt264 : ((-4449565471/5000000000) ≤ Real.cos (1851/512) ∧ Real.cos (1851/512) ≤ (-8899130941/10000000000)) ∧ ((-912260237/2000000000) ≤ Real.sin (1851/512) ∧ Real.sin (1851/512) ≤ (-71270331/156250000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt265 : ((-865123621/1000000000) ≤ Real.cos (3755/1024) ∧ Real.cos (3755/1024) ≤ (-8651236209/10000000000)) ∧ ((-501558691/1000000000) ≤ Real.sin (3755/1024) ∧ Real.sin (3755/1024) ≤ (-5015586909/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt266 : ((-8390812223/10000000000) ≤ Real.cos (1903/512) ∧ Real.cos (1903/512) ≤ (-4195406111/5000000000)) ∧ ((-1360015401/2500000000) ≤ Real.sin (1903/512) ∧ Real.sin (1903/512) ≤ (-5440061603/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt267 : ((-8120991417/10000000000) ≤ Real.cos (3855/1024) ∧ Real.cos (3855/1024) ≤ (-1015123927/1250000000)) ∧ ((-2917597403/5000000000) ≤ Real.sin (3855/1024) ∧ Real.sin (3855/1024) ≤ (-1167038961/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt268 : ((-784470651/1000000000) ≤ Real.cos (1951/512) ∧ Real.cos (1951/512) ≤ (-7844706509/10000000000)) ∧ ((-6201659437/10000000000) ≤ Real.sin (1951/512) ∧ Real.sin (1951/512) ≤ (-1550414859/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt269 : ((-7564686767/10000000000) ≤ Real.cos (3947/1024) ∧ Real.cos (3947/1024) ≤ (-3782343383/5000000000)) ∧ ((-6540299239/10000000000) ≤ Real.sin (3947/1024) ∧ Real.sin (3947/1024) ≤ (-3270149619/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt270 : ((-7280110791/10000000000) ≤ Real.cos (7981/2048) ∧ Real.cos (7981/2048) ≤ (-728011079/1000000000)) ∧ ((-6855653643/10000000000) ≤ Real.sin (7981/2048) ∧ Real.sin (7981/2048) ≤ (-3427826821/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt271 : ((-3496438983/5000000000) ≤ Real.cos (8065/2048) ∧ Real.cos (8065/2048) ≤ (-1398575593/2000000000)) ∧ ((-3574201231/5000000000) ≤ Real.sin (8065/2048) ∧ Real.sin (8065/2048) ≤ (-7148402461/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt272 : ((-1340226923/2000000000) ≤ Real.cos (8147/2048) ∧ Real.cos (8147/2048) ≤ (-3350567307/5000000000)) ∧ ((-1484517361/2000000000) ≤ Real.sin (8147/2048) ∧ Real.sin (8147/2048) ≤ (-1855646701/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt273 : ((-6413647237/10000000000) ≤ Real.cos (8225/2048) ∧ Real.cos (8225/2048) ≤ (-1603411809/2500000000)) ∧ ((-7672361379/10000000000) ≤ Real.sin (8225/2048) ∧ Real.sin (8225/2048) ≤ (-3836180689/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt274 : ((-95696569/156250000) ≤ Real.cos (8301/2048) ∧ Real.cos (8301/2048) ≤ (-1224916083/2000000000)) ∧ ((-7905030977/10000000000) ≤ Real.sin (8301/2048) ∧ Real.sin (8301/2048) ≤ (-123516109/156250000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt275 : ((-1458753483/2500000000) ≤ Real.cos (8375/2048) ∧ Real.cos (8375/2048) ≤ (-5835013931/10000000000)) ∧ ((-4060560689/5000000000) ≤ Real.sin (8375/2048) ∧ Real.sin (8375/2048) ≤ (-8121121377/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt276 : ((-1110004287/2000000000) ≤ Real.cos (4223/1024) ∧ Real.cos (4223/1024) ≤ (-2775010717/5000000000)) ∧ ((-8318489171/10000000000) ≤ Real.sin (4223/1024) ∧ Real.sin (4223/1024) ≤ (-831848917/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt277 : ((-2631255919/5000000000) ≤ Real.cos (2129/512) ∧ Real.cos (2129/512) ≤ (-5262511837/10000000000)) ∧ ((-8503291667/10000000000) ≤ Real.sin (2129/512) ∧ Real.sin (2129/512) ≤ (-4251645833/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt278 : ((-124539043/250000000) ≤ Real.cos (8583/2048) ∧ Real.cos (8583/2048) ≤ (-4981561719/10000000000)) ∧ ((-4335436623/5000000000) ≤ Real.sin (8583/2048) ∧ Real.sin (8583/2048) ≤ (-1734174649/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt279 : ((-2349795533/5000000000) ≤ Real.cos (8649/2048) ∧ Real.cos (8649/2048) ≤ (-939918213/2000000000)) ∧ ((-4413440943/5000000000) ≤ Real.sin (8649/2048) ∧ Real.sin (8649/2048) ≤ (-1765376377/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt280 : ((-884300273/2000000000) ≤ Real.cos (8713/2048) ∧ Real.cos (8713/2048) ≤ (-1105375341/2500000000)) ∧ ((-4484705277/5000000000) ≤ Real.sin (8713/2048) ∧ Real.sin (8713/2048) ≤ (-8969410553/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt281 : ((-4147981993/10000000000) ≤ Real.cos (8775/2048) ∧ Real.cos (8775/2048) ≤ (-518497749/1250000000)) ∧ ((-9099134321/10000000000) ≤ Real.sin (8775/2048) ∧ Real.sin (8775/2048) ≤ (-113739179/125000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt282 : ((-387516311/1000000000) ≤ Real.cos (2209/512) ∧ Real.cos (2209/512) ≤ (-3875163109/10000000000)) ∧ ((-9218628471/10000000000) ≤ Real.sin (2209/512) ∧ Real.sin (2209/512) ≤ (-921862847/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt283 : ((-1804008083/5000000000) ≤ Real.cos (8895/2048) ∧ Real.cos (8895/2048) ≤ (-721603233/2000000000)) ∧ ((-4663212931/5000000000) ≤ Real.sin (8895/2048) ∧ Real.sin (8895/2048) ≤ (-9326425861/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt284 : ((-1673539483/5000000000) ≤ Real.cos (1119/256) ∧ Real.cos (1119/256) ≤ (-669415793/2000000000)) ∧ ((-9423219323/10000000000) ≤ Real.sin (1119/256) ∧ Real.sin (1119/256) ≤ (-4711609661/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt285 : ((-3083549213/10000000000) ≤ Real.cos (9009/2048) ∧ Real.cos (9009/2048) ≤ (-770887303/2500000000)) ∧ ((-4756356911/5000000000) ≤ Real.sin (9009/2048) ∧ Real.sin (9009/2048) ≤ (-9512713821/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt286 : ((-565399929/2000000000) ≤ Real.cos (1133/256) ∧ Real.cos (1133/256) ≤ (-706749911/2500000000)) ∧ ((-9592083873/10000000000) ≤ Real.sin (1133/256) ∧ Real.sin (1133/256) ≤ (-299752621/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt287 : ((-2573130027/10000000000) ≤ Real.cos (4559/1024) ∧ Real.cos (4559/1024) ≤ (-1286565013/5000000000)) ∧ ((-9663281113/10000000000) ≤ Real.sin (4559/1024) ∧ Real.sin (4559/1024) ≤ (-1207910139/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt288 : ((-2326970259/10000000000) ≤ Real.cos (4585/1024) ∧ Real.cos (4585/1024) ≤ (-1163485129/5000000000)) ∧ ((-243137319/250000000) ≤ Real.sin (4585/1024) ∧ Real.sin (4585/1024) ≤ (-9725492759/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt289 : ((-519827603/2500000000) ≤ Real.cos (4611/1024) ∧ Real.cos (4611/1024) ≤ (-2079310411/10000000000)) ∧ ((-78251479/80000000) ≤ Real.sin (4611/1024) ∧ Real.sin (4611/1024) ≤ (-4890717437/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt290 : ((-11499437/62500000) ≤ Real.cos (1159/256) ∧ Real.cos (1159/256) ≤ (-1839909919/10000000000)) ∧ ((-9829279297/10000000000) ≤ Real.sin (1159/256) ∧ Real.sin (1159/256) ≤ (-153582489/156250000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt291 : ((-159941281/1000000000) ≤ Real.cos (4661/1024) ∧ Real.cos (4661/1024) ≤ (-1599412809/10000000000)) ∧ ((-9871265303/10000000000) ≤ Real.sin (4661/1024) ∧ Real.sin (4661/1024) ≤ (-4935632651/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt292 : ((-1367636939/10000000000) ≤ Real.cos (4685/1024) ∧ Real.cos (4685/1024) ≤ (-683818469/5000000000)) ∧ ((-9906037009/10000000000) ≤ Real.sin (4685/1024) ∧ Real.sin (4685/1024) ≤ (-619127313/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt293 : ((-1135109837/10000000000) ≤ Real.cos (4709/1024) ∧ Real.cos (4709/1024) ≤ (-283777459/2500000000)) ∧ ((-1987073483/2000000000) ≤ Real.sin (4709/1024) ∧ Real.sin (4709/1024) ≤ (-4967683707/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt294 : ((-911684617/10000000000) ≤ Real.cos (1183/256) ∧ Real.cos (1183/256) ≤ (-113960577/1250000000)) ∧ ((-9958354843/10000000000) ≤ Real.sin (1183/256) ∧ Real.sin (1183/256) ≤ (-4979177421/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt295 : ((-343899739/5000000000) ≤ Real.cos (4755/1024) ∧ Real.cos (4755/1024) ≤ (-687799477/10000000000)) ∧ ((-4988159277/5000000000) ≤ Real.sin (4755/1024) ∧ Real.sin (4755/1024) ≤ (-9976318553/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp296 : (4689/32768) ≤ (((46:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 46 (by norm_num) (65/128) 130 256 (4689/32768) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp297 : (((46:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (609237/4194304) :=
  rpow_hi 46 (by norm_num) (129/256) 129 256 (609237/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp298 : (2941827/4194304) ≤ (((2:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (131/256) 131 256 (2941827/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp299 : (((2:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (11799217/16777216) :=
  rpow_hi 2 (by norm_num) (65/128) 130 256 (11799217/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp300 : (4781211/8388608) ≤ (((3:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (131/256) 131 256 (4781211/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp301 : (((3:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (300111/524288) :=
  rpow_hi 3 (by norm_num) (65/128) 130 256 (300111/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp302 : (2063357/4194304) ≤ (((4:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (131/256) 131 256 (2063357/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp303 : (((4:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (8298249/16777216) :=
  rpow_hi 4 (by norm_num) (65/128) 130 256 (8298249/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp304 : (1840703/4194304) ≤ (((5:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (131/256) 131 256 (1840703/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp305 : (((5:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1852313/4194304) :=
  rpow_hi 5 (by norm_num) (65/128) 130 256 (1852313/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp306 : (6706951/16777216) ≤ (((6:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (131/256) 131 256 (6706951/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp307 : (((6:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (6754063/16777216) :=
  rpow_hi 6 (by norm_num) (65/128) 130 256 (6754063/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp308 : (6198223/16777216) ≤ (((7:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (131/256) 131 256 (6198223/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp309 : (((7:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3122761/8388608) :=
  rpow_hi 7 (by norm_num) (65/128) 130 256 (3122761/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp310 : (5788841/16777216) ≤ (((8:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (131/256) 131 256 (5788841/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp311 : (((8:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (5836059/16777216) :=
  rpow_hi 8 (by norm_num) (65/128) 130 256 (5836059/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp312 : (1362561/4194304) ≤ (((9:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (131/256) 131 256 (1362561/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp313 : (((9:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (5497229/16777216) :=
  rpow_hi 9 (by norm_num) (65/128) 130 256 (5497229/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp314 : (5164175/16777216) ≤ (((10:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (131/256) 131 256 (5164175/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp315 : (((10:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2605419/8388608) :=
  rpow_hi 10 (by norm_num) (65/128) 130 256 (2605419/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp316 : (4918351/16777216) ≤ (((11:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (131/256) 131 256 (4918351/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp317 : (((11:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4964641/16777216) :=
  rpow_hi 11 (by norm_num) (65/128) 130 256 (4964641/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp318 : (4704163/16777216) ≤ (((12:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (131/256) 131 256 (4704163/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp319 : (((12:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1187513/4194304) :=
  rpow_hi 12 (by norm_num) (65/128) 130 256 (1187513/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp320 : (282211/1048576) ≤ (((13:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (131/256) 131 256 (282211/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp321 : (((13:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2280425/8388608) :=
  rpow_hi 13 (by norm_num) (65/128) 130 256 (2280425/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp322 : (1086837/4194304) ≤ (((14:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 14 (by norm_num) (131/256) 131 256 (1086837/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp323 : (((14:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4392401/16777216) :=
  rpow_hi 14 (by norm_num) (65/128) 130 256 (4392401/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp324 : (4196543/16777216) ≤ (((15:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 15 (by norm_num) (131/256) 131 256 (4196543/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp325 : (((15:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (530147/2097152) :=
  rpow_hi 15 (by norm_num) (65/128) 130 256 (530147/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp326 : (4060213/16777216) ≤ (((16:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 16 (by norm_num) (131/256) 131 256 (4060213/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp327 : (((16:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4104431/16777216) :=
  rpow_hi 16 (by norm_num) (65/128) 130 256 (4104431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp328 : (984047/4194304) ≤ (((17:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 17 (by norm_num) (131/256) 131 256 (984047/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp329 : (((17:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1989999/8388608) :=
  rpow_hi 17 (by norm_num) (65/128) 130 256 (1989999/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp330 : (1911363/8388608) ≤ (((18:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 18 (by norm_num) (131/256) 131 256 (1911363/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp331 : (((18:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (483267/2097152) :=
  rpow_hi 18 (by norm_num) (65/128) 130 256 (483267/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp332 : (3718411/16777216) ≤ (((19:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 19 (by norm_num) (131/256) 131 256 (3718411/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp333 : (((19:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3761431/16777216) :=
  rpow_hi 19 (by norm_num) (65/128) 130 256 (3761431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp334 : (3622081/16777216) ≤ (((20:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 20 (by norm_num) (131/256) 131 256 (3622081/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp335 : (((20:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3664721/16777216) :=
  rpow_hi 20 (by norm_num) (65/128) 130 256 (3664721/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp336 : (3532769/16777216) ≤ (((21:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 21 (by norm_num) (131/256) 131 256 (3532769/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp337 : (((21:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1787519/8388608) :=
  rpow_hi 21 (by norm_num) (65/128) 130 256 (1787519/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp338 : (3449663/16777216) ≤ (((22:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 22 (by norm_num) (131/256) 131 256 (3449663/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp339 : (((22:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1745787/8388608) :=
  rpow_hi 22 (by norm_num) (65/128) 130 256 (1745787/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp340 : (210755/1048576) ≤ (((23:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 23 (by norm_num) (131/256) 131 256 (210755/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp341 : (((23:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3413641/16777216) :=
  rpow_hi 23 (by norm_num) (65/128) 130 256 (3413641/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp342 : (3299435/16777216) ≤ (((24:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 24 (by norm_num) (131/256) 131 256 (3299435/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp343 : (((24:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (208791/1048576) :=
  rpow_hi 24 (by norm_num) (65/128) 130 256 (208791/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp344 : (3231227/16777216) ≤ (((25:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 25 (by norm_num) (131/256) 131 256 (3231227/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp345 : (((25:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3272117/16777216) :=
  rpow_hi 25 (by norm_num) (65/128) 130 256 (3272117/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp346 : (3167023/16777216) ≤ (((26:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 26 (by norm_num) (131/256) 131 256 (3167023/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp347 : (((26:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (400949/2097152) :=
  rpow_hi 26 (by norm_num) (65/128) 130 256 (400949/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp348 : (1553223/8388608) ≤ (((27:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 27 (by norm_num) (131/256) 131 256 (1553223/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp349 : (((27:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (196669/1048576) :=
  rpow_hi 27 (by norm_num) (65/128) 130 256 (196669/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp350 : (1524585/8388608) ≤ (((28:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 28 (by norm_num) (131/256) 131 256 (1524585/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp351 : (((28:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (772281/4194304) :=
  rpow_hi 28 (by norm_num) (65/128) 130 256 (772281/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp352 : (2994905/16777216) ≤ (((29:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 29 (by norm_num) (131/256) 131 256 (2994905/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp353 : (((29:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (758641/4194304) :=
  rpow_hi 29 (by norm_num) (65/128) 130 256 (758641/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp354 : (2943397/16777216) ≤ (((30:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 30 (by norm_num) (131/256) 131 256 (2943397/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp355 : (((30:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2982769/16777216) :=
  rpow_hi 30 (by norm_num) (65/128) 130 256 (2982769/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp356 : (1447211/8388608) ≤ (((31:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 31 (by norm_num) (131/256) 131 256 (1447211/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp357 : (((31:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1466757/8388608) :=
  rpow_hi 31 (by norm_num) (65/128) 130 256 (1466757/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp358 : (2847777/16777216) ≤ (((32:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 32 (by norm_num) (131/256) 131 256 (2847777/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp359 : (((32:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1443299/8388608) :=
  rpow_hi 32 (by norm_num) (65/128) 130 256 (1443299/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp360 : (1401643/8388608) ≤ (((33:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 33 (by norm_num) (131/256) 131 256 (1401643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp361 : (((33:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1420921/8388608) :=
  rpow_hi 33 (by norm_num) (65/128) 130 256 (1420921/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp362 : (690197/4194304) ≤ (((34:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 34 (by norm_num) (131/256) 131 256 (690197/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp363 : (((34:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2799085/16777216) :=
  rpow_hi 34 (by norm_num) (65/128) 130 256 (2799085/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp364 : (1360069/8388608) ≤ (((35:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 35 (by norm_num) (131/256) 131 256 (1360069/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp365 : (((35:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (344773/2097152) :=
  rpow_hi 35 (by norm_num) (65/128) 130 256 (344773/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp366 : (2681207/16777216) ≤ (((36:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 36 (by norm_num) (131/256) 131 256 (2681207/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp367 : (((36:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (84969/524288) :=
  rpow_hi 36 (by norm_num) (65/128) 130 256 (84969/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp368 : (2643877/16777216) ≤ (((37:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 37 (by norm_num) (131/256) 131 256 (2643877/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp369 : (((37:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2681439/16777216) :=
  rpow_hi 37 (by norm_num) (65/128) 130 256 (2681439/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp370 : (1304021/8388608) ≤ (((38:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 38 (by norm_num) (131/256) 131 256 (1304021/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp371 : (((38:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1322685/8388608) :=
  rpow_hi 38 (by norm_num) (65/128) 130 256 (1322685/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp372 : (2573605/16777216) ≤ (((39:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 39 (by norm_num) (131/256) 131 256 (2573605/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp373 : (((39:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2610705/16777216) :=
  rpow_hi 39 (by norm_num) (65/128) 130 256 (2610705/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp374 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (33/64) 132 256 (5867745/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp375 : (((2:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (11767313/16777216) :=
  rpow_hi 2 (by norm_num) (131/256) 131 256 (11767313/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp376 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (33/64) 132 256 (9521473/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp377 : (((3:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (9562427/16777216) :=
  rpow_hi 3 (by norm_num) (131/256) 131 256 (9562427/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp378 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (33/64) 132 256 (8208855/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp379 : (((4:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (8253433/16777216) :=
  rpow_hi 4 (by norm_num) (131/256) 131 256 (8253433/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp380 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (33/64) 132 256 (1829167/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp381 : (((5:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (7362817/16777216) :=
  rpow_hi 5 (by norm_num) (131/256) 131 256 (7362817/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp382 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (33/64) 132 256 (6660173/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp383 : (((6:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1676739/4194304) :=
  rpow_hi 6 (by norm_num) (131/256) 131 256 (1676739/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp384 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (33/64) 132 256 (768911/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp385 : (((7:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1549557/4194304) :=
  rpow_hi 7 (by norm_num) (131/256) 131 256 (1549557/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp386 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (33/64) 132 256 (2871005/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp387 : (((8:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (2894423/8388608) :=
  rpow_hi 8 (by norm_num) (131/256) 131 256 (2894423/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp388 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (33/64) 132 256 (5403665/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp389 : (((9:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (5450249/16777216) :=
  rpow_hi 9 (by norm_num) (131/256) 131 256 (5450249/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp390 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (33/64) 132 256 (2558967/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp391 : (((10:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1291045/4194304) :=
  rpow_hi 10 (by norm_num) (131/256) 131 256 (1291045/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp392 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (33/64) 132 256 (4872497/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp393 : (((11:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1229589/4194304) :=
  rpow_hi 11 (by norm_num) (131/256) 131 256 (1229589/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp394 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (33/64) 132 256 (2329361/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp395 : (((12:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (588021/2097152) :=
  rpow_hi 12 (by norm_num) (131/256) 131 256 (588021/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp396 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (33/64) 132 256 (4470361/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp397 : (((13:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (4515381/16777216) :=
  rpow_hi 13 (by norm_num) (131/256) 131 256 (4515381/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp398 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (33/64) 132 256 (4302763/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp399 : (((14:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (4347353/16777216) :=
  rpow_hi 14 (by norm_num) (131/256) 131 256 (4347353/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp400 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (33/64) 132 256 (4152385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp401 : (((15:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1049137/4194304) :=
  rpow_hi 15 (by norm_num) (131/256) 131 256 (1049137/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp402 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 16 (by norm_num) (33/64) 132 256 (4016477/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp403 : (((16:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (2030109/8388608) :=
  rpow_hi 16 (by norm_num) (131/256) 131 256 (2030109/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp404 : (3892865/16777216) ≤ (((17:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 17 (by norm_num) (33/64) 132 256 (3892865/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp405 : (((17:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (3936193/16777216) :=
  rpow_hi 17 (by norm_num) (131/256) 131 256 (3936193/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp406 : (118119/524288) ≤ (((18:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 18 (by norm_num) (33/64) 132 256 (118119/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp407 : (((18:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (3822731/16777216) :=
  rpow_hi 18 (by norm_num) (131/256) 131 256 (3822731/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp408 : (229743/1048576) ≤ (((19:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 19 (by norm_num) (33/64) 132 256 (229743/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp409 : (((19:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (232401/1048576) :=
  rpow_hi 19 (by norm_num) (131/256) 131 256 (232401/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp410 : (1789971/8388608) ≤ (((20:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 20 (by norm_num) (33/64) 132 256 (1789971/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp411 : (((20:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1811043/8388608) :=
  rpow_hi 20 (by norm_num) (131/256) 131 256 (1811043/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp412 : (3491003/16777216) ≤ (((21:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 21 (by norm_num) (33/64) 132 256 (3491003/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp413 : (((21:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1766387/8388608) :=
  rpow_hi 21 (by norm_num) (131/256) 131 256 (1766387/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp414 : (3408261/16777216) ≤ (((22:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 22 (by norm_num) (33/64) 132 256 (3408261/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp415 : (((22:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (862417/4194304) :=
  rpow_hi 22 (by norm_num) (131/256) 131 256 (862417/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp416 : (3331031/16777216) ≤ (((23:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 23 (by norm_num) (33/64) 132 256 (3331031/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp417 : (((23:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (3372085/16777216) :=
  rpow_hi 23 (by norm_num) (131/256) 131 256 (3372085/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp418 : (407341/2097152) ≤ (((24:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 24 (by norm_num) (33/64) 132 256 (407341/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp419 : (((24:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (206215/1048576) :=
  rpow_hi 24 (by norm_num) (131/256) 131 256 (206215/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp420 : (3190853/16777216) ≤ (((25:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 25 (by norm_num) (33/64) 132 256 (3190853/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp421 : (((25:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (6311/32768) :=
  rpow_hi 25 (by norm_num) (131/256) 131 256 (6311/32768) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp422 : (3126971/16777216) ≤ (((26:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 26 (by norm_num) (33/64) 132 256 (3126971/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp423 : (((26:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (791757/4194304) :=
  rpow_hi 26 (by norm_num) (131/256) 131 256 (791757/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp424 : (3066709/16777216) ≤ (((27:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 27 (by norm_num) (33/64) 132 256 (3066709/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp425 : (((27:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (3106451/16777216) :=
  rpow_hi 27 (by norm_num) (131/256) 131 256 (3106451/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp426 : (1504869/8388608) ≤ (((28:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 28 (by norm_num) (33/64) 132 256 (1504869/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp427 : (((28:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (3049175/16777216) :=
  rpow_hi 28 (by norm_num) (131/256) 131 256 (3049175/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp428 : (2955769/16777216) ≤ (((29:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 29 (by norm_num) (33/64) 132 256 (2955769/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp429 : (((29:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1497455/8388608) :=
  rpow_hi 29 (by norm_num) (131/256) 131 256 (1497455/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp430 : (1452275/8388608) ≤ (((30:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 30 (by norm_num) (33/64) 132 256 (1452275/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp431 : (((30:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1471701/8388608) :=
  rpow_hi 30 (by norm_num) (131/256) 131 256 (1471701/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp432 : (2855855/16777216) ≤ (((31:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 31 (by norm_num) (33/64) 132 256 (2855855/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp433 : (((31:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (2894427/16777216) :=
  rpow_hi 31 (by norm_num) (131/256) 131 256 (2894427/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp434 : (702371/4194304) ≤ (((32:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 32 (by norm_num) (33/64) 132 256 (702371/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp435 : (((32:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1423891/8388608) :=
  rpow_hi 32 (by norm_num) (131/256) 131 256 (1423891/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp436 : (2765259/16777216) ≤ (((33:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 33 (by norm_num) (33/64) 132 256 (2765259/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp437 : (((33:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (2803291/16777216) :=
  rpow_hi 33 (by norm_num) (131/256) 131 256 (2803291/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp438 : (2540477/16777216) ≤ (((40:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 40 (by norm_num) (131/256) 131 256 (2540477/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp439 : (((40:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2577355/16777216) :=
  rpow_hi 40 (by norm_num) (65/128) 130 256 (2577355/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp440 : (2723019/16777216) ≤ (((34:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 34 (by norm_num) (33/64) 132 256 (2723019/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp441 : (((34:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (2760793/16777216) :=
  rpow_hi 34 (by norm_num) (131/256) 131 256 (2760793/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp442 : (1341311/8388608) ≤ (((35:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 35 (by norm_num) (33/64) 132 256 (1341311/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp443 : (((35:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (2720143/16777216) :=
  rpow_hi 35 (by norm_num) (131/256) 131 256 (2720143/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (129/256)) (h3 : (93/80) ≤ t) (h4 : t ≤ (747/640)) : ZC σ t := by
  refine ⟨53, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (93/80) ≤ t ∧ t ≤ (747/640) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-127/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11831203/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (844925/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (848771/1048576) := imul_nn (844925/1048576) (848771/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (827/1024) (1923/1048576) (by norm_num) hx2
  have hc2 : (6898958871/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3462737897/5000000000) := cos_encl2 _ (827/1024) (isub (6898958871/10000000000) (3462737897/5000000000) (imul_nn (21600661/31250000) (1382444629/2000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-13252649/10000000000) (13252649/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3606866577/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3619549089/5000000000) := sin_encl2 _ (827/1024) (iadd (3606866577/5000000000) (3619549089/5000000000) (imul_nn (7226409589/10000000000) (7226421743/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-2535287/2000000000) (2535287/2000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (48651089/100000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1224263013/2500000000) := imul_nn (48651089/100000000) (1224263013/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (5087086041/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (5118816619/10000000000) := imul_nn (5087086041/10000000000) (5118816619/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (148651089/100000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3724263013/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (5087086041/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (5118816619/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (602803/1048576) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (669587/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (672365/524288) := imul_nn (669587/524288) (672365/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2621/2048) (1389/524288) (by norm_num) hx3
  have hc3 : (568764209/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (144729471/500000000) := cos_encl2 _ (2621/2048) (isub (568764209/2000000000) (144729471/500000000) (imul_nn (2869200197/10000000000) (717302567/2500000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-1586197/625000000) (1586197/625000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9571907353/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9587143813/10000000000) := sin_encl2 _ (2621/2048) (iadd (9571907353/10000000000) (9587143813/10000000000) (imul_nn (9579508773/10000000000) (9579542393/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-380071/500000000) (380071/500000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (408712353/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1671192469/10000000000) := imul_nn (408712353/2500000000) (1671192469/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (687834557/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5535141677/10000000000) := imul_nn (687834557/1250000000) (5535141677/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (2062494789/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16568244521/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (10589762497/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1331744787/1250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (4171651/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1689703/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1696665/1048576) := imul_nn (1689703/1048576) (1696665/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3307/2048) (3481/1048576) (by norm_num) hx4
  have hc4 : (-472521543/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-203094213/5000000000) := cos_encl2 _ (3307/2048) (isub (-472521543/10000000000) (-203094213/5000000000) (imul_py (-109839049/2500000000) (-439353773/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-33165347/10000000000) (33165347/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (2497207511/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4995901097/5000000000) := sin_encl2 _ (3307/2048) (iadd (2497207511/2500000000) (4995901097/5000000000) (imul_nn (9990288593/10000000000) (1998068729/2000000000) pt6.2 hd4.1 (by norm_num)) (imul_nx (-1458549/10000000000) (1458549/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-59065207/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-100998661/5000000000) := imul_px (-59065207/2500000000) (-100998661/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (993488141/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4995902289/10000000000) := imul_nn (993488141/2000000000) (4995902289/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (4065924371/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (16366247199/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (7778601601/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3129972117/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3727987/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1961369/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1969767/1048576) := imul_nn (1961369/1048576) (1969767/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3839/2048) (4199/1048576) (by norm_num) hx5
  have hc5 : (-94652753/312500000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2952440091/10000000000) := cos_encl2 _ (3839/2048) (isub (-94652753/312500000) (-2952440091/10000000000) (imul_py (-747669021/2500000000) (-2990652103/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-9553003/2500000000) (9553003/2500000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2382566659/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9554295343/10000000000) := sin_encl2 _ (3839/2048) (iadd (2382566659/2500000000) (9554295343/10000000000) (imul_nn (4771121367/5000000000) (1908463849/2000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-5988049/5000000000) (5988049/5000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-677280231/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1312095913/10000000000) := imul_px (-677280231/5000000000) (-1312095913/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (1058838073/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4272812431/10000000000) := imul_nn (1058838073/2500000000) (4272812431/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (7454568511/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (7527075643/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (9896277747/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2490334127/1250000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (850187/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (545917/262144) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (548227/262144) := imul_nn (545917/262144) (548227/262144) hT hL6 (by norm_num)
  have hd6 := dtrig _ (2137/1024) (1155/262144) (by norm_num) hx6
  have hc6 : (-1243348397/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4896704479/10000000000) := cos_encl2 _ (2137/1024) (isub (-1243348397/2500000000) (-4896704479/10000000000) (imul_py (-987014597/2000000000) (-2467512541/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-38320603/10000000000) (38320603/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (8675588319/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (217979009/250000000) := sin_encl2 _ (2137/1024) (iadd (8675588319/10000000000) (217979009/250000000) (imul_nn (8697332129/10000000000) (173948331/200000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-2174381/1000000000) (2174381/1000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-2030380097/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1985127683/10000000000) := imul_px (-2030380097/10000000000) (-1985127683/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (3517090037/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3559583481/10000000000) := imul_nn (3517090037/10000000000) (3559583481/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (515150277/400000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (13069023603/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (23309645531/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (23482256497/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6293171/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (1185919/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1190785/524288) := imul_nn (1185919/524288) (1190785/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2321/1024) (2433/524288) (by norm_num) hx7
  have hc7 : (-3222827581/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-6374349741/10000000000) := cos_encl2 _ (2321/1024) (isub (-3222827581/5000000000) (-6374349741/10000000000) (imul_py (-3205018481/5000000000) (-6409967941/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-178091/50000000) (178091/50000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (3822774493/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (3852562101/5000000000) := sin_encl2 _ (2321/1024) (iadd (3822774493/5000000000) (3852562101/5000000000) (imul_nn (7675295271/10000000000) (7675377917/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-5949257/2000000000) (5949257/2000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1218114789/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-2391032751/10000000000) := imul_px (-1218114789/5000000000) (-2391032751/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (716965603/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2912264309/10000000000) := imul_nn (716965603/2500000000) (2912264309/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (10442527347/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2669497713/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (26177507943/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (13197260403/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5883653/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (316847/131072) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (318161/131072) := imul_nn (316847/131072) (318161/131072) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4961/2048) (657/131072) (by norm_num) hx8
  have hc8 : (-7556159147/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7490019261/10000000000) := cos_encl2 _ (4961/2048) (isub (-7556159147/10000000000) (-7490019261/10000000000) (imul_py (-376156823/500000000) (-1880760487/2500000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-33022687/10000000000) (33022687/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (6550258561/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (3312880477/5000000000) := sin_encl2 _ (4961/2048) (iadd (6550258561/10000000000) (3312880477/5000000000) (imul_nn (52703747/80000000) (329402557/500000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-18854907/5000000000) (18854907/5000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2671506767/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2626697677/10000000000) := imul_px (-2671506767/10000000000) (-2626697677/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (2297130133/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1171280599/5000000000) := imul_nn (2297130133/10000000000) (1171280599/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (388551029/500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (322051727/400000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (7118659519/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (7184270501/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5544609/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (2678349/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2689459/1048576) := imul_nn (2678349/1048576) (2689459/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (2621/1024) (5555/1048576) (by norm_num) hx9
  have hc9 : (-1676529699/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-416214363/500000000) := cos_encl2 _ (2621/1024) (isub (-1676529699/2000000000) (-416214363/500000000) (imul_py (-8353526489/10000000000) (-4176704633/5000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-14561003/5000000000) (14561003/5000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (2726406493/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (5541398429/10000000000) := sin_encl2 _ (2621/1024) (iadd (2726406493/5000000000) (5541398429/10000000000) (imul_nn (5497067137/10000000000) (2748572139/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-44254151/10000000000) (44254151/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-1397108749/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-550209499/2000000000) := imul_px (-1397108749/5000000000) (-550209499/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (1802069899/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1847133691/10000000000) := imul_nn (1802069899/10000000000) (1847133691/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (2488401541/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (66253071/125000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (1211068319/400000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (6116843139/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2628957/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (2806733/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2818099/1048576) := imul_nn (2806733/1048576) (2818099/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5493/2048) (5683/1048576) (by norm_num) hx10
  have hc10 : (-8986939119/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-4469368993/5000000000) := cos_encl2 _ (5493/2048) (isub (-8986939119/10000000000) (-4469368993/5000000000) (imul_py (-8962904371/10000000000) (-4481386367/5000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-6008687/2500000000) (6008687/2500000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (4386033663/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (4483251859/10000000000) := sin_encl2 _ (5493/2048) (iadd (4386033663/10000000000) (4483251859/10000000000) (imul_nn (886922039/2000000000) (4434675327/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-12144133/2500000000) (12144133/2500000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2841921001/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-280136559/1000000000) := imul_px (-2841921001/10000000000) (-280136559/1000000000) hp10 hc10 (by norm_num)
  have hi10 : (1374565827/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1417729379/10000000000) := imul_nn (1374565827/10000000000) (1417729379/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2134882081/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (249888009/1000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (15825636901/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (16000972537/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2505679/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (730633/262144) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (733687/262144) := imul_nn (730633/262144) (733687/262144) hT hL11 (by norm_num)
  have hd11 := dtrig _ (715/256) (1527/262144) (by norm_num) hx11
  have hc11 : (-1883667093/2000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-234459469/250000000) := cos_encl2 _ (715/256) (isub (-1883667093/2000000000) (-234459469/250000000) (imul_py (-4699218419/5000000000) (-9398277387/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-19898627/10000000000) (19898627/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (13129859/39062500) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (694158891/2000000000) := sin_encl2 _ (715/256) (iadd (13129859/39062500) (694158891/2000000000) (imul_nn (3415990201/10000000000) (1708024079/5000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-54746297/10000000000) (54746297/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2839736139/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2801323737/10000000000) := imul_px (-2839736139/10000000000) (-2801323737/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1004004271/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1046484327/10000000000) := imul_nn (1004004271/10000000000) (1046484327/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (-352427029/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (-302443647/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (32655278073/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (33048429401/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4796379/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (3029025/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (3041247/1048576) := imul_nn (3029025/1048576) (3041247/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (741/256) (6111/1048576) (by norm_num) hx12
  have hc12 : (-4855302523/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9681935441/10000000000) := cos_encl2 _ (741/256) (isub (-4855302523/5000000000) (-9681935441/10000000000) (imul_py (-9696352577/10000000000) (-969618791/1000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-14252469/10000000000) (14252469/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (2389005583/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (156379121/625000000) := sin_encl2 _ (741/256) (iadd (2389005583/10000000000) (156379121/625000000) (imul_nn (2445514993/10000000000) (1222778263/5000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-5650941/1000000000) (5650941/1000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-560642381/2000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-345991789/1250000000) := imul_px (-560642381/2000000000) (-345991789/1250000000) hp12 hc12 (by norm_num)
  have hi12 : (170746091/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (45142791/625000000) := imul_nn (170746091/2500000000) (45142791/625000000) hp12 hs12 (by norm_num)
  have hS12 : (-3508065963/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-3070377959/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (33338262437/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (33770714057/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4606771/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (3126595/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3139261/1048576) := imul_nn (3126595/1048576) (3139261/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (6119/2048) (6333/1048576) (by norm_num) hx13
  have hc13 : (-9891213577/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1974505733/2000000000) := cos_encl2 _ (6119/2048) (isub (-9891213577/10000000000) (-1974505733/2000000000) (imul_py (-4940980619/5000000000) (-2470445251/2500000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-9252339/10000000000) (9252339/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (368057351/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (795811959/5000000000) := sin_encl2 _ (6119/2048) (iadd (368057351/2500000000) (795811959/5000000000) (imul_nn (153191269/1000000000) (191492579/1250000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-29841643/5000000000) (29841643/5000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-85729079/312500000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-135542389/500000000) := imul_px (-85729079/312500000) (-135542389/500000000) hp13 hc13 (by norm_num)
  have hi13 : (80850407/2000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (441437287/10000000000) := imul_nn (80850407/2000000000) (441437287/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-6251396491/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-5781225739/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (4217814309/1250000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (2138259459/625000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4437911/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14 : (1608465/524288) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1615087/524288) := imul_nn (1608465/524288) (1615087/524288) hT hL14 (by norm_num)
  have hd14 := dtrig _ (787/256) (3311/524288) (by norm_num) hx14
  have hc14 : (-998156397/1000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-997286181/1000000000) := cos_encl2 _ (787/256) (isub (-998156397/1000000000) (-997286181/1000000000) (imul_py (-997731237/1000000000) (-997711341/1000000000) pt36.1 hd14.1 (by norm_num)) (imul_px (-10629/25000000) (10629/25000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (610206979/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (736238477/10000000000) := sin_encl2 _ (787/256) (iadd (610206979/10000000000) (736238477/10000000000) (imul_nn (134643203/2000000000) (673229441/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-15752259/2500000000) (15752259/2500000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-2667686621/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-263802249/1000000000) := imul_px (-2667686621/10000000000) (-263802249/1000000000) hp14 hc14 (by norm_num)
  have hi14 : (10088251/625000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (49192029/2500000000) := imul_nn (10088251/625000000) (49192029/2500000000) hp14 hs14 (by norm_num)
  have hS14 : (-1114885389/1250000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-8419248229/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (4237990811/1250000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (1720445973/500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (2143137/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4331861/16777216) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15 : (1650349/524288) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1657171/524288) := imul_nn (1650349/524288) (1657171/524288) hT hL15 (by norm_num)
  have hd15 := dtrig _ (1615/512) (3411/524288) (by norm_num) hx15
  have hc15 : (-625001221/625000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-2499538723/2500000000) := cos_encl2 _ (1615/512) (isub (-625001221/625000000) (-2499538723/2500000000) (imul_py (-399967721/400000000) (-9998981403/10000000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-826511/10000000000) (826511/10000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (-192093209/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-12396339/2000000000) := sin_encl2 _ (1615/512) (iadd (-192093209/10000000000) (-12396339/2000000000) (imul_py (-127038797/10000000000) (-127036107/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_nx (-16263603/2500000000) (16263603/2500000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-1290997703/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-2554347/10000000) := imul_px (-1290997703/5000000000) (-2554347/10000000) hp15 hc15 (by norm_num)
  have hi15 : (-24799141/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-15835197/10000000000) := imul_px (-24799141/5000000000) (-15835197/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (-5750539259/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-10973595229/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (16927164103/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (34393084263/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4149121/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2097153/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16 : (1689703/524288) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (1696665/524288) := imul_nn (1689703/524288) (1696665/524288) hT hL16 (by norm_num)
  have hd16 := dtrig _ (3307/1024) (3481/524288) (by norm_num) hx16
  have hc16 : (-2491805447/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-4977672551/5000000000) := cos_encl2 _ (3307/1024) (isub (-2491805447/2500000000) (-4977672551/5000000000) (imul_py (-9961393227/10000000000) (-9961173663/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_nx (-5828561/10000000000) (5828561/10000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-944002353/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-12682907/156250000) := sin_encl2 _ (3307/1024) (iadd (-944002353/10000000000) (-12682907/156250000) (imul_py (-219465969/2500000000) (-35113781/400000000) pt42.2 hd16.1 (by norm_num)) (imul_nx (-66138477/10000000000) (66138477/10000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-622951659/2500000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-2462025369/10000000000) := imul_px (-622951659/2500000000) (-2462025369/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (-236000701/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-50185123/2500000000) := imul_px (-236000701/10000000000) (-50185123/2500000000) hp16 hs16 (by norm_num)
  have hS16 : (-6996442577/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-6717810299/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (6723665501/2000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (34192343771/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (4024285/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (4069075/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17 : (107925/32768) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (108363/32768) := imul_nn (107925/32768) (108363/32768) hT hL17 (by norm_num)
  have hd17 := dtrig _ (6759/2048) (219/32768) (by norm_num) hx17
  have hc17 : (-9884897161/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-1232944071/1250000000) := cos_encl2 _ (6759/2048) (isub (-9884897161/10000000000) (-1232944071/1250000000) (imul_py (-987433513/1000000000) (-9874114599/10000000000) pt45.1 hd17.1 (by norm_num)) (imul_nx (-10562031/10000000000) (10562031/10000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-329268703/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-1514320951/10000000000) := sin_encl2 _ (6759/2048) (iadd (-329268703/2000000000) (-1514320951/10000000000) (imul_py (-1580349881/10000000000) (-316062917/2000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-32996817/5000000000) (32996817/5000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-299680143/1250000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-591482917/2500000000) := imul_px (-299680143/1250000000) (-591482917/2500000000) hp17 hc17 (by norm_num)
  have hi17 : (-49912149/1250000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-363234227/10000000000) := imul_px (-49912149/1250000000) (-363234227/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (-8195163149/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-7900776133/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (33219030313/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (4228638693/1250000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3910029/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1977215/8388608) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18 : (3522997/1048576) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (3537483/1048576) := imul_nn (3522997/1048576) (3537483/1048576) hT hL18 (by norm_num)
  have hd18 := dtrig _ (6895/2048) (7243/1048576) (by norm_num) hx18
  have hc18 : (-9763121427/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9732052549/10000000000) := cos_encl2 _ (6895/2048) (isub (-9763121427/10000000000) (-9732052549/10000000000) (imul_py (-4873851631/5000000000) (-4873735357/5000000000) pt48.1 hd18.1 (by norm_num)) (imul_nx (-3083633/2000000000) (3083633/2000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-2299434301/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-2164717247/10000000000) := sin_encl2 _ (6895/2048) (iadd (-2299434301/10000000000) (-2164717247/10000000000) (imul_py (-174383/781250) (-558012287/2500000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-67331901/10000000000) (67331901/10000000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-575297777/2500000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-567028041/2500000000) := imul_px (-575297777/2500000000) (-567028041/2500000000) hp18 hc18 (by norm_num)
  have hi18 : (-541982173/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-504500103/10000000000) := imul_px (-541982173/10000000000) (-504500103/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (-9345758703/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-1806966443/1000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (1633852407/500000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (33324609441/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3804939/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (15035/65536) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19 : (3588921/1048576) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (3603655/1048576) := imul_nn (3588921/1048576) (3603655/1048576) hT hL19 (by norm_num)
  have hd19 := dtrig _ (439/128) (7367/1048576) (by norm_num) hx19
  have hc19 : (-2401957773/2500000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-74747427/78125000) := cos_encl2 _ (439/128) (isub (-2401957773/2500000000) (-74747427/78125000) (imul_py (-9587869191/10000000000) (-9587632557/10000000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-19961901/10000000000) (19961901/10000000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-363577841/1250000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2773829259/10000000000) := sin_encl2 _ (439/128) (iadd (-363577841/1250000000) (-2773829259/10000000000) (imul_py (-2774669/9765625) (-2841190931/10000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-8420209/1250000000) (8420209/1250000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-551047289/2500000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1084935761/5000000000) := imul_px (-551047289/2500000000) (-1084935761/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (-667284283/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-629082389/10000000000) := imul_px (-667284283/10000000000) (-629082389/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-10447853281/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-1264970997/625000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (32009763857/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (8173881763/2500000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3707853/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1875751/8388608) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20 : (1825853/524288) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (1833411/524288) := imul_nn (1825853/524288) (1833411/524288) hT hL20 (by norm_num)
  have hd20 := dtrig _ (7147/2048) (3779/524288) (by norm_num) hx20
  have hc20 : (-9424633483/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-9375208179/10000000000) := cos_encl2 _ (7147/2048) (isub (-9424633483/10000000000) (-9375208179/10000000000) (imul_py (-9400042923/10000000000) (-9399798739/10000000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-153691/62500000) (153691/62500000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-869845113/2500000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-835945811/2500000000) := sin_encl2 _ (7147/2048) (iadd (-869845113/2500000000) (-835945811/2500000000) (imul_py (-42645327/125000000) (-26652637/78125000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-16938573/2500000000) (16938573/2500000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-2107413493/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-207197033/1000000000) := imul_px (-2107413493/10000000000) (-207197033/1000000000) hp20 hc20 (by norm_num)
  have hi20 : (-778013631/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-92374211/1250000000) := imul_px (-778013631/10000000000) (-92374211/1250000000) hp20 hs20 (by norm_num)
  have hS20 : (-4600624011/2000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-11155753141/5000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (15615875113/5000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (7989133341/2500000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (904451/4194304) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3661091/16777216) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21 : (3711167/1048576) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (3726145/1048576) := imul_nn (3711167/1048576) (3726145/1048576) hT hL21 (by norm_num)
  have hd21 := dtrig _ (7263/2048) (7489/1048576) (by norm_num) hx21
  have hc21 : (-2304990691/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9163473199/10000000000) := cos_encl2 _ (7263/2048) (isub (-2304990691/2500000000) (-9163473199/10000000000) (imul_py (-9191835199/10000000000) (-2297900191/2500000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-5625513/2000000000) (5625513/2000000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-250246467/625000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-193627281/500000000) := sin_encl2 _ (7263/2048) (iadd (-250246467/625000000) (-193627281/500000000) (imul_py (-3938294769/10000000000) (-3938194323/10000000000) pt57.2 hd21.1 (by norm_num)) (imul_nx (-65648703/10000000000) (65648703/10000000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-1005981049/5000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-1975992321/10000000000) := imul_px (-1005981049/5000000000) (-1975992321/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-873732651/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-835067691/10000000000) := imul_px (-873732651/10000000000) (-835067691/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-25015082153/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-24287498603/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (1214320703/400000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (31121465673/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3533983/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3576917/16777216) := rpow_mid 22 (by norm_num) rp61 rp62 h1 h2
  have hx22 : (1883943/524288) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (1891545/524288) := imul_nn (1883943/524288) (1891545/524288) hT hL22 (by norm_num)
  have hd22 := dtrig _ (3687/1024) (3801/524288) (by norm_num) hx22
  have hc22 : (-8997109809/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-8932634051/10000000000) := cos_encl2 _ (3687/1024) (isub (-8997109809/10000000000) (-8932634051/10000000000) (imul_py (-8964989731/10000000000) (-8964754129/10000000000) pt60.1 hd22.1 (by norm_num)) (imul_nx (-16060039/5000000000) (16060039/5000000000) pt60.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-1123863197/2500000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-1091336753/2500000000) := sin_encl2 _ (3687/1024) (iadd (-1123863197/2500000000) (-1091336753/2500000000) (imul_py (-4430458117/10000000000) (-4430341683/10000000000) pt60.2 hd22.1 (by norm_num)) (imul_nx (-64994671/10000000000) (64994671/10000000000) pt60.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-959095807/5000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-1881586127/10000000000) := imul_px (-959095807/5000000000) (-1881586127/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-958434433/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-459762279/5000000000) := imul_px (-958434433/10000000000) (-459762279/5000000000) hp22 hs22 (by norm_num)
  have hS22 : (-26933273767/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-2616908473/1000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (14699791571/5000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (6040388223/2000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3455703/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1749147/8388608) := rpow_mid 23 (by norm_num) rp64 rp65 h1 h2
  have hx23 : (955509/262144) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (959371/262144) := imul_nn (955509/262144) (959371/262144) hT hL23 (by norm_num)
  have hd23 := dtrig _ (935/256) (1931/262144) (by norm_num) hx23
  have hc23 : (-2189946057/2500000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-108594137/125000000) := cos_encl2 _ (935/256) (isub (-2189946057/2500000000) (-108594137/125000000) (imul_py (-4361887967/5000000000) (-4361769627/5000000000) pt63.1 hd23.1 (by norm_num)) (imul_nx (-18004147/5000000000) (18004147/5000000000) pt63.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-309536697/625000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-4823932713/10000000000) := sin_encl2 _ (935/256) (iadd (-309536697/625000000) (-4823932713/10000000000) (imul_py (-1222081561/2500000000) (-4888193621/10000000000) pt63.2 hd23.1 (by norm_num)) (imul_nx (-16065227/2500000000) (16065227/2500000000) pt63.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-1826542653/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-44735561/250000000) := imul_px (-1826542653/10000000000) (-44735561/250000000) hp23 hc23 (by norm_num)
  have hi23 : (-1032686587/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-496807061/5000000000) := imul_px (-1032686587/10000000000) (-496807061/5000000000) hp23 hs23 (by norm_num)
  have hS23 : (-1437990821/500000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-2795850717/1000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (5673379311/2000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (29208326993/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3382381/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (3424637/16777216) := rpow_mid 24 (by norm_num) rp67 rp68 h1 h2
  have hx24 : (3873951/1048576) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (3890017/1048576) := imul_nn (3873951/1048576) (3890017/1048576) hT hL24 (by norm_num)
  have hd24 := dtrig _ (3791/1024) (8033/1048576) (by norm_num) hx24
  have hc24 : (-1702065417/2000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (-263394359/312500000) := cos_encl2 _ (3791/1024) (isub (-1702065417/2000000000) (-263394359/312500000) (imul_py (-1693919511/2000000000) (-4234674509/5000000000) pt66.1 hd24.1 (by norm_num)) (imul_nx (-4072953/1000000000) (4072953/1000000000) pt66.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24 : (-2690727259/5000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (-5251529603/10000000000) := sin_encl2 _ (3791/1024) (iadd (-2690727259/5000000000) (-5251529603/10000000000) (imul_py (-5316570067/10000000000) (-2658207027/5000000000) pt66.2 hd24.1 (by norm_num)) (imul_nx (-64884451/10000000000) (64884451/10000000000) pt66.1 hd24.2 (by norm_num)) (by norm_num))
  have hr24 : (-10857277/62500000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (-21240713/125000000) := imul_px (-10857277/62500000) (-21240713/125000000) hp24 hc24 (by norm_num)
  have hi24 : (-549242743/5000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (-1058737871/10000000000) := imul_px (-549242743/5000000000) (-1058737871/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (-1524849037/500000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (-2965776421/1000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (27268411069/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (14074794561/5000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (1656757/8388608) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (1677723/8388608) := rpow_mid 25 (by norm_num) rp70 rp71 h1 h2
  have hx25 : (3923711/1048576) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (3939585/1048576) := imul_nn (3923711/1048576) (3939585/1048576) hT hL25 (by norm_num)
  have hd25 := dtrig _ (7679/2048) (7937/1048576) (by norm_num) hx25
  have hc25 : (-1650323271/2000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (-408245767/500000000) := cos_encl2 _ (7679/2048) (isub (-1650323271/2000000000) (-408245767/500000000) (imul_py (-4104191711/5000000000) (-8208148273/10000000000) pt69.1 hd25.1 (by norm_num)) (imul_nx (-43232933/10000000000) (43232933/10000000000) pt69.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25 : (-5773737693/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (-2824655211/5000000000) := sin_encl2 _ (7679/2048) (iadd (-5773737693/10000000000) (-2824655211/5000000000) (imul_py (-5711605869/10000000000) (-2855721123/5000000000) pt69.2 hd25.1 (by norm_num)) (imul_nx (-3883239/625000000) (3883239/625000000) pt69.1 hd25.2 (by norm_num)) (by norm_num))
  have hr25 : (-1650324649/10000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (-322515503/2000000000) := imul_px (-1650324649/10000000000) (-322515503/2000000000) hp25 hc25 (by norm_num)
  have hi25 : (-1154748503/10000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (-278935867/2500000000) := imul_px (-1154748503/10000000000) (-278935867/2500000000) hp25 hs25 (by norm_num)
  have hS25 : (-32147305389/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (-1250813669/400000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (13056831283/5000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (13516922827/5000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (1624335/8388608) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (3290285/16777216) := rpow_mid 26 (by norm_num) rp73 rp74 h1 h2
  have hx26 : (62055/16384) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (62313/16384) := imul_nn (62055/16384) (62313/16384) hT hL26 (by norm_num)
  have hd26 := dtrig _ (7773/2048) (129/16384) (by norm_num) hx26
  have hc26 : (-319422621/400000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-7889542489/10000000000) := cos_encl2 _ (7773/2048) (isub (-319422621/400000000) (-7889542489/10000000000) (imul_py (-7937677027/10000000000) (-7937430987/10000000000) pt72.1 hd26.1 (by norm_num)) (imul_nx (-23944249/5000000000) (23944249/5000000000) pt72.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26 : (-3072353993/5000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (-6019524299/10000000000) := sin_encl2 _ (7773/2048) (iadd (-3072353993/5000000000) (-6019524299/10000000000) (imul_py (-3041105203/5000000000) (-6082021879/10000000000) pt72.2 hd26.1 (by norm_num)) (imul_nx (-3124879/500000000) (3124879/500000000) pt72.1 hd26.2 (by norm_num)) (by norm_num))
  have hr26 : (-783049657/5000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-1527698039/10000000000) := imul_px (-783049657/5000000000) (-1527698039/10000000000) hp26 hc26 (by norm_num)
  have hi26 : (-1205077203/10000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (-1165595531/10000000000) := imul_px (-1205077203/10000000000) (-1165595531/10000000000) hp26 hs26 (by norm_num)
  have hS26 : (-33713404703/10000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (-8199509941/2500000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (24908585363/10000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (25868250123/10000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (199217/1048576) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (3228779/16777216) := rpow_mid 27 (by norm_num) rp76 rp77 h1 h2
  have hx27 : (1004381/262144) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (1008547/262144) := imul_nn (1004381/262144) (1008547/262144) hT hL27 (by norm_num)
  have hd27 := dtrig _ (7863/2048) (2083/262144) (by norm_num) hx27
  have hc27 : (-7713868601/10000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-761151961/1000000000) := cos_encl2 _ (7863/2048) (isub (-7713868601/10000000000) (-761151961/1000000000) (imul_py (-3831407531/5000000000) (-7662573149/10000000000) pt75.1 hd27.1 (by norm_num)) (imul_nx (-51053539/10000000000) (51053539/10000000000) pt75.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27 : (-6485938671/10000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (-1272791631/2000000000) := sin_encl2 _ (7863/2048) (iadd (-6485938671/10000000000) (-1272791631/2000000000) (imul_py (-803131229/1250000000) (-3212423497/5000000000) pt75.2 hd27.1 (by norm_num)) (imul_nx (-60888839/10000000000) (60888839/10000000000) pt75.1 hd27.2 (by norm_num)) (by norm_num))
  have hr27 : (-1484535751/10000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-57843937/400000000) := imul_px (-1484535751/10000000000) (-57843937/400000000) hp27 hc27 (by norm_num)
  have hi27 : (-1248220359/10000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (-1209076549/10000000000) := imul_px (-1248220359/10000000000) (-1209076549/10000000000) hp27 hs27 (by norm_num)
  have hS27 : (-17598970227/5000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (-34244138189/10000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (5915091251/2500000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (12329586787/5000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (3129591/16777216) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (1585299/8388608) := rpow_mid 28 (by norm_num) rp79 rp80 h1 h2
  have hx28 : (4061541/1048576) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (4078235/1048576) := imul_nn (4061541/1048576) (4078235/1048576) hT hL28 (by norm_num)
  have hd28 := dtrig _ (7949/2048) (8347/1048576) (by norm_num) hx28
  have hc28 : (-7439998423/10000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-366622113/500000000) := cos_encl2 _ (7949/2048) (isub (-7439998423/10000000000) (-366622113/500000000) (imul_py (-3693168677/5000000000) (-7386103329/10000000000) pt78.1 hd28.1 (by norm_num)) (imul_nx (-53661069/10000000000) (53661069/10000000000) pt78.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28 : (-1699966823/2500000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (-6682058499/10000000000) := sin_encl2 _ (7949/2048) (iadd (-1699966823/2500000000) (-6682058499/10000000000) (imul_py (-3370534843/5000000000) (-1348171221/2000000000) pt78.2 hd28.1 (by norm_num)) (imul_nx (-29398803/5000000000) (29398803/5000000000) pt78.1 hd28.2 (by norm_num)) (by norm_num))
  have hr28 : (-1406028517/10000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-683890143/5000000000) := imul_px (-1406028517/10000000000) (-683890143/5000000000) hp28 hc28 (by norm_num)
  have hi28 : (-64252751/500000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (-77903681/625000000) := imul_px (-64252751/500000000) (-77903681/625000000) hp28 hs28 (by norm_num)
  have hS28 : (-36603968971/10000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (-1424476739/400000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (699228437/312500000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (11706357339/5000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (1537369/8388608) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (3115453/16777216) := rpow_mid 29 (by norm_num) rp82 rp83 h1 h2
  have hx29 : (4104609/1048576) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (4121183/1048576) := imul_nn (4104609/1048576) (4121183/1048576) hT hL29 (by norm_num)
  have hd29 := dtrig _ (8033/2048) (8287/1048576) (by norm_num) hx29
  have hc29 : (-3579668877/5000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-7047867607/10000000000) := cos_encl2 _ (8033/2048) (isub (-3579668877/5000000000) (-7047867607/10000000000) (imul_py (-1775928401/2500000000) (-7103491757/10000000000) pt81.1 hd29.1 (by norm_num)) (imul_nx (-1112483/200000000) (1112483/200000000) pt81.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29 : (-7094411953/10000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (-1745477361/2500000000) := sin_encl2 _ (8033/2048) (iadd (-7094411953/10000000000) (-1745477361/2500000000) (imul_py (-35191353/50000000) (-7038050797/10000000000) pt81.2 hd29.1 (by norm_num)) (imul_nx (-56141353/10000000000) (56141353/10000000000) pt81.1 hd29.2 (by norm_num)) (by norm_num))
  have hr29 : (-265891317/2000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-80728331/625000000) := imul_px (-265891317/2000000000) (-80728331/625000000) hp29 hc29 (by norm_num)
  have hi29 : (-658700079/5000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (-1279565231/10000000000) := imul_px (-658700079/5000000000) (-1279565231/10000000000) hp29 hs29 (by norm_num)
  have hS29 : (-9483356389/2500000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (-36903571771/10000000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (10528954913/5000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (22133149447/10000000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (3022657/16777216) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (3063089/16777216) := rpow_mid 30 (by norm_num) rp85 rp86 h1 h2
  have hx30 : (1036489/262144) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (1040695/262144) := imul_nn (1036489/262144) (1040695/262144) hT hL30 (by norm_num)
  have hd30 := dtrig _ (4057/1024) (2103/262144) (by norm_num) hx30
  have hc30 : (-3439267057/5000000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-422560621/625000000) := cos_encl2 _ (4057/1024) (isub (-3439267057/5000000000) (-422560621/625000000) (imul_py (-6819861753/10000000000) (-6819642297/10000000000) pt84.1 hd30.1 (by norm_num)) (imul_nx (-58672361/10000000000) (58672361/10000000000) pt84.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30 : (-3684180837/5000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-7258704261/10000000000) := sin_encl2 _ (4057/1024) (iadd (-3684180837/5000000000) (-7258704261/10000000000) (imul_py (-91420633/125000000) (-1462683059/2000000000) pt84.2 hd30.1 (by norm_num)) (imul_nx (-27355517/5000000000) (27355517/5000000000) pt84.1 hd30.2 (by norm_num)) (by norm_num))
  have hr30 : (-125584377/1000000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-121808607/1000000000) := imul_px (-125584377/1000000000) (-121808607/1000000000) hp30 hc30 (by norm_num)
  have hi30 : (-1345273709/10000000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-653880037/5000000000) := imul_px (-1345273709/10000000000) (-653880037/5000000000) hp30 hs30 (by norm_num)
  have hS30 : (-19594634663/5000000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-38121657841/10000000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (19712636117/10000000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (20825389373/10000000000) := SI_step 29 hI29 hi30 (by norm_num)
  have hL31 := logb31
  have hp31 : (743281/4194304) ≤ (((31:ℕ)):ℝ)^(-σ) ∧ (((31:ℕ)):ℝ)^(-σ) ≤ (3013279/16777216) := rpow_mid 31 (by norm_num) rp88 rp89 h1 h2
  have hx31 : (4185803/1048576) ≤ t * Real.log (((31:ℕ)):ℝ) ∧ t * Real.log (((31:ℕ)):ℝ) ≤ (4202805/1048576) := imul_nn (4185803/1048576) (4202805/1048576) hT hL31 (by norm_num)
  have hd31 := dtrig _ (4) (8501/1048576) (by norm_num) hx31
  have hc31 : (-6597791591/10000000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ≤ (-6474866017/10000000000) := cos_encl2 _ (4) (isub (-6597791591/10000000000) (-6474866017/10000000000) (imul_py (-6536436209/10000000000) (-6536221399/10000000000) pt87.1 hd31.1 (by norm_num)) (imul_nx (-30677691/5000000000) (30677691/5000000000) pt87.2 hd31.2 (by norm_num)) (by norm_num))
  have hs31 : (-3810508527/5000000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ≤ (-7514784143/10000000000) := sin_encl2 _ (4) (iadd (-3810508527/5000000000) (-7514784143/10000000000) (imul_py (-3784012477/5000000000) (-7567776243/10000000000) pt87.2 hd31.1 (by norm_num)) (imul_nx (-529921/100000000) (529921/100000000) pt87.1 hd31.2 (by norm_num)) (by norm_num))
  have hr31 : (-1184999159/10000000000) ≤ rr 31 σ t ∧ rr 31 σ t ≤ (-229484791/2000000000) := imul_px (-1184999159/10000000000) (-229484791/2000000000) hp31 hc31 (by norm_num)
  have hi31 : (-1368776003/10000000000) ≤ ii 31 σ t ∧ ii 31 σ t ≤ (-665854963/5000000000) := imul_px (-1368776003/10000000000) (-665854963/5000000000) hp31 hs31 (by norm_num)
  have hS31 : (-8074853697/2000000000) ≤ SR 31 σ t ∧ SR 31 σ t ≤ (-9817270449/2500000000) := SR_step 30 hS30 hr31 (by norm_num)
  have hI31 : (9171930057/5000000000) ≤ SI 31 σ t ∧ SI 31 σ t ≤ (19493679447/10000000000) := SI_step 30 hI30 hi31 (by norm_num)
  have hL32 := logb32
  have hp32 : (2925937/16777216) ≤ (((32:ℕ)):ℝ)^(-σ) ∧ (((32:ℕ)):ℝ)^(-σ) ≤ (2965823/16777216) := rpow_mid 32 (by norm_num) rp91 rp92 h1 h2
  have hx32 : (2112313/524288) ≤ t * Real.log (((32:ℕ)):ℝ) ∧ t * Real.log (((32:ℕ)):ℝ) ≤ (2120903/524288) := imul_nn (2112313/524288) (2120903/524288) hT hL32 (by norm_num)
  have hd32 := dtrig _ (2067/512) (4295/524288) (by norm_num) hx32
  have hc32 : (-6315097507/10000000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ≤ (-3093502189/5000000000) := cos_encl2 _ (2067/512) (isub (-6315097507/10000000000) (-3093502189/5000000000) (imul_py (-3125577911/5000000000) (-6250946063/10000000000) pt90.1 hd32.1 (by norm_num)) (imul_nx (-12788337/2000000000) (12788337/2000000000) pt90.2 hd32.2 (by norm_num)) (by norm_num))
  have hs32 : (-7856531819/10000000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ≤ (-484615637/625000000) := sin_encl2 _ (2067/512) (iadd (-7856531819/10000000000) (-484615637/625000000) (imul_py (-195133049/250000000) (-7805060051/10000000000) pt90.2 hd32.1 (by norm_num)) (imul_nx (-51209859/10000000000) (51209859/10000000000) pt90.1 hd32.2 (by norm_num)) (by norm_num))
  have hr32 : (-69772681/625000000) ≤ rr 32 σ t ∧ rr 32 σ t ≤ (-1079010071/10000000000) := imul_px (-69772681/625000000) (-1079010071/10000000000) hp32 hc32 (by norm_num)
  have hi32 : (-694426381/5000000000) ≤ ii 32 σ t ∧ ii 32 σ t ≤ (-169033387/1250000000) := imul_px (-694426381/5000000000) (-169033387/1250000000) hp32 hs32 (by norm_num)
  have hS32 : (-41490631381/10000000000) ≤ SR 32 σ t ∧ SR 32 σ t ≤ (-40348091867/10000000000) := SR_step 31 hS31 hr32 (by norm_num)
  have hI32 : (2119375919/1250000000) ≤ SI 32 σ t ∧ SI 32 σ t ≤ (18141412351/10000000000) := SI_step 31 hI31 hi32 (by norm_num)
  have hL33 := logb33
  have hp33 : (1440459/8388608) ≤ (((33:ℕ)):ℝ)^(-σ) ∧ (((33:ℕ)):ℝ)^(-σ) ≤ (2920541/16777216) := rpow_mid 33 (by norm_num) rp94 rp95 h1 h2
  have hx33 : (4261861/1048576) ≤ t * Real.log (((33:ℕ)):ℝ) ∧ t * Real.log (((33:ℕ)):ℝ) ≤ (4279323/1048576) := imul_nn (4261861/1048576) (4279323/1048576) hT hL33 (by norm_num)
  have hd33 := dtrig _ (8341/2048) (8731/1048576) (by norm_num) hx33
  have hc33 : (-1508957963/2500000000) ≤ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ≤ (-5902015151/10000000000) := cos_encl2 _ (8341/2048) (isub (-1508957963/2500000000) (-5902015151/10000000000) (imul_py (-2984513481/5000000000) (-5968820041/10000000000) pt93.1 hd33.1 (by norm_num)) (imul_nx (-6680489/1000000000) (6680489/1000000000) pt93.2 hd33.2 (by norm_num)) (by norm_num))
  have hs33 : (-8072837651/10000000000) ≤ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ≤ (-7973156953/10000000000) := sin_encl2 _ (8341/2048) (iadd (-8072837651/10000000000) (-7973156953/10000000000) (imul_py (-4011568183/5000000000) (-4011429119/5000000000) pt93.2 hd33.1 (by norm_num)) (imul_nx (-9940257/2000000000) (9940257/2000000000) pt93.1 hd33.2 (by norm_num)) (by norm_num))
  have hr33 : (-2052157/19531250) ≤ rr 33 σ t ∧ rr 33 σ t ≤ (-253367747/2500000000) := imul_px (-2052157/19531250) (-253367747/2500000000) hp33 hc33 (by norm_num)
  have hi33 : (-140530189/1000000000) ≤ ii 33 σ t ∧ ii 33 σ t ≤ (-171139921/1250000000) := imul_px (-140530189/1000000000) (-171139921/1250000000) hp33 hs33 (by norm_num)
  have hS33 : (-8508267153/2000000000) ≤ SR 33 σ t ∧ SR 33 σ t ≤ (-8272312571/2000000000) := SR_step 32 hS32 hr33 (by norm_num)
  have hI33 : (7774852731/5000000000) ≤ SI 33 σ t ∧ SI 33 σ t ≤ (16772292983/10000000000) := SI_step 32 hI32 hi33 (by norm_num)
  have hL34 := logb34
  have hp34 : (177369/1048576) ≤ (((34:ℕ)):ℝ)^(-σ) ∧ (((34:ℕ)):ℝ)^(-σ) ≤ (2877271/16777216) := rpow_mid 34 (by norm_num) rp97 rp98 h1 h2
  have hx34 : (1074507/262144) ≤ t * Real.log (((34:ℕ)):ℝ) ∧ t * Real.log (((34:ℕ)):ℝ) ≤ (1078965/262144) := imul_nn (1074507/262144) (1078965/262144) hT hL34 (by norm_num)
  have hd34 := dtrig _ (2103/512) (2229/262144) (by norm_num) hx34
  have hc34 : (-2878644409/5000000000) ≤ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ≤ (-175537687/312500000) := cos_encl2 _ (2103/512) (isub (-2878644409/5000000000) (-175537687/312500000) (imul_py (-5687350201/10000000000) (-5687144601/10000000000) pt96.1 hd34.1 (by norm_num)) (imul_nx (-69938617/10000000000) (69938617/10000000000) pt96.2 hd34.2 (by norm_num)) (by norm_num))
  have hs34 : (-8273567377/10000000000) ≤ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ≤ (-8176551407/10000000000) := sin_encl2 _ (2103/512) (iadd (-8273567377/10000000000) (-8176551407/10000000000) (imul_py (-32129719/39062500) (-12851423/15625000) pt96.2 hd34.1 (by norm_num)) (imul_nx (-48359313/10000000000) (48359313/10000000000) pt96.1 hd34.2 (by norm_num)) (by norm_num))
  have hr34 : (-24684191/250000000) ≤ rr 34 σ t ∧ rr 34 σ t ≤ (-475081543/5000000000) := imul_px (-24684191/250000000) (-475081543/5000000000) hp34 hc34 (by norm_num)
  have hi34 : (-1418906181/10000000000) ≤ ii 34 σ t ∧ ii 34 σ t ≤ (-345770537/2500000000) := imul_px (-1418906181/10000000000) (-345770537/2500000000) hp34 hs34 (by norm_num)
  have hS34 : (-8705740681/2000000000) ≤ SR 34 σ t ∧ SR 34 σ t ≤ (-42311725941/10000000000) := SR_step 33 hS33 hr34 (by norm_num)
  have hI34 : (14130799281/10000000000) ≤ SI 34 σ t ∧ SI 34 σ t ≤ (3077842167/2000000000) := SI_step 33 hI33 hi34 (by norm_num)
  have hL35 := logb35
  have hp35 : (174797/1048576) ≤ (((35:ℕ)):ℝ)^(-σ) ∧ (((35:ℕ)):ℝ)^(-σ) ≤ (1417935/8388608) := rpow_mid 35 (by norm_num) rp100 rp101 h1 h2
  have hx35 : (4333861/1048576) ≤ t * Real.log (((35:ℕ)):ℝ) ∧ t * Real.log (((35:ℕ)):ℝ) ≤ (4351707/1048576) := imul_nn (4333861/1048576) (4351707/1048576) hT hL35 (by norm_num)
  have hd35 := dtrig _ (4241/1024) (8923/1048576) (by norm_num) hx35
  have hc35 : (-273727731/500000000) ≤ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ≤ (-266557297/500000000) := cos_encl2 _ (4241/1024) (isub (-273727731/500000000) (-266557297/500000000) (imul_py (-5402948093/10000000000) (-5402752467/10000000000) pt99.1 hd35.1 (by norm_num)) (imul_nx (-71606527/10000000000) (71606527/10000000000) pt99.2 hd35.2 (by norm_num)) (by norm_num))
  have hs35 : (-1692147021/2000000000) ≤ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ≤ (-8368476187/10000000000) := sin_encl2 _ (4241/1024) (iadd (-1692147021/2000000000) (-8368476187/10000000000) (imul_py (-8414757983/10000000000) (-8414453309/10000000000) pt99.2 hd35.1 (by norm_num)) (imul_nx (-22988561/5000000000) (22988561/5000000000) pt99.1 hd35.2 (by norm_num)) (by norm_num))
  have hr35 : (-462684787/5000000000) ≤ rr 35 σ t ∧ rr 35 σ t ≤ (-173574/1953125) := imul_px (-462684787/5000000000) (-173574/1953125) hp35 hc35 (by norm_num)
  have hi35 : (-1430126719/10000000000) ≤ ii 35 σ t ∧ ii 35 σ t ≤ (-697510019/5000000000) := imul_px (-1430126719/10000000000) (-697510019/5000000000) hp35 hs35 (by norm_num)
  have hS35 : (-44454072979/10000000000) ≤ SR 35 σ t ∧ SR 35 σ t ≤ (-43200424821/10000000000) := SR_step 34 hS34 hr35 (by norm_num)
  have hI35 : (6350336281/5000000000) ≤ SI 35 σ t ∧ SI 35 σ t ≤ (13994190797/10000000000) := SI_step 34 hI34 hi35 (by norm_num)
  have hL36 := logb36
  have hp36 : (2757331/16777216) ≤ (((36:ℕ)):ℝ)^(-σ) ∧ (((36:ℕ)):ℝ)^(-σ) ≤ (2796205/16777216) := rpow_mid 36 (by norm_num) rp103 rp104 h1 h2
  have hx36 : (546025/131072) ≤ t * Real.log (((36:ℕ)):ℝ) ∧ t * Real.log (((36:ℕ)):ℝ) ≤ (548247/131072) := imul_nn (546025/131072) (548247/131072) hT hL36 (by norm_num)
  have hd36 := dtrig _ (8549/2048) (1111/131072) (by norm_num) hx36
  have hc36 : (-1039520827/2000000000) ≤ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ≤ (-2525924559/5000000000) := cos_encl2 _ (8549/2048) (isub (-1039520827/2000000000) (-2525924559/5000000000) (imul_py (-2562409339/5000000000) (-204985383/400000000) pt102.1 hd36.1 (by norm_num)) (imul_nx (-72785457/10000000000) (72785457/10000000000) pt102.2 hd36.2 (by norm_num)) (by norm_num))
  have hs36 : (-2157604937/2500000000) ≤ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ≤ (-2135808177/2500000000) := sin_encl2 _ (8549/2048) (iadd (-2157604937/2500000000) (-2135808177/2500000000) (imul_py (-4293490233/5000000000) (-858667199/1000000000) pt102.2 hd36.1 (by norm_num)) (imul_nx (-21719641/5000000000) (21719641/5000000000) pt102.1 hd36.2 (by norm_num)) (by norm_num))
  have hr36 : (-866268079/10000000000) ≤ rr 36 σ t ∧ rr 36 σ t ≤ (-415135031/5000000000) := imul_px (-866268079/10000000000) (-415135031/5000000000) hp36 hc36 (by norm_num)
  have hi36 : (-359601123/2500000000) ≤ ii 36 σ t ∧ ii 36 σ t ≤ (-1404078029/10000000000) := imul_px (-359601123/2500000000) (-1404078029/10000000000) hp36 hs36 (by norm_num)
  have hS36 : (-22660170529/5000000000) ≤ SR 36 σ t ∧ SR 36 σ t ≤ (-44030694883/10000000000) := SR_step 35 hS35 hr36 (by norm_num)
  have hI36 : (1126226807/1000000000) ≤ SI 36 σ t ∧ SI 36 σ t ≤ (12295032/9765625) := SI_step 35 hI35 hi36 (by norm_num)
  have hL37 := logb37
  have hp37 : (679881/4194304) ≤ (((37:ℕ)):ℝ)^(-σ) ∧ (((37:ℕ)):ℝ)^(-σ) ≤ (172385/1048576) := rpow_mid 37 (by norm_num) rp106 rp107 h1 h2
  have hx37 : (1100347/262144) ≤ t * Real.log (((37:ℕ)):ℝ) ∧ t * Real.log (((37:ℕ)):ℝ) ≤ (1104837/262144) := imul_nn (1100347/262144) (1104837/262144) hT hL37 (by norm_num)
  have hd37 := dtrig _ (4307/1024) (2245/262144) (by norm_num) hx37
  have hc37 : (-984928407/2000000000) ≤ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ≤ (-2387337543/5000000000) := cos_encl2 _ (4307/1024) (isub (-984928407/2000000000) (-2387337543/5000000000) (imul_py (-1212436871/2500000000) (-4849569637/10000000000) pt105.1 hd37.1 (by norm_num)) (imul_nx (-74894551/10000000000) (74894551/10000000000) pt105.2 hd37.2 (by norm_num)) (by norm_num))
  have hs37 : (-8786814763/10000000000) ≤ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ≤ (-8703427633/10000000000) := sin_encl2 _ (4307/1024) (iadd (-8786814763/10000000000) (-8703427633/10000000000) (imul_py (-2186320387/2500000000) (-546560053/625000000) pt105.2 hd37.1 (by norm_num)) (imul_nx (-8306643/2000000000) (8306643/2000000000) pt105.1 hd37.2 (by norm_num)) (by norm_num))
  have hr37 : (-809606951/10000000000) ≤ rr 37 σ t ∧ rr 37 σ t ≤ (-773956983/10000000000) := imul_px (-809606951/10000000000) (-773956983/10000000000) hp37 hc37 (by norm_num)
  have hi37 : (-1444544853/10000000000) ≤ ii 37 σ t ∧ ii 37 σ t ≤ (-282158617/2000000000) := imul_px (-1444544853/10000000000) (-282158617/2000000000) hp37 hs37 (by norm_num)
  have hS37 : (-46129948009/10000000000) ≤ SR 37 σ t ∧ SR 37 σ t ≤ (-22402325933/5000000000) := SR_step 36 hS36 hr37 (by norm_num)
  have hI37 : (9817723217/10000000000) ≤ SI 37 σ t ∧ SI 37 σ t ≤ (11179319683/10000000000) := SI_step 36 hI36 hi37 (by norm_num)
  have hL38 := logb38
  have hp38 : (1341611/8388608) ≤ (((38:ℕ)):ℝ)^(-σ) ∧ (((38:ℕ)):ℝ)^(-σ) ≤ (1360813/8388608) := rpow_mid 38 (by norm_num) rp109 rp110 h1 h2
  have hx38 : (2217053/524288) ≤ t * Real.log (((38:ℕ)):ℝ) ∧ t * Real.log (((38:ℕ)):ℝ) ≤ (2226083/524288) := imul_nn (2217053/524288) (2226083/524288) hT hL38 (by norm_num)
  have hd38 := dtrig _ (4339/1024) (4515/524288) (by norm_num) hx38
  have hc38 : (-4650713783/10000000000) ≤ Real.cos (t * Real.log (((38:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((38:ℕ)):ℝ)) ≤ (-2248692369/5000000000) := cos_encl2 _ (4339/1024) (isub (-4650713783/10000000000) (-2248692369/5000000000) (imul_py (-4574134067/10000000000) (-2286982227/5000000000) pt108.1 hd38.1 (by norm_num)) (imul_nx (-19144929/2500000000) (19144929/2500000000) pt108.2 hd38.2 (by norm_num)) (by norm_num))
  have hs38 : (-558245791/625000000) ≤ Real.sin (t * Real.log (((38:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((38:ℕ)):ℝ)) ≤ (-1770564193/2000000000) := sin_encl2 _ (4339/1024) (iadd (-558245791/625000000) (-1770564193/2000000000) (imul_py (-8892541681/10000000000) (-444610597/500000000) pt108.2 hd38.1 (by norm_num)) (imul_nx (-1575639/400000000) (1575639/400000000) pt108.1 hd38.2 (by norm_num)) (by norm_num))
  have hr38 : (-754446003/10000000000) ≤ rr 38 σ t ∧ rr 38 σ t ≤ (-359638979/5000000000) := imul_px (-754446003/10000000000) (-359638979/5000000000) hp38 hc38 (by norm_num)
  have hi38 : (-1448951969/10000000000) ≤ ii 38 σ t ∧ ii 38 σ t ≤ (-1415853737/10000000000) := imul_px (-1448951969/10000000000) (-1415853737/10000000000) hp38 hs38 (by norm_num)
  have hS38 : (-11721098503/2500000000) ≤ SR 38 σ t ∧ SR 38 σ t ≤ (-1422622807/312500000) := SR_step 37 hS37 hr38 (by norm_num)
  have hI38 : (523048203/625000000) ≤ SI 38 σ t ∧ SI 38 σ t ≤ (4881732973/5000000000) := SI_step 37 hI37 hi38 (by norm_num)
  have hL39 := logb39
  have hp39 : (1324165/8388608) ≤ (((39:ℕ)):ℝ)^(-σ) ∧ (((39:ℕ)):ℝ)^(-σ) ≤ (2686507/16777216) := rpow_mid 39 (by norm_num) rp112 rp113 h1 h2
  have hx39 : (2232885/524288) ≤ t * Real.log (((39:ℕ)):ℝ) ∧ t * Real.log (((39:ℕ)):ℝ) ≤ (2241995/524288) := imul_nn (2232885/524288) (2241995/524288) hT hL39 (by norm_num)
  have hd39 := dtrig _ (2185/512) (4555/524288) (by norm_num) hx39
  have hc39 : (-4381297131/10000000000) ≤ Real.cos (t * Real.log (((39:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((39:ℕ)):ℝ)) ≤ (-4224283449/10000000000) := cos_encl2 _ (2185/512) (isub (-4381297131/10000000000) (-4224283449/10000000000) (imul_py (-4302871487/10000000000) (-4302709093/10000000000) pt111.1 hd39.1 (by norm_num)) (imul_nx (-19606411/2500000000) (19606411/2500000000) pt111.2 hd39.2 (by norm_num)) (by norm_num))
  have hs39 : (-9064303913/10000000000) ≤ Real.sin (t * Real.log (((39:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((39:ℕ)):ℝ)) ≤ (-280912399/312500000) := sin_encl2 _ (2185/512) (iadd (-9064303913/10000000000) (-280912399/312500000) (imul_py (-9026920681/10000000000) (-451329/500000) pt111.2 hd39.1 (by norm_num)) (imul_nx (-584113/156250000) (584113/156250000) pt111.1 hd39.2 (by norm_num)) (by norm_num))
  have hr39 : (-350784821/5000000000) ≤ rr 39 σ t ∧ rr 39 σ t ≤ (-666814839/10000000000) := imul_px (-350784821/5000000000) (-666814839/10000000000) hp39 hc39 (by norm_num)
  have hi39 : (-290290307/2000000000) ≤ ii 39 σ t ∧ ii 39 σ t ≤ (-1418969599/10000000000) := imul_px (-290290307/2000000000) (-1418969599/10000000000) hp39 hs39 (by norm_num)
  have hS39 : (-23792981827/5000000000) ≤ SR 39 σ t ∧ SR 39 σ t ≤ (-46190744663/10000000000) := SR_step 38 hS38 hr39 (by norm_num)
  have hI39 : (6917319713/10000000000) ≤ SI 39 σ t ∧ SI 39 σ t ≤ (8344496347/10000000000) := SI_step 38 hI38 hi39 (by norm_num)
  have hL40 := logb40
  have hp40 : (1307379/8388608) ≤ (((40:ℕ)):ℝ)^(-σ) ∧ (((40:ℕ)):ℝ)^(-σ) ≤ (2652713/16777216) := rpow_mid 40 (by norm_num) rp115 rp116 h1 h2
  have hx40 : (1124109/262144) ≤ t * Real.log (((40:ℕ)):ℝ) ∧ t * Real.log (((40:ℕ)):ℝ) ≤ (1128691/262144) := imul_nn (1124109/262144) (1128691/262144) hT hL40 (by norm_num)
  have hd40 := dtrig _ (275/64) (2291/262144) (by norm_num) hx40
  have hc40 : (-2058280249/5000000000) ≤ Real.cos (t * Real.log (((40:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((40:ℕ)):ℝ)) ≤ (-1978244963/5000000000) := cos_encl2 _ (275/64) (isub (-2058280249/5000000000) (-1978244963/5000000000) (imul_py (-403660229/1000000000) (-2018224067/5000000000) pt114.1 hd40.1 (by norm_num)) (imul_nx (-1249347/156250000) (1249347/156250000) pt114.2 hd40.2 (by norm_num)) (by norm_num))
  have hs40 : (-9184367451/10000000000) ≤ Real.sin (t * Real.log (((40:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((40:ℕ)):ℝ)) ≤ (-9113462511/10000000000) := sin_encl2 _ (275/64) (iadd (-9184367451/10000000000) (-9113462511/10000000000) (imul_py (-114363621/125000000) (-4574370141/5000000000) pt114.2 hd40.1 (by norm_num)) (imul_nx (-35277771/10000000000) (35277771/10000000000) pt114.1 hd40.2 (by norm_num)) (by norm_num))
  have hr40 : (-650885913/10000000000) ≤ rr 40 σ t ∧ rr 40 σ t ≤ (-616625767/10000000000) := imul_px (-650885913/10000000000) (-616625767/10000000000) hp40 hc40 (by norm_num)
  have hi40 : (-1452177223/10000000000) ≤ ii 40 σ t ∧ ii 40 σ t ≤ (-1420348823/10000000000) := imul_px (-1452177223/10000000000) (-1420348823/10000000000) hp40 hs40 (by norm_num)
  have hS40 : (-48236849567/10000000000) ≤ SR 40 σ t ∧ SR 40 σ t ≤ (-4680737043/1000000000) := SR_step 39 hS39 hr40 (by norm_num)
  have hI40 : (546514249/1000000000) ≤ SI 40 σ t ∧ SI 40 σ t ≤ (1731036881/2500000000) := SI_step 39 hI39 hi40 (by norm_num)
  have hL41 := logb41
  have hp41 : (322803/2097152) ≤ (((41:ℕ)):ℝ)^(-σ) ∧ (((41:ℕ)):ℝ)^(-σ) ≤ (2620163/16777216) := rpow_mid 41 (by norm_num) rp118 rp119 h1 h2
  have hx41 : (4526631/1048576) ≤ t * Real.log (((41:ℕ)):ℝ) ∧ t * Real.log (((41:ℕ)):ℝ) ≤ (4544985/1048576) := imul_nn (4526631/1048576) (4544985/1048576) hT hL41 (by norm_num)
  have hd41 := dtrig _ (8859/2048) (9177/1048576) (by norm_num) hx41
  have hc41 : (-963111853/2500000000) ≤ Real.cos (t * Real.log (((41:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((41:ℕ)):ℝ)) ≤ (-3690190943/10000000000) := cos_encl2 _ (8859/2048) (isub (-963111853/2500000000) (-3690190943/10000000000) (imul_py (-942847849/2500000000) (-3771246959/10000000000) pt117.1 hd41.1 (by norm_num)) (imul_nx (-5066001/625000000) (5066001/625000000) pt117.2 hd41.2 (by norm_num)) (by norm_num))
  have hs41 : (-9294572843/10000000000) ≤ Real.sin (t * Real.log (((41:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((41:ℕ)):ℝ)) ≤ (-1153525587/1250000000) := sin_encl2 _ (8859/2048) (iadd (-9294572843/10000000000) (-1153525587/1250000000) (imul_py (-4630783059/5000000000) (-9261211421/10000000000) pt117.2 hd41.1 (by norm_num)) (imul_nx (-1320269/400000000) (1320269/400000000) pt117.1 hd41.2 (by norm_num)) (by norm_num))
  have hr41 : (-601651679/10000000000) ≤ rr 41 σ t ∧ rr 41 σ t ≤ (-568010667/10000000000) := imul_px (-601651679/10000000000) (-568010667/10000000000) hp41 hc41 (by norm_num)
  have hi41 : (-29031391/200000000) ≤ ii 41 σ t ∧ ii 41 σ t ≤ (-177555809/1250000000) := imul_px (-29031391/200000000) (-177555809/1250000000) hp41 hs41 (by norm_num)
  have hS41 : (-24419250623/5000000000) ≤ SR 41 σ t ∧ SR 41 σ t ≤ (-47375381097/10000000000) := SR_step 40 hS40 hr41 (by norm_num)
  have hI41 : (200678647/500000000) ≤ SI 41 σ t ∧ SI 41 σ t ≤ (1375925263/2500000000) := SI_step 40 hI40 hi41 (by norm_num)
  have hL42 := logb42
  have hp42 : (318907/2097152) ≤ (((42:ℕ)):ℝ)^(-σ) ∧ (((42:ℕ)):ℝ)^(-σ) ≤ (2588783/16777216) := rpow_mid 42 (by norm_num) rp121 rp122 h1 h2
  have hx42 : (4556105/1048576) ≤ t * Real.log (((42:ℕ)):ℝ) ∧ t * Real.log (((42:ℕ)):ℝ) ≤ (4574903/1048576) := imul_nn (4556105/1048576) (4574903/1048576) hT hL42 (by norm_num)
  have hd42 := dtrig _ (8917/2048) (9399/1048576) (by norm_num) hx42
  have hc42 : (-3591564497/10000000000) ≤ Real.cos (t * Real.log (((42:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((42:ℕ)):ℝ)) ≤ (-1711771001/5000000000) := cos_encl2 _ (8917/2048) (isub (-3591564497/10000000000) (-1711771001/5000000000) (imul_py (-1753811853/5000000000) (-3507482793/10000000000) pt120.1 hd42.1 (by norm_num)) (imul_nx (-83940791/10000000000) (83940791/10000000000) pt120.2 hd42.2 (by norm_num)) (by norm_num))
  have hs42 : (-9396085881/10000000000) ≤ Real.sin (t * Real.log (((42:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((42:ℕ)):ℝ)) ≤ (-2333206977/2500000000) := sin_encl2 _ (8917/2048) (iadd (-9396085881/10000000000) (-2333206977/2500000000) (imul_py (-4682322499/5000000000) (-9364268791/10000000000) pt120.2 hd42.1 (by norm_num)) (imul_nx (-31440883/10000000000) (31440883/10000000000) pt120.1 hd42.2 (by norm_num)) (by norm_num))
  have hr42 : (-554190941/10000000000) ≤ rr 42 σ t ∧ rr 42 σ t ≤ (-13015169/250000000) := imul_px (-554190941/10000000000) (-13015169/250000000) hp42 hc42 (by norm_num)
  have hi42 : (-289969771/2000000000) ≤ ii 42 σ t ∧ ii 42 σ t ≤ (-354803103/2500000000) := imul_px (-289969771/2000000000) (-354803103/2500000000) hp42 hs42 (by norm_num)
  have hS42 : (-49392692187/10000000000) ≤ SR 42 σ t ∧ SR 42 σ t ≤ (-47895987857/10000000000) := SR_step 41 hS41 hr42 (by norm_num)
  have hI42 : (512744817/2000000000) ≤ SI 42 σ t ∧ SI 42 σ t ≤ (12764027/31250000) := SI_step 41 hI41 hi42 (by norm_num)
  have hL43 := logb43
  have hp43 : (78787/524288) ≤ (((43:ℕ)):ℝ)^(-σ) ∧ (((43:ℕ)):ℝ)^(-σ) ≤ (319813/2097152) := rpow_mid 43 (by norm_num) rp124 rp125 h1 h2
  have hx43 : (1146197/262144) ≤ t * Real.log (((43:ℕ)):ℝ) ∧ t * Real.log (((43:ℕ)):ℝ) ≤ (1150891/262144) := imul_nn (1146197/262144) (1150891/262144) hT hL43 (by norm_num)
  have hd43 := dtrig _ (8973/2048) (2347/262144) (by norm_num) hx43
  have hc43 : (-1667474851/5000000000) ≤ Real.cos (t * Real.log (((43:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((43:ℕ)):ℝ)) ≤ (-633095963/2000000000) := cos_encl2 _ (8973/2048) (isub (-1667474851/5000000000) (-633095963/2000000000) (imul_py (-3250279893/10000000000) (-406268703/1250000000) pt123.1 hd43.1 (by norm_num)) (imul_nx (-84669809/10000000000) (84669809/10000000000) pt123.2 hd43.2 (by norm_num)) (by norm_num))
  have hs43 : (-296442001/312500000) ≤ Real.sin (t * Real.log (((43:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((43:ℕ)):ℝ)) ≤ (-2356891219/2500000000) := sin_encl2 _ (8973/2048) (iadd (-296442001/312500000) (-2356891219/2500000000) (imul_py (-9457043969/10000000000) (-9456664939/10000000000) pt123.2 hd43.1 (by norm_num)) (imul_nx (-29100063/10000000000) (29100063/10000000000) pt123.1 hd43.2 (by norm_num)) (by norm_num))
  have hr43 : (-31785973/625000000) ≤ rr 43 σ t ∧ rr 43 σ t ≤ (-475690189/10000000000) := imul_px (-31785973/625000000) (-475690189/10000000000) hp43 hc43 (by norm_num)
  have hi43 : (-1446624843/10000000000) ≤ ii 43 σ t ∧ ii 43 σ t ≤ (-1416720493/10000000000) := imul_px (-1446624843/10000000000) (-1416720493/10000000000) hp43 hs43 (by norm_num)
  have hS43 : (-9980253551/2000000000) ≤ SR 43 σ t ∧ SR 43 σ t ≤ (-24185839023/5000000000) := SR_step 42 hS42 hr43 (by norm_num)
  have hI43 : (558549621/5000000000) ≤ SI 43 σ t ∧ SI 43 σ t ≤ (2667768147/10000000000) := SI_step 42 hI42 hi43 (by norm_num)
  have hL44 := logb44
  have hp44 : (2492145/16777216) ≤ (((44:ℕ)):ℝ)^(-σ) ∧ (((44:ℕ)):ℝ)^(-σ) ≤ (2529263/16777216) := rpow_mid 44 (by norm_num) rp127 rp128 h1 h2
  have hx44 : (1153203/262144) ≤ t * Real.log (((44:ℕ)):ℝ) ∧ t * Real.log (((44:ℕ)):ℝ) ≤ (1157965/262144) := imul_nn (1153203/262144) (1157965/262144) hT hL44 (by norm_num)
  have hd44 := dtrig _ (2257/512) (2381/262144) (by norm_num) hx44
  have hc44 : (-1540911599/5000000000) ≤ Real.cos (t * Real.log (((44:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((44:ℕ)):ℝ)) ≤ (-363547923/1250000000) := cos_encl2 _ (2257/512) (isub (-1540911599/5000000000) (-363547923/1250000000) (imul_py (-599033013/2000000000) (-2995041517/10000000000) pt126.1 hd44.1 (by norm_num)) (imul_nx (-86658133/10000000000) (86658133/10000000000) pt126.2 hd44.2 (by norm_num)) (by norm_num))
  have hs44 : (-9568115653/10000000000) ≤ Real.sin (t * Real.log (((44:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((44:ℕ)):ℝ)) ≤ (-9513313167/10000000000) := sin_encl2 _ (2257/512) (iadd (-9568115653/10000000000) (-9513313167/10000000000) (imul_py (-1908182237/2000000000) (-1908103527/2000000000) pt126.2 hd44.1 (by norm_num)) (imul_nx (-6801117/2500000000) (6801117/2500000000) pt126.1 hd44.2 (by norm_num)) (by norm_num))
  have hr44 : (-58075349/1250000000) ≤ rr 44 σ t ∧ rr 44 σ t ≤ (-432021207/10000000000) := imul_px (-58075349/1250000000) (-432021207/10000000000) hp44 hc44 (by norm_num)
  have hi44 : (-1442449147/10000000000) ≤ ii 44 σ t ∧ ii 44 σ t ≤ (-1413140049/10000000000) := imul_px (-1442449147/10000000000) (-1413140049/10000000000) hp44 hs44 (by norm_num)
  have hS44 : (-50365870547/10000000000) ≤ SR 44 σ t ∧ SR 44 σ t ≤ (-48803699253/10000000000) := SR_step 43 hS43 hr44 (by norm_num)
  have hI44 : (-65069981/2000000000) ≤ SI 44 σ t ∧ SI 44 σ t ≤ (627314049/5000000000) := SI_step 43 hI43 hi44 (by norm_num)
  have hL45 := logb45
  have hp45 : (2464083/16777216) ≤ (((45:ℕ)):ℝ)^(-σ) ∧ (((45:ℕ)):ℝ)^(-σ) ≤ (1250501/8388608) := rpow_mid 45 (by norm_num) rp130 rp131 h1 h2
  have hx45 : (4640027/1048576) ≤ t * Real.log (((45:ℕ)):ℝ) ∧ t * Real.log (((45:ℕ)):ℝ) ≤ (4658917/1048576) := imul_nn (4640027/1048576) (4658917/1048576) hT hL45 (by norm_num)
  have hd45 := dtrig _ (9081/2048) (9445/1048576) (by norm_num) hx45
  have hc45 : (-2833890023/10000000000) ≤ Real.cos (t * Real.log (((45:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((45:ℕ)):ℝ)) ≤ (-1330280639/5000000000) := cos_encl2 _ (9081/2048) (isub (-2833890023/10000000000) (-1330280639/5000000000) (imul_py (-85852543/312500000) (-109886797/400000000) pt129.1 hd45.1 (by norm_num)) (imul_nx (-86608647/10000000000) (86608647/10000000000) pt129.2 hd45.2 (by norm_num)) (by norm_num))
  have hs45 : (-481998273/500000000) ≤ Real.sin (t * Real.log (((45:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((45:ℕ)):ℝ)) ≤ (-76720667/80000000) := sin_encl2 _ (9081/2048) (iadd (-481998273/500000000) (-76720667/80000000) (imul_py (-9615219449/10000000000) (-4807414693/5000000000) pt129.2 hd45.1 (by norm_num)) (imul_nx (-24746011/10000000000) (24746011/10000000000) pt129.1 hd45.2 (by norm_num)) (by norm_num))
  have hr45 : (-105612943/2500000000) ≤ rr 45 σ t ∧ rr 45 σ t ≤ (-390758741/10000000000) := imul_px (-105612943/2500000000) (-390758741/10000000000) hp45 hc45 (by norm_num)
  have hi45 : (-1437042529/10000000000) ≤ ii 45 σ t ∧ ii 45 σ t ≤ (-1408503139/10000000000) := imul_px (-1437042529/10000000000) (-1408503139/10000000000) hp45 hs45 (by norm_num)
  have hS45 : (-50788322319/10000000000) ≤ SR 45 σ t ∧ SR 45 σ t ≤ (-24597228997/5000000000) := SR_step 44 hS44 hr45 (by norm_num)
  have hI45 : (-881196217/5000000000) ≤ SI 45 σ t ∧ SI 45 σ t ≤ (-153875041/10000000000) := SI_step 44 hI44 hi45 (by norm_num)
  have hL46 := logb46
  have hp46 : (2436943/16777216) ≤ (((46:ℕ)):ℝ)^(-σ) ∧ (((46:ℕ)):ℝ)^(-σ) ≤ (618417/4194304) := rpow_mid 46 (by norm_num) rp133 rp134 h1 h2
  have hx46 : (4666997/1048576) ≤ t * Real.log (((46:ℕ)):ℝ) ∧ t * Real.log (((46:ℕ)):ℝ) ≤ (4686219/1048576) := imul_nn (4666997/1048576) (4686219/1048576) hT hL46 (by norm_num)
  have hd46 := dtrig _ (4567/1024) (9611/1048576) (by norm_num) hx46
  have hc46 : (-258631079/1000000000) ≤ Real.cos (t * Real.log (((46:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((46:ℕ)):ℝ)) ≤ (-2408700069/10000000000) := cos_encl2 _ (4567/1024) (isub (-258631079/1000000000) (-2408700069/10000000000) (imul_py (-1248778943/5000000000) (-2497452973/10000000000) pt132.1 hd46.1 (by norm_num)) (imul_nx (-11094113/1250000000) (11094113/1250000000) pt132.2 hd46.2 (by norm_num)) (by norm_num))
  have hs46 : (-1941196123/2000000000) ≤ Real.sin (t * Real.log (((46:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((46:ℕ)):ℝ)) ≤ (-9659789817/10000000000) := sin_encl2 _ (4567/1024) (iadd (-1941196123/2000000000) (-9659789817/10000000000) (imul_py (-9683088589/10000000000) (-9682681843/10000000000) pt132.2 hd46.1 (by norm_num)) (imul_nx (-11446013/5000000000) (11446013/5000000000) pt132.1 hd46.2 (by norm_num)) (by norm_num))
  have hr46 : (-381331101/10000000000) ≤ rr 46 σ t ∧ rr 46 σ t ≤ (-87467801/2500000000) := imul_px (-381331101/10000000000) (-87467801/2500000000) hp46 hc46 (by norm_num)
  have hi46 : (-1431070189/10000000000) ≤ ii 46 σ t ∧ ii 46 σ t ≤ (-1403114627/10000000000) := imul_px (-1431070189/10000000000) (-1403114627/10000000000) hp46 hs46 (by norm_num)
  have hS46 : (-2558482671/500000000) ≤ SR 46 σ t ∧ SR 46 σ t ≤ (-24772164599/5000000000) := SR_step 45 hS45 hr46 (by norm_num)
  have hI46 : (-3193462623/10000000000) ≤ SI 46 σ t ∧ SI 46 σ t ≤ (-389247417/2500000000) := SI_step 45 hI45 hi46 (by norm_num)
  have hL47 := logb47
  have hp47 : (602669/4194304) ≤ (((47:ℕ)):ℝ)^(-σ) ∧ (((47:ℕ)):ℝ)^(-σ) ≤ (2447211/16777216) := rpow_mid 47 (by norm_num) rp136 rp137 h1 h2
  have hx47 : (1173303/262144) ≤ t * Real.log (((47:ℕ)):ℝ) ∧ t * Real.log (((47:ℕ)):ℝ) ≤ (1178057/262144) := imul_nn (1173303/262144) (1178057/262144) hT hL47 (by norm_num)
  have hd47 := dtrig _ (9185/2048) (2377/262144) (by norm_num) hx47
  have hc47 : (-234401527/1000000000) ≤ Real.cos (t * Real.log (((47:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((47:ℕ)):ℝ)) ≤ (-2167245689/10000000000) := cos_encl2 _ (9185/2048) (isub (-234401527/1000000000) (-2167245689/10000000000) (imul_py (-1127838423/5000000000) (-2255584113/10000000000) pt135.1 hd47.1 (by norm_num)) (imul_nx (-11042303/1250000000) (11042303/1250000000) pt135.2 hd47.2 (by norm_num)) (by norm_num))
  have hs47 : (-488136421/500000000) ≤ Real.sin (t * Real.log (((47:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((47:ℕ)):ℝ)) ≤ (-9721421053/10000000000) := sin_encl2 _ (9185/2048) (iadd (-488136421/500000000) (-9721421053/10000000000) (imul_py (-974227499/1000000000) (-9741874483/10000000000) pt135.2 hd47.1 (by norm_num)) (imul_nx (-2045343/1000000000) (2045343/1000000000) pt135.1 hd47.2 (by norm_num)) (by norm_num))
  have hr47 : (-170955061/5000000000) ≤ rr 47 σ t ∧ rr 47 σ t ≤ (-155703043/5000000000) := imul_px (-170955061/5000000000) (-155703043/5000000000) hp47 hc47 (by norm_num)
  have hi47 : (-1424041771/10000000000) ≤ ii 47 σ t ∧ ii 47 σ t ≤ (-1396846557/10000000000) := imul_px (-1424041771/10000000000) (-1396846557/10000000000) hp47 hs47 (by norm_num)
  have hS47 : (-25755781771/5000000000) ≤ SR 47 σ t ∧ SR 47 σ t ≤ (-12463933821/2500000000) := SR_step 46 hS46 hr47 (by norm_num)
  have hI47 : (-2308752197/5000000000) ≤ SI 47 σ t ∧ SI 47 σ t ≤ (-118153449/400000000) := SI_step 46 hI46 hi47 (by norm_num)
  have hL48 := logb48
  have hp48 : (2385237/16777216) ≤ (((48:ℕ)):ℝ)^(-σ) ∧ (((48:ℕ)):ℝ)^(-σ) ≤ (2421585/16777216) := rpow_mid 48 (by norm_num) rp139 rp140 h1 h2
  have hx48 : (4718735/1048576) ≤ t * Real.log (((48:ℕ)):ℝ) ∧ t * Real.log (((48:ℕ)):ℝ) ≤ (4737905/1048576) := imul_nn (4718735/1048576) (4737905/1048576) hT hL48 (by norm_num)
  have hd48 := dtrig _ (9235/2048) (9585/1048576) (by norm_num) hx48
  have hc48 : (-1053355193/5000000000) ≤ Real.cos (t * Real.log (((48:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((48:ℕ)):ℝ)) ≤ (-1927564841/10000000000) := cos_encl2 _ (9235/2048) (isub (-1053355193/5000000000) (-1927564841/10000000000) (imul_py (-252147469/1250000000) (-80683819/400000000) pt138.1 hd48.1 (by norm_num)) (imul_nx (-44765317/5000000000) (44765317/5000000000) pt138.2 hd48.2 (by norm_num)) (by norm_num))
  have hs48 : (-2453218863/2500000000) ≤ Real.sin (t * Real.log (((48:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((48:ℕ)):ℝ)) ≤ (-4887794149/5000000000) := sin_encl2 _ (9235/2048) (iadd (-2453218863/2500000000) (-4887794149/5000000000) (imul_py (-391777459/400000000) (-391761091/400000000) pt138.2 hd48.1 (by norm_num)) (imul_nx (-18438977/10000000000) (18438977/10000000000) pt138.1 hd48.2 (by norm_num)) (by norm_num))
  have hr48 : (-304077761/10000000000) ≤ rr 48 σ t ∧ rr 48 σ t ≤ (-137022107/5000000000) := imul_px (-304077761/10000000000) (-137022107/5000000000) hp48 hc48 (by norm_num)
  have hi48 : (-177046001/1250000000) ≤ ii 48 σ t ∧ ii 48 σ t ≤ (-1389807159/10000000000) := imul_px (-177046001/1250000000) (-1389807159/10000000000) hp48 hs48 (by norm_num)
  have hS48 : (-51815641303/10000000000) ≤ SR 48 σ t ∧ SR 48 σ t ≤ (-25064889749/5000000000) := SR_step 47 hS47 hr48 (by norm_num)
  have hI48 : (-3016936201/5000000000) ≤ SI 48 σ t ∧ SI 48 σ t ≤ (-542955423/1250000000) := SI_step 47 hI47 hi48 (by norm_num)
  have hL49 := logb49
  have hp49 : (1180291/8388608) ≤ (((49:ℕ)):ℝ)^(-σ) ∧ (((49:ℕ)):ℝ)^(-σ) ≤ (599187/4194304) := rpow_mid 49 (by norm_num) rp142 rp143 h1 h2
  have hx49 : (1185919/262144) ≤ t * Real.log (((49:ℕ)):ℝ) ∧ t * Real.log (((49:ℕ)):ℝ) ≤ (1190785/262144) := imul_nn (1185919/262144) (1190785/262144) hT hL49 (by norm_num)
  have hd49 := dtrig _ (2321/512) (2433/262144) (by norm_num) hx49
  have hc49 : (-936805411/5000000000) ≤ Real.cos (t * Real.log (((49:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((49:ℕ)):ℝ)) ≤ (-845441439/5000000000) := cos_encl2 _ (2321/512) (isub (-936805411/5000000000) (-845441439/5000000000) (imul_py (-111392827/625000000) (-445552117/2500000000) pt141.1 hd49.1 (by norm_num)) (imul_nx (-9132559/1000000000) (9132559/1000000000) pt141.2 hd49.2 (by norm_num)) (by norm_num))
  have hs49 : (-9856432899/10000000000) ≤ Real.sin (t * Real.log (((49:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((49:ℕ)):ℝ)) ≤ (-39291703/40000000) := sin_encl2 _ (2321/512) (iadd (-9856432899/10000000000) (-39291703/40000000) (imul_py (-9839891227/10000000000) (-4919733711/5000000000) pt141.2 hd49.1 (by norm_num)) (imul_nx (-2067709/1250000000) (2067709/1250000000) pt141.1 hd49.2 (by norm_num)) (by norm_num))
  have hr49 : (-1045543/39062500) ≤ rr 49 σ t ∧ rr 49 σ t ≤ (-237910013/10000000000) := imul_px (-1045543/39062500) (-237910013/10000000000) hp49 hc49 (by norm_num)
  have hi49 : (-704031761/5000000000) ≤ ii 49 σ t ∧ ii 49 σ t ≤ (-345525469/2500000000) := imul_px (-704031761/5000000000) (-345525469/2500000000) hp49 hs49 (by norm_num)
  have hS49 : (-52083300311/10000000000) ≤ SR 49 σ t ∧ SR 49 σ t ≤ (-50367689511/10000000000) := SR_step 48 hS48 hr49 (by norm_num)
  have hI49 : (-1860483981/2500000000) ≤ SI 49 σ t ∧ SI 49 σ t ≤ (-286287263/500000000) := SI_step 48 hI48 hi49 (by norm_num)
  have hL50 := logb50
  have hp50 : (73021/524288) ≤ (((50:ℕ)):ℝ)^(-σ) ∧ (((50:ℕ)):ℝ)^(-σ) ≤ (2372659/16777216) := rpow_mid 50 (by norm_num) rp145 rp146 h1 h2
  have hx50 : (4768637/1048576) ≤ t * Real.log (((50:ℕ)):ℝ) ∧ t * Real.log (((50:ℕ)):ℝ) ≤ (4788355/1048576) := imul_nn (4768637/1048576) (4788355/1048576) hT hL50 (by norm_num)
  have hd50 := dtrig _ (9333/2048) (9859/1048576) (by norm_num) hx50
  have hc50 : (-102453893/625000000) ≤ Real.cos (t * Real.log (((50:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((50:ℕ)):ℝ)) ≤ (-1453410367/10000000000) := cos_encl2 _ (9333/2048) (isub (-102453893/625000000) (-1453410367/10000000000) (imul_py (-193296313/1250000000) (-1546302151/10000000000) pt144.1 hd50.1 (by norm_num)) (imul_nx (-11611473/1250000000) (11611473/1250000000) pt144.2 hd50.2 (by norm_num)) (by norm_num))
  have hs50 : (-1236781609/1250000000) ≤ Real.sin (t * Real.log (((50:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((50:ℕ)):ℝ)) ≤ (-9864737371/10000000000) := sin_encl2 _ (9333/2048) (iadd (-1236781609/1250000000) (-9864737371/10000000000) (imul_py (-9879713471/10000000000) (-2469819193/2500000000) pt144.2 hd50.1 (by norm_num)) (imul_nx (-14539401/10000000000) (14539401/10000000000) pt144.1 hd50.2 (by norm_num)) (by norm_num))
  have hr50 : (-231826927/10000000000) ≤ rr 50 σ t ∧ rr 50 σ t ≤ (-40485183/2000000000) := imul_px (-231826927/10000000000) (-40485183/2000000000) hp50 hc50 (by norm_num)
  have hi50 : (-349815013/2500000000) ≤ ii 50 σ t ∧ ii 50 σ t ≤ (-1373926139/10000000000) := imul_px (-349815013/2500000000) (-1373926139/10000000000) hp50 hs50 (by norm_num)
  have hS50 : (-26157563619/5000000000) ≤ SR 50 σ t ∧ SR 50 σ t ≤ (-25285057713/5000000000) := SR_step 49 hS49 hr50 (by norm_num)
  have hI50 : (-1105149497/1250000000) ≤ SI 50 σ t ∧ SI 50 σ t ≤ (-7099671399/10000000000) := SI_step 49 hI49 hi50 (by norm_num)
  have hL51 := logb51
  have hp51 : (2313471/16777216) ≤ (((51:ℕ)):ℝ)^(-σ) ∧ (((51:ℕ)):ℝ)^(-σ) ≤ (2349283/16777216) := rpow_mid 51 (by norm_num) rp148 rp149 h1 h2
  have hx51 : (4792775/1048576) ≤ t * Real.log (((51:ℕ)):ℝ) ∧ t * Real.log (((51:ℕ)):ℝ) ≤ (4812345/1048576) := imul_nn (4792775/1048576) (4812345/1048576) hT hL51 (by norm_num)
  have hd51 := dtrig _ (2345/512) (9785/1048576) (by norm_num) hx51
  have hc51 : (-705876459/5000000000) ≤ Real.cos (t * Real.log (((51:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((51:ℕ)):ℝ)) ≤ (-306673163/2500000000) := cos_encl2 _ (2345/512) (isub (-705876459/5000000000) (-306673163/2500000000) (imul_py (-659625753/5000000000) (-82449629/625000000) pt147.1 hd51.1 (by norm_num)) (imul_nx (-23125353/2500000000) (23125353/2500000000) pt147.2 hd51.2 (by norm_num)) (by norm_num))
  have hs51 : (-1240613459/1250000000) ≤ Real.sin (t * Real.log (((51:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((51:ℕ)):ℝ)) ≤ (-1979970869/2000000000) := sin_encl2 _ (2345/512) (iadd (-1240613459/1250000000) (-1979970869/2000000000) (imul_py (-1239074601/1250000000) (-9912165209/10000000000) pt147.2 hd51.1 (by norm_num)) (imul_nx (-769429/625000000) (769429/625000000) pt147.1 hd51.2 (by norm_num)) (by norm_num))
  have hr51 : (-19768519/1000000000) ≤ rr 51 σ t ∧ rr 51 σ t ≤ (-84576543/5000000000) := imul_px (-19768519/1000000000) (-84576543/5000000000) hp51 hc51 (by norm_num)
  have hi51 : (-277953349/2000000000) ≤ ii 51 σ t ∧ ii 51 σ t ≤ (-341281681/2500000000) := imul_px (-277953349/2000000000) (-341281681/2500000000) hp51 hs51 (by norm_num)
  have hS51 : (-13128203107/2500000000) ≤ SR 51 σ t ∧ SR 51 σ t ≤ (-1585602141/312500000) := SR_step 50 hS50 hr51 (by norm_num)
  have hI51 : (-10230962721/10000000000) ≤ SI 51 σ t ∧ SI 51 σ t ≤ (-8464798123/10000000000) := SI_step 50 hI50 hi51 (by norm_num)
  have hL52 := logb52
  have hp52 : (2290945/16777216) ≤ (((52:ℕ)):ℝ)^(-σ) ∧ (((52:ℕ)):ℝ)^(-σ) ≤ (290823/2097152) := rpow_mid 52 (by norm_num) rp151 rp152 h1 h2
  have hx52 : (1204089/262144) ≤ t * Real.log (((52:ℕ)):ℝ) ∧ t * Real.log (((52:ℕ)):ℝ) ≤ (1208967/262144) := imul_nn (1204089/262144) (1208967/262144) hT hL52 (by norm_num)
  have hd52 := dtrig _ (4713/1024) (2439/262144) (by norm_num) hx52
  have hc52 : (-1188770917/10000000000) ≤ Real.cos (t * Real.log (((52:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((52:ℕ)):ℝ)) ≤ (-1003764123/10000000000) := cos_encl2 _ (4713/1024) (isub (-1188770917/10000000000) (-1003764123/10000000000) (imul_py (-548145623/5000000000) (-548121897/5000000000) pt150.1 hd52.1 (by norm_num)) (imul_nx (-92479671/10000000000) (92479671/10000000000) pt150.2 hd52.2 (by norm_num)) (by norm_num))
  have hs52 : (-9949925571/10000000000) ≤ Real.sin (t * Real.log (((52:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((52:ℕ)):ℝ)) ≤ (-4964547731/5000000000) := sin_encl2 _ (4713/1024) (iadd (-9949925571/10000000000) (-4964547731/5000000000) (imul_py (-4969862813/5000000000) (-9939295407/10000000000) pt150.2 hd52.1 (by norm_num)) (imul_nx (-2039989/2000000000) (2039989/2000000000) pt150.1 hd52.2 (by norm_num)) (by norm_num))
  have hr52 : (-8242653/500000000) ≤ rr 52 σ t ∧ rr 52 σ t ≤ (-137064957/10000000000) := imul_px (-8242653/500000000) (-137064957/10000000000) hp52 hc52 (by norm_num)
  have hi52 : (-1379808047/10000000000) ≤ ii 52 σ t ∧ ii 52 σ t ≤ (-677913773/5000000000) := imul_px (-1379808047/10000000000) (-677913773/5000000000) hp52 hs52 (by norm_num)
  have hS52 : (-3292354093/625000000) ≤ SR 52 σ t ∧ SR 52 σ t ≤ (-50876333469/10000000000) := SR_step 51 hS51 hr52 (by norm_num)
  have hI52 : (-725673173/625000000) ≤ SI 52 σ t ∧ SI 52 σ t ≤ (-9820625669/10000000000) := SI_step 51 hI51 hi52 (by norm_num)
  have hL53 := logb53
  have hp53 : (567265/4194304) ≤ (((53:ℕ)):ℝ)^(-σ) ∧ (((53:ℕ)):ℝ)^(-σ) ≤ (1152265/8388608) := rpow_mid 53 (by norm_num) rp154 rp155 h1 h2
  have hx53 : (4839665/1048576) ≤ t * Real.log (((53:ℕ)):ℝ) ∧ t * Real.log (((53:ℕ)):ℝ) ≤ (4859663/1048576) := imul_nn (4839665/1048576) (4859663/1048576) hT hL53 (by norm_num)
  have hd53 := dtrig _ (37/8) (9999/1048576) (by norm_num) hx53
  have hc53 : (-241942987/2500000000) ≤ Real.cos (t * Real.log (((53:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((53:ℕ)):ℝ)) ≤ (-777744243/10000000000) := cos_encl2 _ (37/8) (isub (-241942987/2500000000) (-777744243/10000000000) (imul_py (-872777937/10000000000) (-436369127/5000000000) pt153.1 hd53.1 (by norm_num)) (imul_nx (-94994011/10000000000) (94994011/10000000000) pt153.2 hd53.2 (by norm_num)) (by norm_num))
  have hs53 : (-155783793/156250000) ≤ Real.sin (t * Real.log (((53:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((53:ℕ)):ℝ)) ≤ (-398122583/400000000) := sin_encl2 _ (37/8) (iadd (-155783793/156250000) (-398122583/400000000) (imul_py (-79694721/80000000) (-4980693601/5000000000) pt153.2 hd53.1 (by norm_num)) (imul_nx (-8322627/10000000000) (8322627/10000000000) pt153.1 hd53.2 (by norm_num)) (by norm_num))
  have hr53 : (-5317353/400000000) ≤ rr 53 σ t ∧ rr 53 σ t ≤ (-52593599/5000000000) := imul_px (-5317353/400000000) (-52593599/5000000000) hp53 hc53 (by norm_num)
  have hi53 : (-171188557/1250000000) ≤ ii 53 σ t ∧ ii 53 σ t ≤ (-13461173/100000000) := imul_px (-171188557/1250000000) (-13461173/100000000) hp53 hs53 (by norm_num)
  have hS53 : (-52810599313/10000000000) ≤ SR 53 σ t ∧ SR 53 σ t ≤ (-50981520667/10000000000) := SR_step 52 hS52 hr53 (by norm_num)
  have hI53 : (-1622534903/1250000000) ≤ SI 53 σ t ∧ SI 53 σ t ≤ (-11166742969/10000000000) := SI_step 52 hI52 hi53 (by norm_num)
  have e1 := imul_nx (3161451721/1250000000) (26405299657/10000000000) hM hS53 (by norm_num)
  have e2 := imul_px (-15150419657/10000000000) (-12981338701/10000000000) hT hI53 (by norm_num)
  have e3 := icmul (-281819709/400000000) (-2787460747/5000000000) (((53:ℕ)):ℝ) (by positivity) hr53 (by norm_num)
  have hPR : (1547850693/5000000000) ≤ PRe 53 σ t ∧ PRe 53 σ t ≤ (3924519731/5000000000) := iadd (1547850693/5000000000) (3924519731/5000000000) (iadd (10141194111/10000000000) (3355990239/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-30819935693/5000000000) (-2370640711/400000000) hT hS53 (by norm_num)
  have f2 := imul_nx (2769875697/5000000000) (1622534903/2500000000) hM hI53 (by norm_num)
  have f3 := icmul (-9072993521/1250000000) (-713442169/100000000) (((53:ℕ)):ℝ) (by positivity) hi53 (by norm_num)
  have hPI : (1607102951/5000000000) ≤ PIm 53 σ t ∧ PIm 53 σ t ≤ (7778178999/10000000000) := isub (1607102951/5000000000) (7778178999/10000000000) (isub (-34065005499/5000000000) (-64805769169/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1547850693/5000000000)^2 ≤ PRe 53 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1607102951/5000000000)^2 ≤ PIm 53 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 53 σ t (1/2) (129/256) (747/640) (1152265/8388608) (1547850693/5000000000) (1607102951/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp53.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx1 (σ t : ℝ) (h1 : (129/256) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (93/80) ≤ t) (h4 : t ≤ (747/640)) : ZC σ t := by
  refine ⟨45, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (93/80) ≤ t ∧ t ≤ (747/640) := ⟨h3, h4⟩
  have hM : (-127/256) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1478901/2097152) := rpow_mid 2 (by norm_num) rp156 rp157 h1 h2
  have hx2 : (844925/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (848771/1048576) := imul_nn (844925/1048576) (848771/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (827/1024) (1923/1048576) (by norm_num) hx2
  have hc2 : (6898958871/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3462737897/5000000000) := cos_encl2 _ (827/1024) (isub (6898958871/10000000000) (3462737897/5000000000) (imul_nn (21600661/31250000) (1382444629/2000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-13252649/10000000000) (13252649/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3606866577/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3619549089/5000000000) := sin_encl2 _ (827/1024) (iadd (3606866577/5000000000) (3619549089/5000000000) (imul_nn (7226409589/10000000000) (7226421743/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-2535287/2000000000) (2535287/2000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4851953881/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4883810557/10000000000) := imul_nn (4851953881/10000000000) (4883810557/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (5073330807/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (5104975479/10000000000) := imul_nn (5073330807/10000000000) (5104975479/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (14851953881/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14883810557/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (5073330807/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (5104975479/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9644853/16777216) := rpow_mid 3 (by norm_num) rp158 rp159 h1 h2
  have hx3 : (669587/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (672365/524288) := imul_nn (669587/524288) (672365/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2621/2048) (1389/524288) (by norm_num) hx3
  have hc3 : (568764209/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (144729471/500000000) := cos_encl2 _ (2621/2048) (isub (568764209/2000000000) (144729471/500000000) (imul_nn (2869200197/10000000000) (717302567/2500000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-1586197/625000000) (1586197/625000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9571907353/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9587143813/10000000000) := sin_encl2 _ (2621/2048) (iadd (9571907353/10000000000) (9587143813/10000000000) (imul_nn (9579508773/10000000000) (9579542393/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-380071/500000000) (380071/500000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (101740543/625000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (416008971/2500000000) := imul_nn (101740543/625000000) (416008971/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (5479112991/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (344464901/625000000) := imul_nn (5479112991/10000000000) (344464901/625000000) hp3 hs3 (by norm_num)
  have hS3 : (16479802569/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16547846441/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (5276221899/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2123282779/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8343307/16777216) := rpow_mid 4 (by norm_num) rp160 rp161 h1 h2
  have hx4 : (1689703/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1696665/1048576) := imul_nn (1689703/1048576) (1696665/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3307/2048) (3481/1048576) (by norm_num) hx4
  have hc4 : (-472521543/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-203094213/5000000000) := cos_encl2 _ (3307/2048) (isub (-472521543/10000000000) (-203094213/5000000000) (imul_py (-109839049/2500000000) (-439353773/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-33165347/10000000000) (33165347/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (2497207511/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4995901097/5000000000) := sin_encl2 _ (3307/2048) (iadd (2497207511/2500000000) (4995901097/5000000000) (imul_nn (9990288593/10000000000) (1998068729/2000000000) pt6.2 hd4.1 (by norm_num)) (imul_nx (-1458549/10000000000) (1458549/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-234984893/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-40181287/2000000000) := imul_px (-234984893/10000000000) (-40181287/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (4940614043/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4968921733/10000000000) := imul_nn (4940614043/10000000000) (4968921733/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (4061204419/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (8173470003/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (15493057841/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3896333907/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7455979/16777216) := rpow_mid 5 (by norm_num) rp162 rp163 h1 h2
  have hx5 : (1961369/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1969767/1048576) := imul_nn (1961369/1048576) (1969767/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3839/2048) (4199/1048576) (by norm_num) hx5
  have hc5 : (-94652753/312500000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2952440091/10000000000) := cos_encl2 _ (3839/2048) (isub (-94652753/312500000) (-2952440091/10000000000) (imul_py (-747669021/2500000000) (-2990652103/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-9553003/2500000000) (9553003/2500000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2382566659/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9554295343/10000000000) := sin_encl2 _ (3839/2048) (iadd (2382566659/2500000000) (9554295343/10000000000) (imul_nn (4771121367/5000000000) (1908463849/2000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-5988049/5000000000) (5988049/5000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-1346071127/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-162984117/1250000000) := imul_px (-1346071127/10000000000) (-162984117/1250000000) hp5 hc5 (by norm_num)
  have hi5 : (2104404553/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (849206751/2000000000) := imul_nn (2104404553/5000000000) (849206751/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (14898746549/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1504306707/1000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (19701866947/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19831369383/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6801501/16777216) := rpow_mid 6 (by norm_num) rp164 rp165 h1 h2
  have hx6 : (545917/262144) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (548227/262144) := imul_nn (545917/262144) (548227/262144) hT hL6 (by norm_num)
  have hd6 := dtrig _ (2137/1024) (1155/262144) (by norm_num) hx6
  have hc6 : (-1243348397/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4896704479/10000000000) := cos_encl2 _ (2137/1024) (isub (-1243348397/2500000000) (-4896704479/10000000000) (imul_py (-987014597/2000000000) (-2467512541/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-38320603/10000000000) (38320603/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (8675588319/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (217979009/250000000) := sin_encl2 _ (2137/1024) (iadd (8675588319/10000000000) (217979009/250000000) (imul_nn (8697332129/10000000000) (173948331/200000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-2174381/1000000000) (2174381/1000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-504054747/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-123205133/625000000) := imul_px (-504054747/2500000000) (-123205133/625000000) hp6 hc6 (by norm_num)
  have hi6 : (3492559593/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (141390271/400000000) := imul_nn (3492559593/10000000000) (141390271/400000000) hp6 hs6 (by norm_num)
  have hS6 : (12882527561/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (6535892471/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (1159721327/500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (11683063079/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (786647/2097152) := rpow_mid 7 (by norm_num) rp166 rp167 h1 h2
  have hx7 : (1185919/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1190785/524288) := imul_nn (1185919/524288) (1190785/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2321/1024) (2433/524288) (by norm_num) hx7
  have hc7 : (-3222827581/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-6374349741/10000000000) := cos_encl2 _ (2321/1024) (isub (-3222827581/5000000000) (-6374349741/10000000000) (imul_py (-3205018481/5000000000) (-6409967941/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-178091/50000000) (178091/50000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (3822774493/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (3852562101/5000000000) := sin_encl2 _ (2321/1024) (iadd (3822774493/5000000000) (3852562101/5000000000) (imul_nn (7675295271/10000000000) (7675377917/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-5949257/2000000000) (5949257/2000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-483556299/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-47458541/200000000) := imul_px (-483556299/2000000000) (-47458541/200000000) hp7 hc7 (by norm_num)
  have hi7 : (2846145997/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (578042301/2000000000) := imul_nn (2846145997/10000000000) (578042301/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (5232373033/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2674714473/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (26040572537/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (26256337663/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2941829/8388608) := rpow_mid 8 (by norm_num) rp168 rp169 h1 h2
  have hx8 : (316847/131072) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (318161/131072) := imul_nn (316847/131072) (318161/131072) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4961/2048) (657/131072) (by norm_num) hx8
  have hc8 : (-7556159147/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7490019261/10000000000) := cos_encl2 _ (4961/2048) (isub (-7556159147/10000000000) (-7490019261/10000000000) (imul_py (-376156823/500000000) (-1880760487/2500000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-33022687/10000000000) (33022687/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (6550258561/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (3312880477/5000000000) := sin_encl2 _ (4961/2048) (iadd (6550258561/10000000000) (3312880477/5000000000) (imul_nn (52703747/80000000) (329402557/500000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-18854907/5000000000) (18854907/5000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-331236841/1250000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1302723791/5000000000) := imul_px (-331236841/1250000000) (-1302723791/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (1139273127/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2323610273/10000000000) := imul_nn (1139273127/5000000000) (2323610273/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (3907425669/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (809341031/1000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (28319118791/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (893123373/312500000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2772307/8388608) := rpow_mid 9 (by norm_num) rp170 rp171 h1 h2
  have hx9 : (2678349/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2689459/1048576) := imul_nn (2678349/1048576) (2689459/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (2621/1024) (5555/1048576) (by norm_num) hx9
  have hc9 : (-1676529699/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-416214363/500000000) := cos_encl2 _ (2621/1024) (isub (-1676529699/2000000000) (-416214363/500000000) (imul_py (-8353526489/10000000000) (-4176704633/5000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-14561003/5000000000) (14561003/5000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (2726406493/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (5541398429/10000000000) := sin_encl2 _ (2621/1024) (iadd (2726406493/5000000000) (5541398429/10000000000) (imul_nn (5497067137/10000000000) (2748572139/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-44254151/10000000000) (44254151/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-110813499/400000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-136376833/500000000) := imul_px (-110813499/400000000) (-136376833/500000000) hp9 hc9 (by norm_num)
  have hi9 : (1786669159/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1831347663/10000000000) := imul_nn (1786669159/10000000000) (1831347663/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (5044513863/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (107317473/200000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (602115759/200000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (30411295599/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5257919/16777216) := rpow_mid 10 (by norm_num) rp172 rp173 h1 h2
  have hx10 : (2806733/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2818099/1048576) := imul_nn (2806733/1048576) (2818099/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5493/2048) (5683/1048576) (by norm_num) hx10
  have hc10 : (-8986939119/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-4469368993/5000000000) := cos_encl2 _ (5493/2048) (isub (-8986939119/10000000000) (-4469368993/5000000000) (imul_py (-8962904371/10000000000) (-4481386367/5000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-6008687/2500000000) (6008687/2500000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (4386033663/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (4483251859/10000000000) := sin_encl2 _ (5493/2048) (iadd (4386033663/10000000000) (4483251859/10000000000) (imul_nn (886922039/2000000000) (4434675327/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-12144133/2500000000) (12144133/2500000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-704118579/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2776281289/10000000000) := imul_px (-704118579/2500000000) (-2776281289/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1362257537/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (175629371/1250000000) := imul_nn (1362257537/10000000000) (175629371/1250000000) hp10 hs10 (by norm_num)
  have hS10 : (2228039547/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2589592361/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (31468045487/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (31816330567/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5011363/16777216) := rpow_mid 11 (by norm_num) rp174 rp175 h1 h2
  have hx11 : (730633/262144) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (733687/262144) := imul_nn (730633/262144) (733687/262144) hT hL11 (by norm_num)
  have hd11 := dtrig _ (715/256) (1527/262144) (by norm_num) hx11
  have hc11 : (-1883667093/2000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-234459469/250000000) := cos_encl2 _ (715/256) (isub (-1883667093/2000000000) (-234459469/250000000) (imul_py (-4699218419/5000000000) (-9398277387/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-19898627/10000000000) (19898627/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (13129859/39062500) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (694158891/2000000000) := sin_encl2 _ (715/256) (iadd (13129859/39062500) (694158891/2000000000) (imul_nn (3415990201/10000000000) (1708024079/5000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-54746297/10000000000) (54746297/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2813261621/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-22201651/80000000) := imul_px (-2813261621/10000000000) (-22201651/80000000) hp11 hc11 (by norm_num)
  have hi11 : (994643717/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1036728079/10000000000) := imul_nn (994643717/10000000000) (1036728079/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (-292611037/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (-92807007/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (8115672301/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (16426529323/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (149887/524288) := rpow_mid 12 (by norm_num) rp176 rp177 h1 h2
  have hx12 : (3029025/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (3041247/1048576) := imul_nn (3029025/1048576) (3041247/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (741/256) (6111/1048576) (by norm_num) hx12
  have hc12 : (-4855302523/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9681935441/10000000000) := cos_encl2 _ (741/256) (isub (-4855302523/5000000000) (-9681935441/10000000000) (imul_py (-9696352577/10000000000) (-969618791/1000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-14252469/10000000000) (14252469/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (2389005583/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (156379121/625000000) := sin_encl2 _ (741/256) (iadd (2389005583/10000000000) (156379121/625000000) (imul_nn (2445514993/10000000000) (1222778263/5000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-5650941/1000000000) (5650941/1000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2776133459/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-548239331/2000000000) := imul_px (-2776133459/10000000000) (-548239331/2000000000) hp12 hc12 (by norm_num)
  have hi12 : (676386881/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (44706721/625000000) := imul_nn (676386881/10000000000) (44706721/625000000) hp12 hs12 (by norm_num)
  have hS12 : (-3361355533/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-2926810669/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (6627815217/2000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (16784183091/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (575847/2097152) := rpow_mid 13 (by norm_num) rp178 rp179 h1 h2
  have hx13 : (3126595/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3139261/1048576) := imul_nn (3126595/1048576) (3139261/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (6119/2048) (6333/1048576) (by norm_num) hx13
  have hc13 : (-9891213577/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1974505733/2000000000) := cos_encl2 _ (6119/2048) (isub (-9891213577/10000000000) (-1974505733/2000000000) (imul_py (-4940980619/5000000000) (-2470445251/2500000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-9252339/10000000000) (9252339/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (368057351/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (795811959/5000000000) := sin_encl2 _ (6119/2048) (iadd (368057351/2500000000) (795811959/5000000000) (imul_nn (153191269/1000000000) (191492579/1250000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-29841643/5000000000) (29841643/5000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-678995331/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2683822691/10000000000) := imul_px (-678995331/2500000000) (-2683822691/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (8004439/200000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (437036447/10000000000) := imul_nn (8004439/200000000) (437036447/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-6077336857/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-70132917/125000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (6707859607/2000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (34005402629/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1109479/4194304) := rpow_mid 14 (by norm_num) rp180 rp181 h1 h2
  have hx14 : (1608465/524288) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1615087/524288) := imul_nn (1608465/524288) (1615087/524288) hT hL14 (by norm_num)
  have hd14 := dtrig _ (787/256) (3311/524288) (by norm_num) hx14
  have hc14 : (-998156397/1000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-997286181/1000000000) := cos_encl2 _ (787/256) (isub (-998156397/1000000000) (-997286181/1000000000) (imul_py (-997731237/1000000000) (-997711341/1000000000) pt36.1 hd14.1 (by norm_num)) (imul_px (-10629/25000000) (10629/25000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (610206979/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (736238477/10000000000) := sin_encl2 _ (787/256) (iadd (610206979/10000000000) (736238477/10000000000) (imul_nn (134643203/2000000000) (673229441/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-15752259/2500000000) (15752259/2500000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-1320163681/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-2610967059/10000000000) := imul_px (-1320163681/5000000000) (-2610967059/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (79878291/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (97375051/5000000000) := imul_nn (79878291/5000000000) (97375051/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-8717664219/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-8221600419/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (33699054617/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (34200152731/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4241171/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4286279/16777216) := rpow_mid 15 (by norm_num) rp182 rp183 h1 h2
  have hx15 : (1650349/524288) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1657171/524288) := imul_nn (1650349/524288) (1657171/524288) hT hL15 (by norm_num)
  have hd15 := dtrig _ (1615/512) (3411/524288) (by norm_num) hx15
  have hc15 : (-625001221/625000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-2499538723/2500000000) := cos_encl2 _ (1615/512) (isub (-625001221/625000000) (-2499538723/2500000000) (imul_py (-399967721/400000000) (-9998981403/10000000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-826511/10000000000) (826511/10000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (-192093209/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-12396339/2000000000) := sin_encl2 _ (1615/512) (iadd (-192093209/10000000000) (-12396339/2000000000) (imul_py (-127038797/10000000000) (-127036107/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_nx (-16263603/2500000000) (16263603/2500000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-638706591/2500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-2527468477/10000000000) := imul_px (-638706591/2500000000) (-2527468477/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-1533637/312500000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-15668569/10000000000) := imul_px (-1533637/312500000) (-15668569/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (-11272490583/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-335908403/312500000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (33649978233/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (17092242081/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (2052213/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2074563/8388608) := rpow_mid 16 (by norm_num) rp184 rp185 h1 h2
  have hx16 : (1689703/524288) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (1696665/524288) := imul_nn (1689703/524288) (1696665/524288) hT hL16 (by norm_num)
  have hd16 := dtrig _ (3307/1024) (3481/524288) (by norm_num) hx16
  have hc16 : (-2491805447/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-4977672551/5000000000) := cos_encl2 _ (3307/1024) (isub (-2491805447/2500000000) (-4977672551/5000000000) (imul_py (-9961393227/10000000000) (-9961173663/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_nx (-5828561/10000000000) (5828561/10000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-944002353/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-12682907/156250000) := sin_encl2 _ (3307/1024) (iadd (-944002353/10000000000) (-12682907/156250000) (imul_py (-219465969/2500000000) (-35113781/400000000) pt42.2 hd16.1 (by norm_num)) (imul_nx (-66138477/10000000000) (66138477/10000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-2464965527/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-487100807/2000000000) := imul_px (-2464965527/10000000000) (-487100807/2000000000) hp16 hc16 (by norm_num)
  have hi16 : (-116729281/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-198578083/10000000000) := imul_px (-116729281/5000000000) (-198578083/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (-1373745611/1000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-13184572931/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (33416519671/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (33985906079/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3979993/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (2012145/8388608) := rpow_mid 17 (by norm_num) rp186 rp187 h1 h2
  have hx17 : (107925/32768) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (108363/32768) := imul_nn (107925/32768) (108363/32768) hT hL17 (by norm_num)
  have hd17 := dtrig _ (6759/2048) (219/32768) (by norm_num) hx17
  have hc17 : (-9884897161/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-1232944071/1250000000) := cos_encl2 _ (6759/2048) (isub (-9884897161/10000000000) (-1232944071/1250000000) (imul_py (-987433513/1000000000) (-9874114599/10000000000) pt45.1 hd17.1 (by norm_num)) (imul_nx (-10562031/10000000000) (10562031/10000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-329268703/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-1514320951/10000000000) := sin_encl2 _ (6759/2048) (iadd (-329268703/2000000000) (-1514320951/10000000000) (imul_py (-1580349881/10000000000) (-316062917/2000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-32996817/5000000000) (32996817/5000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-2371054459/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-2339891801/10000000000) := imul_px (-2371054459/10000000000) (-2339891801/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (-394902453/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-179618203/5000000000) := imul_px (-394902453/10000000000) (-179618203/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (-16108510569/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-3881116183/2500000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (16510808609/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (33626669673/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3866131/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1955017/8388608) := rpow_mid 18 (by norm_num) rp188 rp189 h1 h2
  have hx18 : (3522997/1048576) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (3537483/1048576) := imul_nn (3522997/1048576) (3537483/1048576) hT hL18 (by norm_num)
  have hd18 := dtrig _ (6895/2048) (7243/1048576) (by norm_num) hx18
  have hc18 : (-9763121427/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9732052549/10000000000) := cos_encl2 _ (6895/2048) (isub (-9763121427/10000000000) (-9732052549/10000000000) (imul_py (-4873851631/5000000000) (-4873735357/5000000000) pt48.1 hd18.1 (by norm_num)) (imul_nx (-3083633/2000000000) (3083633/2000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-2299434301/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-2164717247/10000000000) := sin_encl2 _ (6895/2048) (iadd (-2299434301/10000000000) (-2164717247/10000000000) (imul_py (-174383/781250) (-558012287/2500000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-67331901/10000000000) (67331901/10000000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-113767793/500000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-280331001/1250000000) := imul_px (-113767793/500000000) (-280331001/1250000000) hp18 hc18 (by norm_num)
  have hi18 : (-33493587/625000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-498836067/10000000000) := imul_px (-33493587/625000000) (-498836067/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (-18383866429/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-888355637/500000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (16242859913/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (16563916803/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1880713/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (237809/1048576) := rpow_mid 19 (by norm_num) rp190 rp191 h1 h2
  have hx19 : (3588921/1048576) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (3603655/1048576) := imul_nn (3588921/1048576) (3603655/1048576) hT hL19 (by norm_num)
  have hd19 := dtrig _ (439/128) (7367/1048576) (by norm_num) hx19
  have hc19 : (-2401957773/2500000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-74747427/78125000) := cos_encl2 _ (439/128) (isub (-2401957773/2500000000) (-74747427/78125000) (imul_py (-9587869191/10000000000) (-9587632557/10000000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-19961901/10000000000) (19961901/10000000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-363577841/1250000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2773829259/10000000000) := sin_encl2 _ (439/128) (iadd (-363577841/1250000000) (-2773829259/10000000000) (imul_py (-2774669/9765625) (-2841190931/10000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-8420209/1250000000) (8420209/1250000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-2178982453/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-268132129/1250000000) := imul_px (-2178982453/10000000000) (-268132129/1250000000) hp19 hc19 (by norm_num)
  have hi19 : (-329826671/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-621888249/10000000000) := imul_px (-329826671/5000000000) (-621888249/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-10281424441/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-4978042443/2500000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (7956516621/2500000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (32505945357/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (916179/4194304) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1853929/8388608) := rpow_mid 20 (by norm_num) rp192 rp193 h1 h2
  have hx20 : (1825853/524288) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (1833411/524288) := imul_nn (1825853/524288) (1833411/524288) hT hL20 (by norm_num)
  have hd20 := dtrig _ (7147/2048) (3779/524288) (by norm_num) hx20
  have hc20 : (-9424633483/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-9375208179/10000000000) := cos_encl2 _ (7147/2048) (isub (-9424633483/10000000000) (-9375208179/10000000000) (imul_py (-9400042923/10000000000) (-9399798739/10000000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-153691/62500000) (153691/62500000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-869845113/2500000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-835945811/2500000000) := sin_encl2 _ (7147/2048) (iadd (-869845113/2500000000) (-835945811/2500000000) (imul_py (-42645327/125000000) (-26652637/78125000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-16938573/2500000000) (16938573/2500000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-2082896391/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-2047865117/10000000000) := imul_px (-2082896391/10000000000) (-2047865117/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-384481211/5000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-182599067/2500000000) := imul_px (-384481211/5000000000) (-182599067/2500000000) hp20 hs20 (by norm_num)
  have hS20 : (-22645745273/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-21960034889/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (15528552031/5000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (31775549089/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3575033/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3617809/16777216) := rpow_mid 21 (by norm_num) rp194 rp195 h1 h2
  have hx21 : (3711167/1048576) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (3726145/1048576) := imul_nn (3711167/1048576) (3726145/1048576) hT hL21 (by norm_num)
  have hd21 := dtrig _ (7263/2048) (7489/1048576) (by norm_num) hx21
  have hc21 : (-2304990691/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9163473199/10000000000) := cos_encl2 _ (7263/2048) (isub (-2304990691/2500000000) (-9163473199/10000000000) (imul_py (-9191835199/10000000000) (-2297900191/2500000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-5625513/2000000000) (5625513/2000000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-250246467/625000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-193627281/500000000) := sin_encl2 _ (7263/2048) (iadd (-250246467/625000000) (-193627281/500000000) (imul_py (-3938294769/10000000000) (-3938194323/10000000000) pt57.2 hd21.1 (by norm_num)) (imul_nx (-65648703/10000000000) (65648703/10000000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-994088181/5000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-976315709/5000000000) := imul_px (-994088181/5000000000) (-976315709/5000000000) hp21 hc21 (by norm_num)
  have hi21 : (-172680649/2000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-51574701/625000000) := imul_px (-172680649/2000000000) (-51574701/625000000) hp21 hs21 (by norm_num)
  have hS21 : (-4926784327/2000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-23912666307/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (30193700817/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (30950353873/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3491569/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (883497/4194304) := rpow_mid 22 (by norm_num) rp196 rp197 h1 h2
  have hx22 : (1883943/524288) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (1891545/524288) := imul_nn (1883943/524288) (1891545/524288) hT hL22 (by norm_num)
  have hd22 := dtrig _ (3687/1024) (3801/524288) (by norm_num) hx22
  have hc22 : (-8997109809/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-8932634051/10000000000) := cos_encl2 _ (3687/1024) (isub (-8997109809/10000000000) (-8932634051/10000000000) (imul_py (-8964989731/10000000000) (-8964754129/10000000000) pt60.1 hd22.1 (by norm_num)) (imul_nx (-16060039/5000000000) (16060039/5000000000) pt60.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-1123863197/2500000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-1091336753/2500000000) := sin_encl2 _ (3687/1024) (iadd (-1123863197/2500000000) (-1091336753/2500000000) (imul_py (-4430458117/10000000000) (-4430341683/10000000000) pt60.2 hd22.1 (by norm_num)) (imul_nx (-64994671/10000000000) (64994671/10000000000) pt60.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-1895170099/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-185900379/1000000000) := imul_px (-1895170099/10000000000) (-185900379/1000000000) hp22 hc22 (by norm_num)
  have hi22 : (-946931613/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-908488649/10000000000) := imul_px (-946931613/10000000000) (-908488649/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-13264545867/5000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-25771670097/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (7311692301/2500000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (3755233153/1250000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (853409/4194304) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (863927/4194304) := rpow_mid 23 (by norm_num) rp198 rp199 h1 h2
  have hx23 : (955509/262144) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (959371/262144) := imul_nn (955509/262144) (959371/262144) hT hL23 (by norm_num)
  have hd23 := dtrig _ (935/256) (1931/262144) (by norm_num) hx23
  have hc23 : (-2189946057/2500000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-108594137/125000000) := cos_encl2 _ (935/256) (isub (-2189946057/2500000000) (-108594137/125000000) (imul_py (-4361887967/5000000000) (-4361769627/5000000000) pt63.1 hd23.1 (by norm_num)) (imul_nx (-18004147/5000000000) (18004147/5000000000) pt63.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-309536697/625000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-4823932713/10000000000) := sin_encl2 _ (935/256) (iadd (-309536697/625000000) (-4823932713/10000000000) (imul_py (-1222081561/2500000000) (-4888193621/10000000000) pt63.2 hd23.1 (by norm_num)) (imul_nx (-16065227/2500000000) (16065227/2500000000) pt63.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-1804307487/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-13809683/78125000) := imul_px (-1804307487/10000000000) (-13809683/78125000) hp23 hc23 (by norm_num)
  have hi23 : (-1020115319/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-122689831/1250000000) := imul_px (-1020115319/10000000000) (-122689831/1250000000) hp23 hs23 (by norm_num)
  have hS23 : (-28333399221/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-27539309521/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (5645330777/2000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (1816271661/625000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3340651/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (1691193/8388608) := rpow_mid 24 (by norm_num) rp200 rp201 h1 h2
  have hx24 : (3873951/1048576) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (3890017/1048576) := imul_nn (3873951/1048576) (3890017/1048576) hT hL24 (by norm_num)
  have hd24 := dtrig _ (3791/1024) (8033/1048576) (by norm_num) hx24
  have hc24 : (-1702065417/2000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (-263394359/312500000) := cos_encl2 _ (3791/1024) (isub (-1702065417/2000000000) (-263394359/312500000) (imul_py (-1693919511/2000000000) (-4234674509/5000000000) pt66.1 hd24.1 (by norm_num)) (imul_nx (-4072953/1000000000) (4072953/1000000000) pt66.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24 : (-2690727259/5000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (-5251529603/10000000000) := sin_encl2 _ (3791/1024) (iadd (-2690727259/5000000000) (-5251529603/10000000000) (imul_py (-5316570067/10000000000) (-2658207027/5000000000) pt66.2 hd24.1 (by norm_num)) (imul_nx (-64884451/10000000000) (64884451/10000000000) pt66.1 hd24.2 (by norm_num)) (by norm_num))
  have hr24 : (-26808317/156250000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (-41957313/250000000) := imul_px (-26808317/156250000) (-41957313/250000000) hp24 hc24 (by norm_num)
  have hi24 : (-271233267/2500000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (-1045675731/10000000000) := imul_px (-271233267/2500000000) (-1045675731/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (-30049131509/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (-29217602041/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (27141720817/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (5602934169/2000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (204507/1048576) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (3313519/16777216) := rpow_mid 25 (by norm_num) rp202 rp203 h1 h2
  have hx25 : (3923711/1048576) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (3939585/1048576) := imul_nn (3923711/1048576) (3939585/1048576) hT hL25 (by norm_num)
  have hd25 := dtrig _ (7679/2048) (7937/1048576) (by norm_num) hx25
  have hc25 : (-1650323271/2000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (-408245767/500000000) := cos_encl2 _ (7679/2048) (isub (-1650323271/2000000000) (-408245767/500000000) (imul_py (-4104191711/5000000000) (-8208148273/10000000000) pt69.1 hd25.1 (by norm_num)) (imul_nx (-43232933/10000000000) (43232933/10000000000) pt69.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25 : (-5773737693/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (-2824655211/5000000000) := sin_encl2 _ (7679/2048) (iadd (-5773737693/10000000000) (-2824655211/5000000000) (imul_py (-5711605869/10000000000) (-2855721123/5000000000) pt69.2 hd25.1 (by norm_num)) (imul_nx (-3883239/625000000) (3883239/625000000) pt69.1 hd25.2 (by norm_num)) (by norm_num))
  have hr25 : (-1629703497/10000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (-1592428533/10000000000) := imul_px (-1629703497/10000000000) (-1592428533/10000000000) hp25 hc25 (by norm_num)
  have hi25 : (-570159839/5000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (-550901187/5000000000) := imul_px (-570159839/5000000000) (-550901187/5000000000) hp25 hs25 (by norm_num)
  have hS25 : (-15839417503/5000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (-15405015287/5000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (26001401139/10000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (26912868471/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (3207587/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (3248675/16777216) := rpow_mid 26 (by norm_num) rp204 rp205 h1 h2
  have hx26 : (62055/16384) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (62313/16384) := imul_nn (62055/16384) (62313/16384) hT hL26 (by norm_num)
  have hd26 := dtrig _ (7773/2048) (129/16384) (by norm_num) hx26
  have hc26 : (-319422621/400000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-7889542489/10000000000) := cos_encl2 _ (7773/2048) (isub (-319422621/400000000) (-7889542489/10000000000) (imul_py (-7937677027/10000000000) (-7937430987/10000000000) pt72.1 hd26.1 (by norm_num)) (imul_nx (-23944249/5000000000) (23944249/5000000000) pt72.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26 : (-3072353993/5000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (-6019524299/10000000000) := sin_encl2 _ (7773/2048) (iadd (-3072353993/5000000000) (-6019524299/10000000000) (imul_py (-3041105203/5000000000) (-6082021879/10000000000) pt72.2 hd26.1 (by norm_num)) (imul_nx (-3124879/500000000) (3124879/500000000) pt72.1 hd26.2 (by norm_num)) (by norm_num))
  have hr26 : (-9664337/62500000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-75418931/500000000) := imul_px (-9664337/62500000) (-75418931/500000000) hp26 hc26 (by norm_num)
  have hi26 : (-118983741/1000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (-8991057/78125000) := imul_px (-118983741/1000000000) (-8991057/78125000) hp26 hs26 (by norm_num)
  have hS26 : (-16612564463/5000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (-16159204597/5000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (24811563729/10000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (1030480527/400000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (3146699/16777216) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (3187477/16777216) := rpow_mid 27 (by norm_num) rp206 rp207 h1 h2
  have hx27 : (1004381/262144) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (1008547/262144) := imul_nn (1004381/262144) (1008547/262144) hT hL27 (by norm_num)
  have hd27 := dtrig _ (7863/2048) (2083/262144) (by norm_num) hx27
  have hc27 : (-7713868601/10000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-761151961/1000000000) := cos_encl2 _ (7863/2048) (isub (-7713868601/10000000000) (-761151961/1000000000) (imul_py (-3831407531/5000000000) (-7662573149/10000000000) pt75.1 hd27.1 (by norm_num)) (imul_nx (-51053539/10000000000) (51053539/10000000000) pt75.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27 : (-6485938671/10000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (-1272791631/2000000000) := sin_encl2 _ (7863/2048) (iadd (-6485938671/10000000000) (-1272791631/2000000000) (imul_py (-803131229/1250000000) (-3212423497/5000000000) pt75.2 hd27.1 (by norm_num)) (imul_nx (-60888839/10000000000) (60888839/10000000000) pt75.1 hd27.2 (by norm_num)) (by norm_num))
  have hr27 : (-1465545819/10000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-356900113/2500000000) := imul_px (-1465545819/10000000000) (-356900113/2500000000) hp27 hc27 (by norm_num)
  have hi27 : (-616126667/5000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (-47744419/400000000) := imul_px (-616126667/5000000000) (-47744419/400000000) hp27 hs27 (by norm_num)
  have hS27 : (-6938134949/2000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (-16873004823/5000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (4715862079/2000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (245684027/100000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (3089119/16777216) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (782399/4194304) := rpow_mid 28 (by norm_num) rp208 rp209 h1 h2
  have hx28 : (4061541/1048576) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (4078235/1048576) := imul_nn (4061541/1048576) (4078235/1048576) hT hL28 (by norm_num)
  have hd28 := dtrig _ (7949/2048) (8347/1048576) (by norm_num) hx28
  have hc28 : (-7439998423/10000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-366622113/500000000) := cos_encl2 _ (7949/2048) (isub (-7439998423/10000000000) (-366622113/500000000) (imul_py (-3693168677/5000000000) (-7386103329/10000000000) pt78.1 hd28.1 (by norm_num)) (imul_nx (-53661069/10000000000) (53661069/10000000000) pt78.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28 : (-1699966823/2500000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (-6682058499/10000000000) := sin_encl2 _ (7949/2048) (iadd (-1699966823/2500000000) (-6682058499/10000000000) (imul_py (-3370534843/5000000000) (-1348171221/2000000000) pt78.2 hd28.1 (by norm_num)) (imul_nx (-29398803/5000000000) (29398803/5000000000) pt78.1 hd28.2 (by norm_num)) (by norm_num))
  have hr28 : (-1387845833/10000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-270018419/2000000000) := imul_px (-1387845833/10000000000) (-270018419/2000000000) hp28 hc28 (by norm_num)
  have hi28 : (-1268436759/10000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (-615169819/5000000000) := imul_px (-1268436759/10000000000) (-615169819/5000000000) hp28 hs28 (by norm_num)
  have hS28 : (-18039260289/5000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (-35096101741/10000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (5577718409/2500000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (11669031531/5000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (3034559/16777216) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (3074743/16777216) := rpow_mid 29 (by norm_num) rp210 rp211 h1 h2
  have hx29 : (4104609/1048576) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (4121183/1048576) := imul_nn (4104609/1048576) (4121183/1048576) hT hL29 (by norm_num)
  have hd29 := dtrig _ (8033/2048) (8287/1048576) (by norm_num) hx29
  have hc29 : (-3579668877/5000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-7047867607/10000000000) := cos_encl2 _ (8033/2048) (isub (-3579668877/5000000000) (-7047867607/10000000000) (imul_py (-1775928401/2500000000) (-7103491757/10000000000) pt81.1 hd29.1 (by norm_num)) (imul_nx (-1112483/200000000) (1112483/200000000) pt81.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29 : (-7094411953/10000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (-1745477361/2500000000) := sin_encl2 _ (8033/2048) (iadd (-7094411953/10000000000) (-1745477361/2500000000) (imul_py (-35191353/50000000) (-7038050797/10000000000) pt81.2 hd29.1 (by norm_num)) (imul_nx (-56141353/10000000000) (56141353/10000000000) pt81.1 hd29.2 (by norm_num)) (by norm_num))
  have hr29 : (-20501319/156250000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-50990987/400000000) := imul_px (-20501319/156250000) (-50990987/400000000) hp29 hc29 (by norm_num)
  have hi29 : (-1300185531/10000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (-126284457/1000000000) := imul_px (-1300185531/10000000000) (-126284457/1000000000) hp29 hs29 (by norm_num)
  have hS29 : (-18695302497/5000000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (-35518434/9765625) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (4202137621/2000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (5518804623/2500000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (745691/4194304) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (1511331/8388608) := rpow_mid 30 (by norm_num) rp212 rp213 h1 h2
  have hx30 : (1036489/262144) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (1040695/262144) := imul_nn (1036489/262144) (1040695/262144) hT hL30 (by norm_num)
  have hd30 := dtrig _ (4057/1024) (2103/262144) (by norm_num) hx30
  have hc30 : (-3439267057/5000000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-422560621/625000000) := cos_encl2 _ (4057/1024) (isub (-3439267057/5000000000) (-422560621/625000000) (imul_py (-6819861753/10000000000) (-6819642297/10000000000) pt84.1 hd30.1 (by norm_num)) (imul_nx (-58672361/10000000000) (58672361/10000000000) pt84.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30 : (-3684180837/5000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-7258704261/10000000000) := sin_encl2 _ (4057/1024) (iadd (-3684180837/5000000000) (-7258704261/10000000000) (imul_py (-91420633/125000000) (-1462683059/2000000000) pt84.2 hd30.1 (by norm_num)) (imul_nx (-27355517/5000000000) (27355517/5000000000) pt84.1 hd30.2 (by norm_num)) (by norm_num))
  have hr30 : (-1239269/10000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-1202009781/10000000000) := imul_px (-1239269/10000000) (-1202009781/10000000000) hp30 hc30 (by norm_num)
  have hi30 : (-1327518633/10000000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-322625067/2500000000) := imul_px (-1327518633/10000000000) (-322625067/2500000000) hp30 hs30 (by norm_num)
  have hS30 : (-19314936997/5000000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-37572886197/10000000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (307549523/156250000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (1299044889/625000000) := SI_step 29 hI29 hi30 (by norm_num)
  have hL31 := logb31
  have hp31 : (2933509/16777216) ≤ (((31:ℕ)):ℝ)^(-σ) ∧ (((31:ℕ)):ℝ)^(-σ) ≤ (2973129/16777216) := rpow_mid 31 (by norm_num) rp214 rp215 h1 h2
  have hx31 : (4185803/1048576) ≤ t * Real.log (((31:ℕ)):ℝ) ∧ t * Real.log (((31:ℕ)):ℝ) ≤ (4202805/1048576) := imul_nn (4185803/1048576) (4202805/1048576) hT hL31 (by norm_num)
  have hd31 := dtrig _ (4) (8501/1048576) (by norm_num) hx31
  have hc31 : (-6597791591/10000000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ≤ (-6474866017/10000000000) := cos_encl2 _ (4) (isub (-6597791591/10000000000) (-6474866017/10000000000) (imul_py (-6536436209/10000000000) (-6536221399/10000000000) pt87.1 hd31.1 (by norm_num)) (imul_nx (-30677691/5000000000) (30677691/5000000000) pt87.2 hd31.2 (by norm_num)) (by norm_num))
  have hs31 : (-3810508527/5000000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ≤ (-7514784143/10000000000) := sin_encl2 _ (4) (iadd (-3810508527/5000000000) (-7514784143/10000000000) (imul_py (-3784012477/5000000000) (-7567776243/10000000000) pt87.2 hd31.1 (by norm_num)) (imul_nx (-529921/100000000) (529921/100000000) pt87.1 hd31.2 (by norm_num)) (by norm_num))
  have hr31 : (-116920981/1000000000) ≤ rr 31 σ t ∧ rr 31 σ t ≤ (-141516907/1250000000) := imul_px (-116920981/1000000000) (-141516907/1250000000) hp31 hc31 (by norm_num)
  have hi31 : (-270107589/2000000000) ≤ ii 31 σ t ∧ ii 31 σ t ≤ (-328491433/2500000000) := imul_px (-270107589/2000000000) (-328491433/2500000000) hp31 hs31 (by norm_num)
  have hS31 : (-9949770951/2500000000) ≤ SR 31 σ t ∧ SR 31 σ t ≤ (-38705021453/10000000000) := SR_step 30 hS30 hr31 (by norm_num)
  have hI31 : (18332631527/10000000000) ≤ SI 31 σ t ∧ SI 31 σ t ≤ (4867688123/2500000000) := SI_step 30 hI30 hi31 (by norm_num)
  have hL32 := logb32
  have hp32 : (2886593/16777216) ≤ (((32:ℕ)):ℝ)^(-σ) ∧ (((32:ℕ)):ℝ)^(-σ) ≤ (1462971/8388608) := rpow_mid 32 (by norm_num) rp216 rp217 h1 h2
  have hx32 : (2112313/524288) ≤ t * Real.log (((32:ℕ)):ℝ) ∧ t * Real.log (((32:ℕ)):ℝ) ≤ (2120903/524288) := imul_nn (2112313/524288) (2120903/524288) hT hL32 (by norm_num)
  have hd32 := dtrig _ (2067/512) (4295/524288) (by norm_num) hx32
  have hc32 : (-6315097507/10000000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ≤ (-3093502189/5000000000) := cos_encl2 _ (2067/512) (isub (-6315097507/10000000000) (-3093502189/5000000000) (imul_py (-3125577911/5000000000) (-6250946063/10000000000) pt90.1 hd32.1 (by norm_num)) (imul_nx (-12788337/2000000000) (12788337/2000000000) pt90.2 hd32.2 (by norm_num)) (by norm_num))
  have hs32 : (-7856531819/10000000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ≤ (-484615637/625000000) := sin_encl2 _ (2067/512) (iadd (-7856531819/10000000000) (-484615637/625000000) (imul_py (-195133049/250000000) (-7805060051/10000000000) pt90.2 hd32.1 (by norm_num)) (imul_nx (-51209859/10000000000) (51209859/10000000000) pt90.1 hd32.2 (by norm_num)) (by norm_num))
  have hr32 : (-1101351323/10000000000) ≤ rr 32 σ t ∧ rr 32 σ t ≤ (-1064501019/10000000000) := imul_px (-1101351323/10000000000) (-1064501019/10000000000) hp32 hc32 (by norm_num)
  have hi32 : (-42818033/312500000) ≤ ii 32 σ t ∧ ii 32 σ t ≤ (-1334083657/10000000000) := imul_px (-42818033/312500000) (-1334083657/10000000000) hp32 hs32 (by norm_num)
  have hS32 : (-40900435127/10000000000) ≤ SR 32 σ t ∧ SR 32 σ t ≤ (-4971190309/1250000000) := SR_step 31 hS31 hr32 (by norm_num)
  have hI32 : (16962454471/10000000000) ≤ SI 32 σ t ∧ SI 32 σ t ≤ (3627333767/2000000000) := SI_step 31 hI31 hi32 (by norm_num)
  have hL33 := logb33
  have hp33 : (2841837/16777216) ≤ (((33:ℕ)):ℝ)^(-σ) ∧ (((33:ℕ)):ℝ)^(-σ) ≤ (2880923/16777216) := rpow_mid 33 (by norm_num) rp218 rp219 h1 h2
  have hx33 : (4261861/1048576) ≤ t * Real.log (((33:ℕ)):ℝ) ∧ t * Real.log (((33:ℕ)):ℝ) ≤ (4279323/1048576) := imul_nn (4261861/1048576) (4279323/1048576) hT hL33 (by norm_num)
  have hd33 := dtrig _ (8341/2048) (8731/1048576) (by norm_num) hx33
  have hc33 : (-1508957963/2500000000) ≤ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ≤ (-5902015151/10000000000) := cos_encl2 _ (8341/2048) (isub (-1508957963/2500000000) (-5902015151/10000000000) (imul_py (-2984513481/5000000000) (-5968820041/10000000000) pt93.1 hd33.1 (by norm_num)) (imul_nx (-6680489/1000000000) (6680489/1000000000) pt93.2 hd33.2 (by norm_num)) (by norm_num))
  have hs33 : (-8072837651/10000000000) ≤ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ≤ (-7973156953/10000000000) := sin_encl2 _ (8341/2048) (iadd (-8072837651/10000000000) (-7973156953/10000000000) (imul_py (-4011568183/5000000000) (-4011429119/5000000000) pt93.2 hd33.1 (by norm_num)) (imul_nx (-9940257/2000000000) (9940257/2000000000) pt93.1 hd33.2 (by norm_num)) (by norm_num))
  have hr33 : (-1036451269/10000000000) ≤ rr 33 σ t ∧ rr 33 σ t ≤ (-49986139/500000000) := imul_px (-1036451269/10000000000) (-49986139/500000000) hp33 hc33 (by norm_num)
  have hi33 : (-277247711/2000000000) ≤ ii 33 σ t ∧ ii 33 σ t ≤ (-21102291/156250000) := imul_px (-277247711/2000000000) (-21102291/156250000) hp33 hs33 (by norm_num)
  have hS33 : (-10484221599/2500000000) ≤ SR 33 σ t ∧ SR 33 σ t ≤ (-10192311313/2500000000) := SR_step 32 hS32 hr33 (by norm_num)
  have hI33 : (3894053979/2500000000) ≤ SI 33 σ t ∧ SI 33 σ t ≤ (16786122211/10000000000) := SI_step 32 hI32 hi33 (by norm_num)
  have hL34 := logb34
  have hp34 : (349885/2097152) ≤ (((34:ℕ)):ℝ)^(-σ) ∧ (((34:ℕ)):ℝ)^(-σ) ≤ (2837909/16777216) := rpow_mid 34 (by norm_num) rp220 rp221 h1 h2
  have hx34 : (1074507/262144) ≤ t * Real.log (((34:ℕ)):ℝ) ∧ t * Real.log (((34:ℕ)):ℝ) ≤ (1078965/262144) := imul_nn (1074507/262144) (1078965/262144) hT hL34 (by norm_num)
  have hd34 := dtrig _ (2103/512) (2229/262144) (by norm_num) hx34
  have hc34 : (-2878644409/5000000000) ≤ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ≤ (-175537687/312500000) := cos_encl2 _ (2103/512) (isub (-2878644409/5000000000) (-175537687/312500000) (imul_py (-5687350201/10000000000) (-5687144601/10000000000) pt96.1 hd34.1 (by norm_num)) (imul_nx (-69938617/10000000000) (69938617/10000000000) pt96.2 hd34.2 (by norm_num)) (by norm_num))
  have hs34 : (-8273567377/10000000000) ≤ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ≤ (-8176551407/10000000000) := sin_encl2 _ (2103/512) (iadd (-8273567377/10000000000) (-8176551407/10000000000) (imul_py (-32129719/39062500) (-12851423/15625000) pt96.2 hd34.1 (by norm_num)) (imul_nx (-48359313/10000000000) (48359313/10000000000) pt96.1 hd34.2 (by norm_num)) (by norm_num))
  have hr34 : (-97386013/1000000000) ≤ rr 34 σ t ∧ rr 34 σ t ≤ (-937164361/10000000000) := imul_px (-97386013/1000000000) (-937164361/10000000000) hp34 hc34 (by norm_num)
  have hi34 : (-279899017/2000000000) ≤ ii 34 σ t ∧ ii 34 σ t ≤ (-682080433/5000000000) := imul_px (-279899017/2000000000) (-682080433/5000000000) hp34 hs34 (by norm_num)
  have hS34 : (-21455373263/5000000000) ≤ SR 34 σ t ∧ SR 34 σ t ≤ (-41706409613/10000000000) := SR_step 33 hS33 hr34 (by norm_num)
  have hI34 : (14176720831/10000000000) ≤ SI 34 σ t ∧ SI 34 σ t ≤ (3084392269/2000000000) := SI_step 33 hI33 hi34 (by norm_num)
  have hL35 := logb35
  have hp35 : (2758179/16777216) ≤ (((35:ℕ)):ℝ)^(-σ) ∧ (((35:ℕ)):ℝ)^(-σ) ≤ (2796757/16777216) := rpow_mid 35 (by norm_num) rp222 rp223 h1 h2
  have hx35 : (4333861/1048576) ≤ t * Real.log (((35:ℕ)):ℝ) ∧ t * Real.log (((35:ℕ)):ℝ) ≤ (4351707/1048576) := imul_nn (4333861/1048576) (4351707/1048576) hT hL35 (by norm_num)
  have hd35 := dtrig _ (4241/1024) (8923/1048576) (by norm_num) hx35
  have hc35 : (-273727731/500000000) ≤ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ≤ (-266557297/500000000) := cos_encl2 _ (4241/1024) (isub (-273727731/500000000) (-266557297/500000000) (imul_py (-5402948093/10000000000) (-5402752467/10000000000) pt99.1 hd35.1 (by norm_num)) (imul_nx (-71606527/10000000000) (71606527/10000000000) pt99.2 hd35.2 (by norm_num)) (by norm_num))
  have hs35 : (-1692147021/2000000000) ≤ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ≤ (-8368476187/10000000000) := sin_encl2 _ (4241/1024) (iadd (-1692147021/2000000000) (-8368476187/10000000000) (imul_py (-8414757983/10000000000) (-8414453309/10000000000) pt99.2 hd35.1 (by norm_num)) (imul_nx (-22988561/5000000000) (22988561/5000000000) pt99.1 hd35.2 (by norm_num)) (by norm_num))
  have hr35 : (-456303327/5000000000) ≤ rr 35 σ t ∧ rr 35 σ t ≤ (-438220941/5000000000) := imul_px (-456303327/5000000000) (-438220941/5000000000) hp35 hc35 (by norm_num)
  have hi35 : (-352600517/2500000000) ≤ ii 35 σ t ∧ ii 35 σ t ≤ (-85986239/625000000) := imul_px (-352600517/2500000000) (-85986239/625000000) hp35 hs35 (by norm_num)
  have hS35 : (-2191167659/500000000) ≤ SR 35 σ t ∧ SR 35 σ t ≤ (-8516570299/2000000000) := SR_step 34 hS34 hr35 (by norm_num)
  have hI35 : (12766318763/10000000000) ≤ SI 35 σ t ∧ SI 35 σ t ≤ (14046181521/10000000000) := SI_step 34 hI34 hi35 (by norm_num)
  have hL36 := logb36
  have hp36 : (2719003/16777216) ≤ (((36:ℕ)):ℝ)^(-σ) ∧ (((36:ℕ)):ℝ)^(-σ) ≤ (344667/2097152) := rpow_mid 36 (by norm_num) rp224 rp225 h1 h2
  have hx36 : (546025/131072) ≤ t * Real.log (((36:ℕ)):ℝ) ∧ t * Real.log (((36:ℕ)):ℝ) ≤ (548247/131072) := imul_nn (546025/131072) (548247/131072) hT hL36 (by norm_num)
  have hd36 := dtrig _ (8549/2048) (1111/131072) (by norm_num) hx36
  have hc36 : (-1039520827/2000000000) ≤ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ≤ (-2525924559/5000000000) := cos_encl2 _ (8549/2048) (isub (-1039520827/2000000000) (-2525924559/5000000000) (imul_py (-2562409339/5000000000) (-204985383/400000000) pt102.1 hd36.1 (by norm_num)) (imul_nx (-72785457/10000000000) (72785457/10000000000) pt102.2 hd36.2 (by norm_num)) (by norm_num))
  have hs36 : (-2157604937/2500000000) ≤ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ≤ (-2135808177/2500000000) := sin_encl2 _ (8549/2048) (iadd (-2157604937/2500000000) (-2135808177/2500000000) (imul_py (-4293490233/5000000000) (-858667199/1000000000) pt102.2 hd36.1 (by norm_num)) (imul_nx (-21719641/5000000000) (21719641/5000000000) pt102.1 hd36.2 (by norm_num)) (by norm_num))
  have hr36 : (-854226411/10000000000) ≤ rr 36 σ t ∧ rr 36 σ t ≤ (-818728977/10000000000) := imul_px (-854226411/10000000000) (-818728977/10000000000) hp36 hc36 (by norm_num)
  have hi36 : (-1418409769/10000000000) ≤ ii 36 σ t ∧ ii 36 σ t ≤ (-276912157/2000000000) := imul_px (-1418409769/10000000000) (-276912157/2000000000) hp36 hs36 (by norm_num)
  have hS36 : (-44677579591/10000000000) ≤ SR 36 σ t ∧ SR 36 σ t ≤ (-5425197559/1250000000) := SR_step 35 hS35 hr36 (by norm_num)
  have hI36 : (5673954497/5000000000) ≤ SI 36 σ t ∧ SI 36 σ t ≤ (12364864/9765625) := SI_step 35 hI35 hi36 (by norm_num)
  have hL37 := logb37
  have hp37 : (1340717/8388608) ≤ (((37:ℕ)):ℝ)^(-σ) ∧ (((37:ℕ)):ℝ)^(-σ) ≤ (2719529/16777216) := rpow_mid 37 (by norm_num) rp226 rp227 h1 h2
  have hx37 : (1100347/262144) ≤ t * Real.log (((37:ℕ)):ℝ) ∧ t * Real.log (((37:ℕ)):ℝ) ≤ (1104837/262144) := imul_nn (1100347/262144) (1104837/262144) hT hL37 (by norm_num)
  have hd37 := dtrig _ (4307/1024) (2245/262144) (by norm_num) hx37
  have hc37 : (-984928407/2000000000) ≤ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ≤ (-2387337543/5000000000) := cos_encl2 _ (4307/1024) (isub (-984928407/2000000000) (-2387337543/5000000000) (imul_py (-1212436871/2500000000) (-4849569637/10000000000) pt105.1 hd37.1 (by norm_num)) (imul_nx (-74894551/10000000000) (74894551/10000000000) pt105.2 hd37.2 (by norm_num)) (by norm_num))
  have hs37 : (-8786814763/10000000000) ≤ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ≤ (-8703427633/10000000000) := sin_encl2 _ (4307/1024) (iadd (-8786814763/10000000000) (-8703427633/10000000000) (imul_py (-2186320387/2500000000) (-546560053/625000000) pt105.2 hd37.1 (by norm_num)) (imul_nx (-8306643/2000000000) (8306643/2000000000) pt105.1 hd37.2 (by norm_num)) (by norm_num))
  have hr37 : (-399133767/5000000000) ≤ rr 37 σ t ∧ rr 37 σ t ≤ (-763116843/10000000000) := imul_px (-399133767/5000000000) (-763116843/10000000000) hp37 hc37 (by norm_num)
  have hi37 : (-1424312447/10000000000) ≤ ii 37 σ t ∧ ii 37 σ t ≤ (-1391033337/10000000000) := imul_px (-1424312447/10000000000) (-1391033337/10000000000) hp37 hs37 (by norm_num)
  have hS37 : (-363806777/80000000) ≤ SR 37 σ t ∧ SR 37 σ t ≤ (-8832939463/2000000000) := SR_step 36 hS36 hr37 (by norm_num)
  have hI37 : (9923596547/10000000000) ≤ SI 37 σ t ∧ SI 37 σ t ≤ (11270587399/10000000000) := SI_step 36 hI36 hi37 (by norm_num)
  have hL38 := logb38
  have hp38 : (2645365/16777216) ≤ (((38:ℕ)):ℝ)^(-σ) ∧ (((38:ℕ)):ℝ)^(-σ) ≤ (2683227/16777216) := rpow_mid 38 (by norm_num) rp228 rp229 h1 h2
  have hx38 : (2217053/524288) ≤ t * Real.log (((38:ℕ)):ℝ) ∧ t * Real.log (((38:ℕ)):ℝ) ≤ (2226083/524288) := imul_nn (2217053/524288) (2226083/524288) hT hL38 (by norm_num)
  have hd38 := dtrig _ (4339/1024) (4515/524288) (by norm_num) hx38
  have hc38 : (-4650713783/10000000000) ≤ Real.cos (t * Real.log (((38:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((38:ℕ)):ℝ)) ≤ (-2248692369/5000000000) := cos_encl2 _ (4339/1024) (isub (-4650713783/10000000000) (-2248692369/5000000000) (imul_py (-4574134067/10000000000) (-2286982227/5000000000) pt108.1 hd38.1 (by norm_num)) (imul_nx (-19144929/2500000000) (19144929/2500000000) pt108.2 hd38.2 (by norm_num)) (by norm_num))
  have hs38 : (-558245791/625000000) ≤ Real.sin (t * Real.log (((38:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((38:ℕ)):ℝ)) ≤ (-1770564193/2000000000) := sin_encl2 _ (4339/1024) (iadd (-558245791/625000000) (-1770564193/2000000000) (imul_py (-8892541681/10000000000) (-444610597/500000000) pt108.2 hd38.1 (by norm_num)) (imul_nx (-1575639/400000000) (1575639/400000000) pt108.1 hd38.2 (by norm_num)) (by norm_num))
  have hr38 : (-743801641/10000000000) ≤ rr 38 σ t ∧ rr 38 σ t ≤ (-35456491/500000000) := imul_px (-743801641/10000000000) (-35456491/500000000) hp38 hc38 (by norm_num)
  have hi38 : (-142850893/1000000000) ≤ ii 38 σ t ∧ ii 38 σ t ≤ (-697938881/5000000000) := imul_px (-142850893/1000000000) (-697938881/5000000000) hp38 hs38 (by norm_num)
  have hS38 : (-23109824383/5000000000) ≤ SR 38 σ t ∧ SR 38 σ t ≤ (-8974765427/2000000000) := SR_step 37 hS37 hr38 (by norm_num)
  have hI38 : (8495087617/10000000000) ≤ SI 38 σ t ∧ SI 38 σ t ≤ (9874709637/10000000000) := SI_step 37 hI37 hi38 (by norm_num)
  have hL39 := logb39
  have hp39 : (652675/4194304) ≤ (((39:ℕ)):ℝ)^(-σ) ∧ (((39:ℕ)):ℝ)^(-σ) ≤ (2648335/16777216) := rpow_mid 39 (by norm_num) rp230 rp231 h1 h2
  have hx39 : (2232885/524288) ≤ t * Real.log (((39:ℕ)):ℝ) ∧ t * Real.log (((39:ℕ)):ℝ) ≤ (2241995/524288) := imul_nn (2232885/524288) (2241995/524288) hT hL39 (by norm_num)
  have hd39 := dtrig _ (2185/512) (4555/524288) (by norm_num) hx39
  have hc39 : (-4381297131/10000000000) ≤ Real.cos (t * Real.log (((39:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((39:ℕ)):ℝ)) ≤ (-4224283449/10000000000) := cos_encl2 _ (2185/512) (isub (-4381297131/10000000000) (-4224283449/10000000000) (imul_py (-4302871487/10000000000) (-4302709093/10000000000) pt111.1 hd39.1 (by norm_num)) (imul_nx (-19606411/2500000000) (19606411/2500000000) pt111.2 hd39.2 (by norm_num)) (by norm_num))
  have hs39 : (-9064303913/10000000000) ≤ Real.sin (t * Real.log (((39:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((39:ℕ)):ℝ)) ≤ (-280912399/312500000) := sin_encl2 _ (2185/512) (iadd (-9064303913/10000000000) (-280912399/312500000) (imul_py (-9026920681/10000000000) (-451329/500000) pt111.2 hd39.1 (by norm_num)) (imul_nx (-584113/156250000) (584113/156250000) pt111.1 hd39.2 (by norm_num)) (by norm_num))
  have hr39 : (-69160119/1000000000) ≤ rr 39 σ t ∧ rr 39 σ t ≤ (-657340097/10000000000) := imul_px (-69160119/1000000000) (-657340097/10000000000) hp39 hc39 (by norm_num)
  have hi39 : (-1430828173/10000000000) ≤ ii 39 σ t ∧ ii 39 σ t ≤ (-55952301/400000000) := imul_px (-1430828173/10000000000) (-55952301/400000000) hp39 hs39 (by norm_num)
  have hS39 : (-11727812489/2500000000) ≤ SR 39 σ t ∧ SR 39 σ t ≤ (-88928061/19531250) := SR_step 38 hS38 hr39 (by norm_num)
  have hI39 : (1766064861/2500000000) ≤ SI 39 σ t ∧ SI 39 σ t ≤ (264871941/312500000) := SI_step 38 hI38 hi39 (by norm_num)
  have hL40 := logb40
  have hp40 : (1288675/8388608) ≤ (((40:ℕ)):ℝ)^(-σ) ∧ (((40:ℕ)):ℝ)^(-σ) ≤ (2614763/16777216) := rpow_mid 40 (by norm_num) rp232 rp233 h1 h2
  have hx40 : (1124109/262144) ≤ t * Real.log (((40:ℕ)):ℝ) ∧ t * Real.log (((40:ℕ)):ℝ) ≤ (1128691/262144) := imul_nn (1124109/262144) (1128691/262144) hT hL40 (by norm_num)
  have hd40 := dtrig _ (275/64) (2291/262144) (by norm_num) hx40
  have hc40 : (-2058280249/5000000000) ≤ Real.cos (t * Real.log (((40:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((40:ℕ)):ℝ)) ≤ (-1978244963/5000000000) := cos_encl2 _ (275/64) (isub (-2058280249/5000000000) (-1978244963/5000000000) (imul_py (-403660229/1000000000) (-2018224067/5000000000) pt114.1 hd40.1 (by norm_num)) (imul_nx (-1249347/156250000) (1249347/156250000) pt114.2 hd40.2 (by norm_num)) (by norm_num))
  have hs40 : (-9184367451/10000000000) ≤ Real.sin (t * Real.log (((40:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((40:ℕ)):ℝ)) ≤ (-9113462511/10000000000) := sin_encl2 _ (275/64) (iadd (-9184367451/10000000000) (-9113462511/10000000000) (imul_py (-114363621/125000000) (-4574370141/5000000000) pt114.2 hd40.1 (by norm_num)) (imul_nx (-35277771/10000000000) (35277771/10000000000) pt114.1 hd40.2 (by norm_num)) (by norm_num))
  have hr40 : (-641574269/10000000000) ≤ rr 40 σ t ∧ rr 40 σ t ≤ (-303902009/5000000000) := imul_px (-641574269/10000000000) (-303902009/5000000000) hp40 hc40 (by norm_num)
  have hi40 : (-715701109/5000000000) ≤ ii 40 σ t ∧ ii 40 σ t ≤ (-700014311/5000000000) := imul_px (-715701109/5000000000) (-700014311/5000000000) hp40 hs40 (by norm_num)
  have hS40 : (-1902112969/400000000) ≤ SR 40 σ t ∧ SR 40 σ t ≤ (-36911177/8000000) := SR_step 39 hS39 hr40 (by norm_num)
  have hI40 : (2816428613/5000000000) ≤ SI 40 σ t ∧ SI 40 σ t ≤ (707587349/1000000000) := SI_step 39 hI39 hi40 (by norm_num)
  have hL41 := logb41
  have hp41 : (1272617/8388608) ≤ (((41:ℕ)):ℝ)^(-σ) ∧ (((41:ℕ)):ℝ)^(-σ) ≤ (2582429/16777216) := rpow_mid 41 (by norm_num) rp234 rp235 h1 h2
  have hx41 : (4526631/1048576) ≤ t * Real.log (((41:ℕ)):ℝ) ∧ t * Real.log (((41:ℕ)):ℝ) ≤ (4544985/1048576) := imul_nn (4526631/1048576) (4544985/1048576) hT hL41 (by norm_num)
  have hd41 := dtrig _ (8859/2048) (9177/1048576) (by norm_num) hx41
  have hc41 : (-963111853/2500000000) ≤ Real.cos (t * Real.log (((41:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((41:ℕ)):ℝ)) ≤ (-3690190943/10000000000) := cos_encl2 _ (8859/2048) (isub (-963111853/2500000000) (-3690190943/10000000000) (imul_py (-942847849/2500000000) (-3771246959/10000000000) pt117.1 hd41.1 (by norm_num)) (imul_nx (-5066001/625000000) (5066001/625000000) pt117.2 hd41.2 (by norm_num)) (by norm_num))
  have hs41 : (-9294572843/10000000000) ≤ Real.sin (t * Real.log (((41:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((41:ℕ)):ℝ)) ≤ (-1153525587/1250000000) := sin_encl2 _ (8859/2048) (iadd (-9294572843/10000000000) (-1153525587/1250000000) (imul_py (-4630783059/5000000000) (-9261211421/10000000000) pt117.2 hd41.1 (by norm_num)) (imul_nx (-1320269/400000000) (1320269/400000000) pt117.1 hd41.2 (by norm_num)) (by norm_num))
  have hr41 : (-37061691/625000000) ≤ rr 41 σ t ∧ rr 41 σ t ≤ (-559830633/10000000000) := imul_px (-37061691/625000000) (-559830633/10000000000) hp41 hc41 (by norm_num)
  have hi41 : (-357666231/2500000000) ≤ ii 41 σ t ∧ ii 41 σ t ≤ (-1399990341/10000000000) := imul_px (-357666231/2500000000) (-1399990341/10000000000) hp41 hs41 (by norm_num)
  have hS41 : (-48145811281/10000000000) ≤ SR 41 σ t ∧ SR 41 σ t ≤ (-46698801883/10000000000) := SR_step 40 hS40 hr41 (by norm_num)
  have hI41 : (2101096151/5000000000) ≤ SI 41 σ t ∧ SI 41 σ t ≤ (5675883149/10000000000) := SI_step 40 hI40 hi41 (by norm_num)
  have hL42 := logb42
  have hp42 : (2514277/16777216) ≤ (((42:ℕ)):ℝ)^(-σ) ∧ (((42:ℕ)):ℝ)^(-σ) ≤ (2551261/16777216) := rpow_mid 42 (by norm_num) rp236 rp237 h1 h2
  have hx42 : (4556105/1048576) ≤ t * Real.log (((42:ℕ)):ℝ) ∧ t * Real.log (((42:ℕ)):ℝ) ≤ (4574903/1048576) := imul_nn (4556105/1048576) (4574903/1048576) hT hL42 (by norm_num)
  have hd42 := dtrig _ (8917/2048) (9399/1048576) (by norm_num) hx42
  have hc42 : (-3591564497/10000000000) ≤ Real.cos (t * Real.log (((42:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((42:ℕ)):ℝ)) ≤ (-1711771001/5000000000) := cos_encl2 _ (8917/2048) (isub (-3591564497/10000000000) (-1711771001/5000000000) (imul_py (-1753811853/5000000000) (-3507482793/10000000000) pt120.1 hd42.1 (by norm_num)) (imul_nx (-83940791/10000000000) (83940791/10000000000) pt120.2 hd42.2 (by norm_num)) (by norm_num))
  have hs42 : (-9396085881/10000000000) ≤ Real.sin (t * Real.log (((42:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((42:ℕ)):ℝ)) ≤ (-2333206977/2500000000) := sin_encl2 _ (8917/2048) (iadd (-9396085881/10000000000) (-2333206977/2500000000) (imul_py (-4682322499/5000000000) (-9364268791/10000000000) pt120.2 hd42.1 (by norm_num)) (imul_nx (-31440883/10000000000) (31440883/10000000000) pt120.1 hd42.2 (by norm_num)) (by norm_num))
  have hr42 : (-546158459/10000000000) ≤ rr 42 σ t ∧ rr 42 σ t ≤ (-256530431/5000000000) := imul_px (-546158459/10000000000) (-256530431/5000000000) hp42 hc42 (by norm_num)
  have hi42 : (-285766929/2000000000) ≤ ii 42 σ t ∧ ii 42 σ t ≤ (-699320869/5000000000) := imul_px (-285766929/2000000000) (-699320869/5000000000) hp42 hs42 (by norm_num)
  have hS42 : (-2434598487/500000000) ≤ SR 42 σ t ∧ SR 42 σ t ≤ (-9442372549/2000000000) := SR_step 41 hS41 hr42 (by norm_num)
  have hI42 : (2773357657/10000000000) ≤ SI 42 σ t ∧ SI 42 σ t ≤ (4277241411/10000000000) := SI_step 41 hI41 hi42 (by norm_num)
  have hL43 := logb43
  have hp43 : (2484413/16777216) ≤ (((43:ℕ)):ℝ)^(-σ) ∧ (((43:ℕ)):ℝ)^(-σ) ≤ (2521189/16777216) := rpow_mid 43 (by norm_num) rp238 rp239 h1 h2
  have hx43 : (1146197/262144) ≤ t * Real.log (((43:ℕ)):ℝ) ∧ t * Real.log (((43:ℕ)):ℝ) ≤ (1150891/262144) := imul_nn (1146197/262144) (1150891/262144) hT hL43 (by norm_num)
  have hd43 := dtrig _ (8973/2048) (2347/262144) (by norm_num) hx43
  have hc43 : (-1667474851/5000000000) ≤ Real.cos (t * Real.log (((43:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((43:ℕ)):ℝ)) ≤ (-633095963/2000000000) := cos_encl2 _ (8973/2048) (isub (-1667474851/5000000000) (-633095963/2000000000) (imul_py (-3250279893/10000000000) (-406268703/1250000000) pt123.1 hd43.1 (by norm_num)) (imul_nx (-84669809/10000000000) (84669809/10000000000) pt123.2 hd43.2 (by norm_num)) (by norm_num))
  have hs43 : (-296442001/312500000) ≤ Real.sin (t * Real.log (((43:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((43:ℕ)):ℝ)) ≤ (-2356891219/2500000000) := sin_encl2 _ (8973/2048) (iadd (-296442001/312500000) (-2356891219/2500000000) (imul_py (-9457043969/10000000000) (-9456664939/10000000000) pt123.2 hd43.1 (by norm_num)) (imul_nx (-29100063/10000000000) (29100063/10000000000) pt123.1 hd43.2 (by norm_num)) (by norm_num))
  have hr43 : (-501158149/10000000000) ≤ rr 43 σ t ∧ rr 43 σ t ≤ (-29297021/625000000) := imul_px (-501158149/10000000000) (-29297021/625000000) hp43 hc43 (by norm_num)
  have hi43 : (-1425526261/10000000000) ≤ ii 43 σ t ∧ ii 43 σ t ≤ (-43626809/312500000) := imul_px (-1425526261/10000000000) (-43626809/312500000) hp43 hs43 (by norm_num)
  have hS43 : (-49193127889/10000000000) ≤ SR 43 σ t ∧ SR 43 σ t ≤ (-47680615081/10000000000) := SR_step 42 hS42 hr43 (by norm_num)
  have hI43 : (336957849/2500000000) ≤ SI 43 σ t ∧ SI 43 σ t ≤ (2881183523/10000000000) := SI_step 42 hI42 hi43 (by norm_num)
  have hL44 := logb44
  have hp44 : (2455577/16777216) ≤ (((44:ℕ)):ℝ)^(-σ) ∧ (((44:ℕ)):ℝ)^(-σ) ≤ (1246075/8388608) := rpow_mid 44 (by norm_num) rp240 rp241 h1 h2
  have hx44 : (1153203/262144) ≤ t * Real.log (((44:ℕ)):ℝ) ∧ t * Real.log (((44:ℕ)):ℝ) ≤ (1157965/262144) := imul_nn (1153203/262144) (1157965/262144) hT hL44 (by norm_num)
  have hd44 := dtrig _ (2257/512) (2381/262144) (by norm_num) hx44
  have hc44 : (-1540911599/5000000000) ≤ Real.cos (t * Real.log (((44:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((44:ℕ)):ℝ)) ≤ (-363547923/1250000000) := cos_encl2 _ (2257/512) (isub (-1540911599/5000000000) (-363547923/1250000000) (imul_py (-599033013/2000000000) (-2995041517/10000000000) pt126.1 hd44.1 (by norm_num)) (imul_nx (-86658133/10000000000) (86658133/10000000000) pt126.2 hd44.2 (by norm_num)) (by norm_num))
  have hs44 : (-9568115653/10000000000) ≤ Real.sin (t * Real.log (((44:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((44:ℕ)):ℝ)) ≤ (-9513313167/10000000000) := sin_encl2 _ (2257/512) (iadd (-9568115653/10000000000) (-9513313167/10000000000) (imul_py (-1908182237/2000000000) (-1908103527/2000000000) pt126.2 hd44.1 (by norm_num)) (imul_nx (-6801117/2500000000) (6801117/2500000000) pt126.1 hd44.2 (by norm_num)) (by norm_num))
  have hr44 : (-457785469/10000000000) ≤ rr 44 σ t ∧ rr 44 σ t ≤ (-106420507/2500000000) := imul_px (-457785469/10000000000) (-106420507/2500000000) hp44 hc44 (by norm_num)
  have hi44 : (-28425669/200000000) ≤ ii 44 σ t ∧ ii 44 σ t ≤ (-174050577/1250000000) := imul_px (-28425669/200000000) (-174050577/1250000000) hp44 hs44 (by norm_num)
  have hS44 : (-24825456679/5000000000) ≤ SR 44 σ t ∧ SR 44 σ t ≤ (-48106297109/10000000000) := SR_step 43 hS43 hr44 (by norm_num)
  have hI44 : (-36726027/5000000000) ≤ SI 44 σ t ∧ SI 44 σ t ≤ (1488778907/10000000000) := SI_step 43 hI43 hi44 (by norm_num)
  have hL45 := logb45
  have hp45 : (1213857/8388608) ≤ (((45:ℕ)):ℝ)^(-σ) ∧ (((45:ℕ)):ℝ)^(-σ) ≤ (308011/2097152) := rpow_mid 45 (by norm_num) rp242 rp243 h1 h2
  have hx45 : (4640027/1048576) ≤ t * Real.log (((45:ℕ)):ℝ) ∧ t * Real.log (((45:ℕ)):ℝ) ≤ (4658917/1048576) := imul_nn (4640027/1048576) (4658917/1048576) hT hL45 (by norm_num)
  have hd45 := dtrig _ (9081/2048) (9445/1048576) (by norm_num) hx45
  have hc45 : (-2833890023/10000000000) ≤ Real.cos (t * Real.log (((45:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((45:ℕ)):ℝ)) ≤ (-1330280639/5000000000) := cos_encl2 _ (9081/2048) (isub (-2833890023/10000000000) (-1330280639/5000000000) (imul_py (-85852543/312500000) (-109886797/400000000) pt129.1 hd45.1 (by norm_num)) (imul_nx (-86608647/10000000000) (86608647/10000000000) pt129.2 hd45.2 (by norm_num)) (by norm_num))
  have hs45 : (-481998273/500000000) ≤ Real.sin (t * Real.log (((45:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((45:ℕ)):ℝ)) ≤ (-76720667/80000000) := sin_encl2 _ (9081/2048) (iadd (-481998273/500000000) (-76720667/80000000) (imul_py (-9615219449/10000000000) (-4807414693/5000000000) pt129.2 hd45.1 (by norm_num)) (imul_nx (-24746011/10000000000) (24746011/10000000000) pt129.1 hd45.2 (by norm_num)) (by norm_num))
  have hr45 : (-416216517/10000000000) ≤ rr 45 σ t ∧ rr 45 σ t ≤ (-384991279/10000000000) := imul_px (-416216517/10000000000) (-384991279/10000000000) hp45 hc45 (by norm_num)
  have hi45 : (-283166447/2000000000) ≤ ii 45 σ t ∧ ii 45 σ t ≤ (-1387714127/10000000000) := imul_px (-283166447/2000000000) (-1387714127/10000000000) hp45 hs45 (by norm_num)
  have hS45 : (-400537039/80000000) ≤ SR 45 σ t ∧ SR 45 σ t ≤ (-12122822097/2500000000) := SR_step 44 hS44 hr45 (by norm_num)
  have hI45 : (-1489284289/10000000000) ≤ SI 45 σ t ∧ SI 45 σ t ≤ (5053239/500000000) := SI_step 44 hI44 hi45 (by norm_num)
  have e1 := imul_nx (23866806003/10000000000) (6209497553/2500000000) hM hS45 (by norm_num)
  have e2 := imul_px (-1738274007/10000000000) (29490387/2500000000) hT hI45 (by norm_num)
  have e3 := icmul (-3745948653/2000000000) (-3464921511/2000000000) (((45:ℕ)):ℝ) (by positivity) hr45 (by norm_num)
  have hPR : (3398788731/10000000000) ≤ PRe 45 σ t ∧ PRe 45 σ t ≤ (1526268841/2000000000) := iadd (3398788731/10000000000) (1526268841/2000000000) (iadd (5532132999/2500000000) (311949397/125000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-58437728151/10000000000) (-56371122751/10000000000) hT hS45 (by norm_num)
  have f2 := imul_nx (-25068803/5000000000) (184706157/2500000000) hM hI45 (by norm_num)
  have f3 := icmul (-2548498023/400000000) (-12489427143/2000000000) (((45:ℕ)):ℝ) (by positivity) hi45 (by norm_num)
  have hPI : (408822867/1250000000) ≤ PIm 45 σ t ∧ PIm 45 σ t ≤ (739146543/1000000000) := isub (408822867/1250000000) (739146543/1000000000) (isub (-59176552779/10000000000) (-11264197029/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3398788731/10000000000)^2 ≤ PRe 45 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (408822867/1250000000)^2 ≤ PIm 45 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 45 σ t (129/256) (65/128) (747/640) (308011/2097152) (3398788731/10000000000) (408822867/1250000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp45.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx2 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (129/256)) (h3 : (747/640) ≤ t) (h4 : t ≤ (75/64)) : ZC σ t := by
  refine ⟨53, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (747/640) ≤ t ∧ t ≤ (75/64) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-127/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11831203/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (212025/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (212935/262144) := imul_nn (212025/262144) (212935/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (415/512) (455/262144) (by norm_num) hx2
  have hc2 : (6878434069/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3451800129/5000000000) := cos_encl2 _ (415/512) (isub (6878434069/10000000000) (3451800129/5000000000) (imul_nn (6891011973/10000000000) (3445511177/5000000000) pt244.1 hd2.1 (by norm_num)) (imul_px (-786119/625000000) (786119/625000000) pt244.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3617334889/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1451720403/2000000000) := sin_encl2 _ (415/512) (iadd (3617334889/5000000000) (1451720403/2000000000) (imul_nn (3623315219/5000000000) (1449328271/2000000000) pt244.2 hd2.1 (by norm_num)) (imul_px (-598033/500000000) (598033/500000000) pt244.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (121265873/250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1220395927/2500000000) := imul_nn (121265873/250000000) (1220395927/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (5101850437/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (5132607917/10000000000) := imul_nn (5101850437/10000000000) (5132607917/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (371265873/250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3720395927/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (5101850437/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (5132607917/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (602803/1048576) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1344169/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1349975/1048576) := imul_nn (1344169/1048576) (1349975/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2631/2048) (2903/1048576) (by norm_num) hx3
  have hc3 : (2795830731/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2848960733/10000000000) := cos_encl2 _ (2631/2048) (isub (2795830731/10000000000) (2848960733/10000000000) (imul_nn (2822390323/10000000000) (2822401141/10000000000) pt245.1 hd3.1 (by norm_num)) (imul_px (-3319949/1250000000) (3319949/1250000000) pt245.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (2396396831/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9601251821/10000000000) := sin_encl2 _ (2631/2048) (iadd (2396396831/2500000000) (9601251821/10000000000) (imul_nn (9593401189/10000000000) (2398359489/2500000000) pt245.2 hd3.1 (by norm_num)) (imul_px (-1562773/2000000000) (1562773/2000000000) pt245.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1607260849/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1644848727/10000000000) := imul_nn (1607260849/10000000000) (1644848727/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (5510540767/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5543286941/10000000000) := imul_nn (5510540767/10000000000) (5543286941/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (16457895769/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (3305286487/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2653097801/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (5337947429/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (4171651/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1696201/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1703479/1048576) := imul_nn (1696201/1048576) (1703479/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (415/256) (3639/1048576) (by norm_num) hx4
  have hc4 : (-268711253/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-468098837/10000000000) := cos_encl2 _ (415/256) (isub (-268711253/5000000000) (-468098837/10000000000) (imul_py (-251381093/5000000000) (-502759157/10000000000) pt246.1 hd4.1 (by norm_num)) (imul_px (-216627/62500000) (216627/62500000) pt246.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (2496387143/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (998909831/1000000000) := sin_encl2 _ (415/256) (iadd (2496387143/2500000000) (998909831/1000000000) (imul_nn (9987293369/10000000000) (9987353513/10000000000) pt246.2 hd4.1 (by norm_num)) (imul_nx (-1744797/10000000000) (1744797/10000000000) pt246.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-134355659/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-232785341/10000000000) := imul_px (-134355659/5000000000) (-232785341/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (496580883/1000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2497275173/5000000000) := imul_nn (496580883/1000000000) (2497275173/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (16189184451/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (8146823547/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (7789100017/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3917611301/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3727987/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (984883/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (988877/524288) := imul_nn (984883/524288) (988877/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3855/2048) (1997/524288) (by norm_num) hx5
  have hc5 : (-3101389781/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-3028854837/10000000000) := cos_encl2 _ (3855/2048) (isub (-3101389781/10000000000) (-3028854837/10000000000) (imul_py (-3065133427/10000000000) (-3065111191/10000000000) pt247.1 hd5.1 (by norm_num)) (imul_px (-18128177/5000000000) (18128177/5000000000) pt247.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (190138391/200000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9530338637/10000000000) := sin_encl2 _ (3855/2048) (iadd (190138391/200000000) (9530338637/10000000000) (imul_nn (1189824321/1250000000) (9518663619/10000000000) pt247.2 hd5.1 (by norm_num)) (imul_nx (-5837509/5000000000) (5837509/5000000000) pt247.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-1386984213/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-673027721/5000000000) := imul_px (-1386984213/10000000000) (-673027721/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (2112488299/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2131049331/5000000000) := imul_nn (2112488299/5000000000) (2131049331/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (7401100119/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (3736897913/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2475397079/1250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9966271933/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (850187/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (2192907/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2202101/1048576) := imul_nn (2192907/1048576) (2202101/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1073/512) (4597/1048576) (by norm_num) hx6
  have hc6 : (-5049261731/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-994667433/2000000000) := cos_encl2 _ (1073/512) (isub (-5049261731/10000000000) (-994667433/2000000000) (imul_py (-626415441/1250000000) (-626409421/1250000000) pt248.1 hd6.1 (by norm_num)) (imul_px (-37938203/10000000000) (37938203/10000000000) pt248.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (8631653509/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4337838183/5000000000) := sin_encl2 _ (1073/512) (iadd (8631653509/10000000000) (4337838183/5000000000) (imul_nn (2163405839/2500000000) (8653706519/10000000000) pt248.2 hd6.1 (by norm_num)) (imul_nx (-21969847/10000000000) (21969847/10000000000) pt248.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-2061353147/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-2016194631/10000000000) := imul_px (-2061353147/10000000000) (-2016194631/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (218704927/625000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3541831209/10000000000) := imul_nn (218704927/625000000) (3541831209/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (12740847091/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (12931397021/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (2912806933/1250000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (938975003/400000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6293171/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (2381569/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2391295/1048576) := imul_nn (2381569/1048576) (2391295/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4661/2048) (4863/1048576) (by norm_num) hx7
  have hc7 : (-1629071531/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-6445578593/10000000000) := cos_encl2 _ (4661/2048) (isub (-1629071531/2500000000) (-6445578593/10000000000) (imul_py (-810120901/1250000000) (-6480897509/10000000000) pt249.1 hd7.1 (by norm_num)) (imul_px (-8829729/2500000000) (8829729/2500000000) pt249.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (1896360387/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (7645637249/10000000000) := sin_encl2 _ (4661/2048) (iadd (1896360387/2500000000) (7645637249/10000000000) (imul_nn (475968653/625000000) (7615580349/10000000000) pt249.2 hd7.1 (by norm_num)) (imul_nx (-300569/100000000) (300569/100000000) pt249.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1231462791/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-604437713/2500000000) := imul_px (-1231462791/5000000000) (-604437713/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (2845315979/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1444890173/5000000000) := imul_nn (2845315979/10000000000) (1444890173/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (10277921509/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (10513646169/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (26147771443/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (26364155421/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5883653/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (636249/262144) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (638887/262144) := imul_nn (636249/262144) (638887/262144) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4981/2048) (1319/262144) (by norm_num) hx8
  have hc8 : (-3809945127/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1888559999/2500000000) := cos_encl2 _ (4981/2048) (isub (-3809945127/5000000000) (-1888559999/2500000000) (imul_py (-3793556573/5000000000) (-474188569/625000000) pt250.1 hd8.1 (by norm_num)) (imul_px (-8194277/2500000000) (8194277/2500000000) pt250.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3238006183/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (102381957/156250000) := sin_encl2 _ (4981/2048) (iadd (3238006183/5000000000) (102381957/156250000) (imul_nn (814273447/1250000000) (3257135019/5000000000) pt250.2 hd8.1 (by norm_num)) (imul_nx (-3817521/1000000000) (3817521/1000000000) pt250.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-21552313/80000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1324609721/5000000000) := imul_px (-21552313/80000000) (-1324609721/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (2271092509/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2316640171/10000000000) := imul_nn (2271092509/10000000000) (2316640171/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (473992649/625000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (7864426727/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1776178997/625000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (3585099449/1250000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5544609/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (2689149/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2700163/1048576) := imul_nn (2689149/1048576) (2700163/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5263/2048) (5507/1048576) (by norm_num) hx9
  have hc9 : (-8437872551/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4190459287/5000000000) := cos_encl2 _ (5263/2048) (isub (-8437872551/10000000000) (-4190459287/5000000000) (imul_py (-8409453551/10000000000) (-4204668787/5000000000) pt251.1 hd9.1 (by norm_num)) (imul_px (-28419/10000000) (28419/10000000) pt251.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (1073392081/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (5455365991/10000000000) := sin_encl2 _ (5263/2048) (iadd (1073392081/2000000000) (5455365991/10000000000) (imul_nn (1352781471/2500000000) (10568751/19531250) pt251.2 hd9.1 (by norm_num)) (imul_nx (-44165479/10000000000) (44165479/10000000000) pt251.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-112505021/400000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-43277551/156250000) := imul_px (-112505021/400000000) (-43277551/156250000) hp9 hc9 (by norm_num)
  have hi9 : (443424239/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (909228099/5000000000) := imul_nn (443424239/2500000000) (909228099/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (4771256859/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (5094663463/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (7548140227/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (3049925179/1000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2628957/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (2817943/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2829417/1048576) := imul_nn (2817943/1048576) (2829417/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5515/2048) (5737/1048576) (by norm_num) hx10
  have hc10 : (-9033759399/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8986154621/10000000000) := cos_encl2 _ (5515/2048) (isub (-9033759399/10000000000) (-8986154621/10000000000) (imul_py (-4505012219/5000000000) (-4504944791/5000000000) pt252.1 hd10.1 (by norm_num)) (imul_px (-23734961/10000000000) (23734961/10000000000) pt252.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (428877927/1000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (175497441/400000000) := sin_encl2 _ (5515/2048) (iadd (428877927/1000000000) (175497441/400000000) (imul_nn (2169037591/5000000000) (4338140113/10000000000) pt252.2 hd10.1 (by norm_num)) (imul_nx (-6161989/1250000000) (6161989/1250000000) pt252.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2856726881/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-1408112889/5000000000) := imul_px (-2856726881/10000000000) (-1408112889/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (33602167/250000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (693714869/5000000000) := imul_nn (33602167/250000000) (693714869/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (957264989/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (455687537/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (7884161897/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (3985835191/1250000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2505679/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (1467149/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1473267/524288) := imul_nn (1467149/524288) (1473267/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5743/2048) (3059/524288) (by norm_num) hx11
  have hc11 : (-4727760653/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-9416732433/10000000000) := cos_encl2 _ (5743/2048) (isub (-4727760653/5000000000) (-9416732433/10000000000) (imul_py (-4718103589/5000000000) (-9436046561/10000000000) pt253.1 hd11.1 (by norm_num)) (imul_px (-1207133/625000000) (1207133/625000000) pt253.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (3255173459/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (3365342407/10000000000) := sin_encl2 _ (5743/2048) (iadd (3255173459/10000000000) (3365342407/10000000000) (imul_nn (2586117/7812500) (1655143053/5000000000) pt253.2 hd11.1 (by norm_num)) (imul_nx (-55056301/10000000000) (55056301/10000000000) pt253.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2784129/9765625) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2812779987/10000000000) := imul_px (-2784129/9765625) (-2812779987/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (486160503/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (40587573/400000000) := imul_nn (486160503/5000000000) (40587573/400000000) hp11 hs11 (by norm_num)
  have hS11 : (-468209059/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (-267171151/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (16254484297/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (32901370853/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4796379/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (3041239/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (3053609/1048576) := imul_nn (3041239/1048576) (3053609/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (93/32) (6185/1048576) (by norm_num) hx12
  have hc12 : (-243452471/250000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-971042199/1000000000) := cos_encl2 _ (93/32) (isub (-243452471/250000000) (-971042199/1000000000) (imul_py (-4862172499/5000000000) (-1215521979/1250000000) pt254.1 hd12.1 (by norm_num)) (imul_px (-6876921/5000000000) (6876921/5000000000) pt254.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (284295337/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (2389120887/10000000000) := sin_encl2 _ (93/32) (iadd (284295337/1250000000) (2389120887/10000000000) (imul_nn (2331721509/10000000000) (1165881037/5000000000) pt254.2 hd12.1 (by norm_num)) (imul_nx (-57358813/10000000000) (57358813/10000000000) pt254.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-562229737/2000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-277607823/1000000000) := imul_px (-562229737/2000000000) (-277607823/1000000000) hp12 hc12 (by norm_num)
  have hi12 : (325104757/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (689680209/10000000000) := imul_nn (325104757/5000000000) (689680209/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-3747566803/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-827605133/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (8289794527/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (16795525531/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4606771/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (1569601/524288) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1576127/524288) := imul_nn (1569601/524288) (1576127/524288) hT hL13 (by norm_num)
  have hd13 := dtrig _ (3) (3263/524288) (by norm_num) hx13
  have hc13 : (-9908707823/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9890950377/10000000000) := cos_encl2 _ (3) (isub (-9908707823/10000000000) (-9890950377/10000000000) (imul_py (-9899924967/10000000000) (-9899733233/10000000000) pt255.1 hd13.1 (by norm_num)) (imul_px (-1097857/1250000000) (1097857/1250000000) pt255.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (1349558797/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (1472814033/10000000000) := sin_encl2 _ (3) (iadd (1349558797/10000000000) (1472814033/10000000000) (imul_nn (1411172749/10000000000) (1411200081/10000000000) pt255.2 hd13.1 (by norm_num)) (imul_nx (-481359/78125000) (481359/78125000) pt255.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-1374091281/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-339488263/1250000000) := imul_px (-1374091281/5000000000) (-339488263/1250000000) hp13 hc13 (by norm_num)
  have hi13 : (370568533/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (51060667/1250000000) := imul_nn (370568533/10000000000) (51060667/1250000000) hp13 hs13 (by norm_num)
  have hS13 : (-1299149873/2000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1506581659/2500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (33529746641/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (16999768199/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4437911/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14 : (1614915/524288) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1621437/524288) := imul_nn (1614915/524288) (1621437/524288) hT hL14 (by norm_num)
  have hd14 := dtrig _ (6321/2048) (3261/524288) (by norm_num) hx14
  have hc14 : (-1997643301/2000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-4990582117/5000000000) := cos_encl2 _ (6321/2048) (isub (-1997643301/2000000000) (-4990582117/5000000000) (imul_py (-499239347/500000000) (-9984593799/10000000000) pt256.1 hd14.1 (by norm_num)) (imul_px (-685913/2000000000) (685913/2000000000) pt256.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (24463713/500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (613492959/10000000000) := sin_encl2 _ (6321/2048) (iadd (24463713/500000000) (613492959/10000000000) (imul_nn (137844569/2500000000) (551388943/10000000000) pt256.2 hd14.1 (by norm_num)) (imul_nx (-3881501/625000000) (3881501/625000000) pt256.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-1334732293/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-330027331/1250000000) := imul_px (-1334732293/5000000000) (-330027331/1250000000) hp14 hc14 (by norm_num)
  have hi14 : (808893/62500000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (163962979/10000000000) := imul_nn (808893/62500000) (163962979/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-9165213951/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-2166636321/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (33659169521/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (34163499377/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (2143137/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4331861/16777216) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15 : (3314011/1048576) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (3327653/1048576) := imul_nn (3314011/1048576) (3327653/1048576) hT hL15 (by norm_num)
  have hd15 := dtrig _ (3243/1024) (6821/1048576) (by norm_num) hx15
  have hc15 : (-4999213279/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-9994910917/10000000000) := cos_encl2 _ (3243/1024) (isub (-4999213279/5000000000) (-9994910917/10000000000) (imul_py (-2499193623/2500000000) (-9996562983/10000000000) pt257.1 hd15.1 (by norm_num)) (imul_nx (-826033/5000000000) (826033/5000000000) pt257.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (-159498587/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-188933511/10000000000) := sin_encl2 _ (3243/1024) (iadd (-159498587/5000000000) (-188933511/10000000000) (imul_py (-25396803/1000000000) (-50792531/2000000000) pt257.2 hd15.1 (by norm_num)) (imul_nx (-8128643/1250000000) (8128643/1250000000) pt257.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-2581584101/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-2553518223/10000000000) := imul_px (-2581584101/10000000000) (-2553518223/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-82364763/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-1206727/250000000) := imul_px (-82364763/10000000000) (-1206727/250000000) hp15 hs15 (by norm_num)
  have hS15 : (-2936699513/2500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-11220063507/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (16788402379/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (34115230297/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4149121/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2097153/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16 : (3393329/1048576) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3407055/1048576) := imul_nn (3393329/1048576) (3407055/1048576) hT hL16 (by norm_num)
  have hd16 := dtrig _ (6641/2048) (6863/1048576) (by norm_num) hx16
  have hc16 : (-1244444899/1250000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-4971068349/5000000000) := cos_encl2 _ (6641/2048) (isub (-1244444899/1250000000) (-4971068349/5000000000) (imul_py (-4974477247/5000000000) (-2487185349/2500000000) pt258.1 hd16.1 (by norm_num)) (imul_nx (-3302349/5000000000) (3302349/5000000000) pt258.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-537113659/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-235993139/2500000000) := sin_encl2 _ (6641/2048) (iadd (-537113659/5000000000) (-235993139/2500000000) (imul_py (-201822149/2000000000) (-1009089129/10000000000) pt258.2 hd16.1 (by norm_num)) (imul_nx (-65116573/10000000000) (65116573/10000000000) pt258.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-497778197/2000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-61468971/250000000) := imul_px (-497778197/2000000000) (-61468971/250000000) hp16 hc16 (by norm_num)
  have hi16 : (-134278479/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-23345091/1000000000) := imul_px (-134278479/5000000000) (-23345091/1000000000) hp16 hs16 (by norm_num)
  have hS16 : (-14235689037/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-13678822347/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (166541239/50000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (33881779387/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (4024285/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (4069075/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17 : (3467411/1048576) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (3481453/1048576) := imul_nn (3467411/1048576) (3481453/1048576) hT hL17 (by norm_num)
  have hd17 := dtrig _ (3393/1024) (7021/1048576) (by norm_num) hx17
  have hc17 : (-4932047633/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-9840969751/10000000000) := cos_encl2 _ (3393/1024) (isub (-4932047633/5000000000) (-9840969751/10000000000) (imul_py (-492632147/500000000) (-9852422077/10000000000) pt259.1 hd17.1 (by norm_num)) (imul_nx (-5726163/5000000000) (5726163/5000000000) pt259.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-888179403/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-822189423/5000000000) := sin_encl2 _ (3393/1024) (iadd (-888179403/5000000000) (-822189423/5000000000) (imul_py (-1710387997/10000000000) (-342069931/2000000000) pt259.2 hd17.1 (by norm_num)) (imul_nx (-65970809/10000000000) (65970809/10000000000) pt259.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-2392395941/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-9220761/39062500) := imul_px (-2392395941/10000000000) (-9220761/39062500) hp17 hc17 (by norm_num)
  have hi17 : (-430830551/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-24651919/625000000) := imul_px (-430830551/10000000000) (-24651919/625000000) hp17 hs17 (by norm_num)
  have hS17 : (-8314042489/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-16039337163/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (32877417249/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (33487348683/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3910029/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1977215/8388608) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18 : (3537463/1048576) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (3551689/1048576) := imul_nn (3537463/1048576) (3551689/1048576) hT hL18 (by norm_num)
  have hd18 := dtrig _ (6923/2048) (7113/1048576) (by norm_num) hx18
  have hc18 : (-9732320203/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9700008607/10000000000) := cos_encl2 _ (6923/2048) (isub (-9732320203/10000000000) (-9700008607/10000000000) (imul_py (-9716276181/10000000000) (-9716052629/10000000000) pt260.1 hd18.1 (by norm_num)) (imul_nx (-8022011/5000000000) (8022011/5000000000) pt260.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-1215534619/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-2299194383/10000000000) := sin_encl2 _ (6923/2048) (iadd (-1215534619/5000000000) (-2299194383/10000000000) (imul_py (-118257951/500000000) (-2365104601/10000000000) pt260.2 hd18.1 (by norm_num)) (imul_nx (-32955109/5000000000) (32955109/5000000000) pt260.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-1146965593/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-452128827/2000000000) := imul_px (-1146965593/5000000000) (-452128827/2000000000) hp18 hc18 (by norm_num)
  have hi18 : (-573008843/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-66980099/1250000000) := imul_px (-573008843/10000000000) (-66980099/1250000000) hp18 hs18 (by norm_num)
  have hS18 : (-4730504041/2500000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-9149990649/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (16152204203/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (32951507891/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3804939/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (15035/65536) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19 : (1801827/524288) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (1809309/524288) := imul_nn (1801827/524288) (1809309/524288) hT hL19 (by norm_num)
  have hd19 := dtrig _ (7053/2048) (3741/524288) (by norm_num) hx19
  have hc19 : (-1913583361/2000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9525193403/10000000000) := cos_encl2 _ (7053/2048) (isub (-1913583361/2000000000) (-9525193403/10000000000) (imul_py (-9546676619/10000000000) (-9546433589/10000000000) pt261.1 hd19.1 (by norm_num)) (imul_nx (-10620093/5000000000) (10620093/5000000000) pt261.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-3044856671/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-581708469/2000000000) := sin_encl2 _ (7053/2048) (iadd (-3044856671/10000000000) (-581708469/2000000000) (imul_py (-1488368699/5000000000) (-1488330809/5000000000) pt261.2 hd19.1 (by norm_num)) (imul_nx (-68119273/10000000000) (68119273/10000000000) pt261.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-274379023/1250000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-2160238019/10000000000) := imul_px (-274379023/1250000000) (-2160238019/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-349269257/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-164908561/2500000000) := imul_px (-349269257/5000000000) (-164908561/2500000000) hp19 hs19 (by norm_num)
  have hS19 : (-5279262087/2500000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-20460219317/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (7901467473/2500000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (32291873647/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3707853/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1875751/8388608) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20 : (916511/262144) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (920289/262144) := imul_nn (916511/262144) (920289/262144) hT hL20 (by norm_num)
  have hd20 := dtrig _ (7175/2048) (1889/262144) (by norm_num) hx20
  have hc20 : (-1172253793/1250000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-1865354381/2000000000) := cos_encl2 _ (7175/2048) (isub (-1172253793/1250000000) (-1865354381/2000000000) (imul_py (-1870504507/2000000000) (-4676139857/5000000000) pt262.1 hd20.1 (by norm_num)) (imul_nx (-25507809/10000000000) (25507809/10000000000) pt262.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-721442691/2000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-3472333683/10000000000) := sin_encl2 _ (7175/2048) (iadd (-721442691/2000000000) (-3472333683/10000000000) (imul_py (-1769909761/5000000000) (-13827061/39062500) pt262.2 hd20.1 (by norm_num)) (imul_nx (-67393933/10000000000) (67393933/10000000000) pt262.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-2096992707/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1030632829/5000000000) := imul_px (-2096992707/10000000000) (-1030632829/5000000000) hp20 hc20 (by norm_num)
  have hi20 : (-403298989/5000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-767404011/10000000000) := imul_px (-403298989/5000000000) (-767404011/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-4642808211/2000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-900859399/400000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (15399635957/5000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (7881117409/2500000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (904451/4194304) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3661091/16777216) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21 : (1862949/524288) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1870555/524288) := imul_nn (1862949/524288) (1870555/524288) hT hL21 (by norm_num)
  have hd21 := dtrig _ (1823/512) (3803/524288) (by norm_num) hx21
  have hc21 : (-1145582113/1250000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-2276350033/2500000000) := cos_encl2 _ (1823/512) (isub (-1145582113/1250000000) (-2276350033/2500000000) (imul_py (-9135148681/10000000000) (-1826981671/2000000000) pt263.1 hd21.1 (by norm_num)) (imul_nx (-29508223/10000000000) (29508223/10000000000) pt263.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-4134316557/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-250105203/625000000) := sin_encl2 _ (1823/512) (iadd (-4134316557/10000000000) (-250105203/625000000) (imul_py (-2034026707/5000000000) (-4067946391/10000000000) pt263.2 hd21.1 (by norm_num)) (imul_nx (-66263143/10000000000) (66263143/10000000000) pt263.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-999946681/5000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-981734783/5000000000) := imul_px (-999946681/5000000000) (-981734783/5000000000) hp21 hc21 (by norm_num)
  have hi21 : (-902182409/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-862914661/10000000000) := imul_px (-902182409/10000000000) (-862914661/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-25213934417/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-24484954541/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (5979417901/2000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (1226462199/400000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3533983/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3576917/16777216) := rpow_mid 22 (by norm_num) rp61 rp62 h1 h2
  have hx22 : (3783079/1048576) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (3798617/1048576) := imul_nn (3783079/1048576) (3798617/1048576) hT hL22 (by norm_num)
  have hd22 := dtrig _ (1851/512) (7769/1048576) (by norm_num) hx22
  have hc22 : (-446646303/500000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-1773018313/2000000000) := cos_encl2 _ (1851/512) (isub (-446646303/500000000) (-1773018313/2000000000) (imul_py (-4449565471/5000000000) (-8898886683/10000000000) pt264.1 hd22.1 (by norm_num)) (imul_nx (-16897559/5000000000) (16897559/5000000000) pt264.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-4627235699/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-2247620737/5000000000) := sin_encl2 _ (1851/512) (iadd (-4627235699/10000000000) (-2247620737/5000000000) (imul_py (-912260237/2000000000) (-1140293997/2500000000) pt264.2 hd22.1 (by norm_num)) (imul_nx (-32967257/5000000000) (32967257/5000000000) pt264.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-1904507583/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-233419857/1250000000) := imul_px (-1904507583/10000000000) (-233419857/1250000000) hp22 hc22 (by norm_num)
  have hi22 : (-123316333/1250000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-946885761/10000000000) := imul_px (-123316333/1250000000) (-946885761/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-13559221/5000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-26352313397/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (28910558841/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (14857334607/5000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3455703/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1749147/8388608) := rpow_mid 23 (by norm_num) rp64 rp65 h1 h2
  have hx23 : (119917/32768) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (120403/32768) := imul_nn (119917/32768) (120403/32768) hT hL23 (by norm_num)
  have hd23 := dtrig _ (3755/1024) (243/32768) (by norm_num) hx23
  have hc23 : (-8688430657/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-215345097/250000000) := cos_encl2 _ (3755/1024) (isub (-8688430657/10000000000) (-215345097/250000000) (imul_py (-865123621/1000000000) (-8650998327/10000000000) pt265.1 hd23.1 (by norm_num)) (imul_nx (-37194447/10000000000) (37194447/10000000000) pt265.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-5079742501/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-990258681/2000000000) := sin_encl2 _ (3755/1024) (iadd (-5079742501/10000000000) (-990258681/2000000000) (imul_py (-501558691/1000000000) (-1253862249/2500000000) pt265.2 hd23.1 (by norm_num)) (imul_nx (-64155591/10000000000) (64155591/10000000000) pt265.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-1811664393/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-354847287/2000000000) := imul_px (-1811664393/10000000000) (-354847287/2000000000) hp23 hc23 (by norm_num)
  have hi23 : (-105920033/1000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-1019847361/10000000000) := imul_px (-105920033/1000000000) (-1019847361/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (-28930106393/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-3515818729/1250000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (27851358511/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (28694821853/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3382381/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (3424637/16777216) := rpow_mid 24 (by norm_num) rp67 rp68 h1 h2
  have hx24 : (3889495/1048576) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (3905193/1048576) := imul_nn (3889495/1048576) (3905193/1048576) hT hL24 (by norm_num)
  have hd24 := dtrig _ (1903/512) (7849/1048576) (by norm_num) hx24
  have hc24 : (-1686306641/2000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (-4174928083/5000000000) := cos_encl2 _ (1903/512) (isub (-1686306641/2000000000) (-4174928083/5000000000) (imul_py (-8390812223/10000000000) (-2097644287/2500000000) pt266.1 hd24.1 (by norm_num)) (imul_nx (-20360491/5000000000) (20360491/5000000000) pt266.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24 : (-687858763/1250000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (-672137587/1250000000) := sin_encl2 _ (1903/512) (iadd (-687858763/1250000000) (-672137587/1250000000) (imul_py (-1360015401/2500000000) (-1359977299/2500000000) pt266.2 hd24.1 (by norm_num)) (imul_nx (-125617/20000000) (125617/20000000) pt266.1 hd24.2 (by norm_num)) (by norm_num))
  have hr24 : (-1721080577/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (-210422239/1250000000) := imul_px (-1721080577/10000000000) (-210422239/1250000000) hp24 hc24 (by norm_num)
  have hi24 : (-561634677/5000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (-271013427/2500000000) := imul_px (-561634677/5000000000) (-271013427/2500000000) hp24 hs24 (by norm_num)
  have hS24 : (-3065118697/1000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (-465780121/156250000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (26728089157/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (5522153629/2000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (1656757/8388608) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (1677723/8388608) := rpow_mid 25 (by norm_num) rp70 rp71 h1 h2
  have hx25 : (3939533/1048576) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (3955507/1048576) := imul_nn (3939533/1048576) (3955507/1048576) hT hL25 (by norm_num)
  have hd25 := dtrig _ (3855/1024) (7987/1048576) (by norm_num) hx25
  have hc25 : (-8165438077/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (-8076309171/10000000000) := cos_encl2 _ (3855/1024) (isub (-8165438077/10000000000) (-8076309171/10000000000) (imul_py (-8120991417/10000000000) (-8120755831/10000000000) pt267.1 hd25.1 (by norm_num)) (imul_nx (-2222333/500000000) (2222333/500000000) pt267.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25 : (-1474263093/2500000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (-5773167963/10000000000) := sin_encl2 _ (3855/1024) (iadd (-1474263093/2500000000) (-5773167963/10000000000) (imul_py (-2917597403/5000000000) (-5835025529/10000000000) pt267.2 hd25.1 (by norm_num)) (imul_nx (-30928783/5000000000) (30928783/5000000000) pt267.1 hd25.2 (by norm_num)) (by norm_num))
  have hr25 : (-1633088979/10000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (-1595077723/10000000000) := imul_px (-1633088979/10000000000) (-1595077723/10000000000) hp25 hc25 (by norm_num)
  have hi25 : (-1179411459/10000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (-228041087/2000000000) := imul_px (-1179411459/10000000000) (-228041087/2000000000) hp25 hs25 (by norm_num)
  have hS25 : (-32284275949/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (-31405005467/10000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (12774338849/5000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (2647056271/1000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (1624335/8388608) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (3290285/16777216) := rpow_mid 26 (by norm_num) rp73 rp74 h1 h2
  have hx26 : (1993767/524288) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (2001881/524288) := imul_nn (1993767/524288) (2001881/524288) hT hL26 (by norm_num)
  have hd26 := dtrig _ (1951/512) (4057/524288) (by norm_num) hx26
  have hc26 : (-1578539131/2000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-7796482499/10000000000) := cos_encl2 _ (1951/512) (isub (-1578539131/2000000000) (-7796482499/10000000000) (imul_py (-784470651/1000000000) (-1961117911/2500000000) pt268.1 hd26.1 (by norm_num)) (imul_nx (-9597829/2000000000) (9597829/2000000000) pt268.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26 : (-3131181333/5000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (-3070385267/5000000000) := sin_encl2 _ (1951/512) (iadd (-3131181333/5000000000) (-3070385267/5000000000) (imul_py (-6201659437/10000000000) (-6201473763/10000000000) pt268.2 hd26.1 (by norm_num)) (imul_nx (-60703229/10000000000) (60703229/10000000000) pt268.1 hd26.2 (by norm_num)) (by norm_num))
  have hr26 : (-773943011/5000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-377419573/2500000000) := imul_px (-773943011/5000000000) (-377419573/2500000000) hp26 hc26 (by norm_num)
  have hi26 : (-1228151199/10000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (-594536573/5000000000) := imul_px (-1228151199/10000000000) (-594536573/5000000000) hp26 hs26 (by norm_num)
  have hS26 : (-33832161971/10000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (-32914683759/10000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (24320526499/10000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (6320372391/2500000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (199217/1048576) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (3228779/16777216) := rpow_mid 27 (by norm_num) rp76 rp77 h1 h2
  have hx27 : (4033531/1048576) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (4049925/1048576) := imul_nn (4033531/1048576) (4049925/1048576) hT hL27 (by norm_num)
  have hd27 := dtrig _ (3947/1024) (8197/1048576) (by norm_num) hx27
  have hc27 : (-3807907021/5000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-7513328353/10000000000) := cos_encl2 _ (3947/1024) (isub (-3807907021/5000000000) (-7513328353/10000000000) (imul_py (-7564686767/10000000000) (-1891113907/2500000000) pt269.1 hd27.1 (by norm_num)) (imul_nx (-2045091/400000000) (2045091/400000000) pt269.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27 : (-3299717213/5000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (-6480964213/10000000000) := sin_encl2 _ (3947/1024) (iadd (-3299717213/5000000000) (-6480964213/10000000000) (imul_py (-6540299239/10000000000) (-32700497/50000000) pt269.2 hd27.1 (by norm_num)) (imul_nx (-59135187/10000000000) (59135187/10000000000) pt269.1 hd27.2 (by norm_num)) (by norm_num))
  have hr27 : (-1465665129/10000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-1427443251/10000000000) := imul_px (-1465665129/10000000000) (-1427443251/10000000000) hp27 hc27 (by norm_num)
  have hi27 : (-1270062643/10000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (-153913289/1250000000) := imul_px (-1270062643/10000000000) (-153913289/1250000000) hp27 hs27 (by norm_num)
  have hS27 : (-352978271/100000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (-3434212701/1000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (1440653991/625000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (6012545813/2500000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (3129591/16777216) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (1585299/8388608) := rpow_mid 28 (by norm_num) rp79 rp80 h1 h2
  have hx28 : (4077931/1048576) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (4094613/1048576) := imul_nn (4077931/1048576) (4094613/1048576) hT hL28 (by norm_num)
  have hd28 := dtrig _ (7981/2048) (8341/1048576) (by norm_num) hx28
  have hc28 : (-7334644757/10000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-7225346497/10000000000) := cos_encl2 _ (7981/2048) (isub (-7334644757/10000000000) (-7225346497/10000000000) (imul_py (-7280110791/10000000000) (-7279880463/10000000000) pt270.1 hd28.1 (by norm_num)) (imul_nx (-27266983/5000000000) (27266983/5000000000) pt270.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28 : (-3456781997/5000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (-6797526393/10000000000) := sin_encl2 _ (7981/2048) (iadd (-3456781997/5000000000) (-6797526393/10000000000) (imul_py (-6855653643/10000000000) (-856929593/1250000000) pt270.2 hd28.1 (by norm_num)) (imul_nx (-57910351/10000000000) (57910351/10000000000) pt270.1 hd28.2 (by norm_num)) (by norm_num))
  have hr28 : (-346529633/2500000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-1347802839/10000000000) := imul_px (-346529633/2500000000) (-1347802839/10000000000) hp28 hc28 (by norm_num)
  have hi28 : (-326635423/2500000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (-79249879/625000000) := imul_px (-326635423/2500000000) (-79249879/625000000) hp28 hs28 (by norm_num)
  have hS28 : (-1146373301/312500000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (-35689929849/10000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (5435980541/2500000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (5695546297/2500000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (1537369/8388608) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (3115453/16777216) := rpow_mid 29 (by norm_num) rp82 rp83 h1 h2
  have hx29 : (2060413/524288) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (2068867/524288) := imul_nn (2060413/524288) (2068867/524288) hT hL29 (by norm_num)
  have hd29 := dtrig _ (8065/2048) (4227/524288) (by norm_num) hx29
  have hc29 : (-352525549/500000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-1733754419/2500000000) := cos_encl2 _ (8065/2048) (isub (-352525549/500000000) (-1733754419/2500000000) (imul_py (-3496438983/5000000000) (-699265069/1000000000) pt271.1 hd29.1 (by norm_num)) (imul_nx (-28816507/5000000000) (28816507/5000000000) pt271.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29 : (-7204781581/10000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (-1772947753/2500000000) := sin_encl2 _ (8065/2048) (iadd (-7204781581/10000000000) (-1772947753/2500000000) (imul_py (-3574201231/5000000000) (-7148170131/10000000000) pt271.2 hd29.1 (by norm_num)) (imul_nx (-56379119/10000000000) (56379119/10000000000) pt271.1 hd29.2 (by norm_num)) (by norm_num))
  have hr29 : (-654623973/5000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-15887143/125000000) := imul_px (-654623973/5000000000) (-15887143/125000000) hp29 hc29 (by norm_num)
  have hi29 : (-668947649/5000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (-32492577/250000000) := imul_px (-668947649/5000000000) (-32492577/250000000) hp29 hs29 (by norm_num)
  have hS29 : (-18996596789/5000000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (-36960901289/10000000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (10203013433/5000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (5370620527/2500000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (3022657/16777216) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (3063089/16777216) := rpow_mid 30 (by norm_num) rp85 rp86 h1 h2
  have hx30 : (4162673/1048576) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (4179855/1048576) := imul_nn (4162673/1048576) (4179855/1048576) hT hL30 (by norm_num)
  have hd30 := dtrig _ (8147/2048) (8591/1048576) (by norm_num) hx30
  have hc30 : (-1690486997/2500000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-1660024083/2500000000) := cos_encl2 _ (8147/2048) (isub (-1690486997/2500000000) (-1660024083/2500000000) (imul_py (-1340226923/2000000000) (-1340181941/2000000000) pt272.1 hd30.1 (by norm_num)) (imul_nx (-60813373/10000000000) (60813373/10000000000) pt272.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30 : (-7477489309/10000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-7367435177/10000000000) := sin_encl2 _ (8147/2048) (iadd (-7477489309/10000000000) (-7367435177/10000000000) (imul_py (-1484517361/2000000000) (-7422337681/10000000000) pt272.2 hd30.1 (by norm_num)) (imul_nx (-6862813/1250000000) (6862813/1250000000) pt272.1 hd30.2 (by norm_num)) (by norm_num))
  have hr30 : (-154319767/1250000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-23926179/200000000) := imul_px (-154319767/1250000000) (-23926179/200000000) hp30 hc30 (by norm_num)
  have hi30 : (-682598807/5000000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-663674757/5000000000) := imul_px (-682598807/5000000000) (-663674757/5000000000) hp30 hs30 (by norm_num)
  have hS30 : (-19613875857/5000000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-38157210239/10000000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (4760207313/2500000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (10077566297/5000000000) := SI_step 29 hI29 hi30 (by norm_num)
  have hL31 := logb31
  have hp31 : (743281/4194304) ≤ (((31:ℕ)):ℝ)^(-σ) ∧ (((31:ℕ)):ℝ)^(-σ) ≤ (3013279/16777216) := rpow_mid 31 (by norm_num) rp88 rp89 h1 h2
  have hx31 : (1050679/262144) ≤ t * Real.log (((31:ℕ)):ℝ) ∧ t * Real.log (((31:ℕ)):ℝ) ≤ (1054921/262144) := imul_nn (1050679/262144) (1054921/262144) hT hL31 (by norm_num)
  have hd31 := dtrig _ (8225/2048) (2121/262144) (by norm_num) hx31
  have hc31 : (-1295144821/2000000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ≤ (-6351360437/10000000000) := cos_encl2 _ (8225/2048) (isub (-1295144821/2000000000) (-6351360437/10000000000) (imul_py (-6413647237/10000000000) (-1282687461/2000000000) pt273.1 hd31.1 (by norm_num)) (imul_nx (-15519217/2500000000) (15519217/2500000000) pt273.2 hd31.2 (by norm_num)) (by norm_num))
  have hs31 : (-308970161/400000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ≤ (-1190659/1562500) := sin_encl2 _ (8225/2048) (iadd (-308970161/400000000) (-1190659/1562500) (imul_py (-7672361379/10000000000) (-3836055123/5000000000) pt273.2 hd31.1 (by norm_num)) (imul_nx (-25946323/5000000000) (25946323/5000000000) pt273.1 hd31.2 (by norm_num)) (by norm_num))
  have hr31 : (-1163075177/10000000000) ≤ rr 31 σ t ∧ rr 31 σ t ≤ (-225107457/2000000000) := imul_px (-1163075177/10000000000) (-225107457/2000000000) hp31 hc31 (by norm_num)
  have hi31 : (-1387317923/10000000000) ≤ ii 31 σ t ∧ ii 31 σ t ≤ (-675197/5000000) := imul_px (-1387317923/10000000000) (-675197/5000000) hp31 hs31 (by norm_num)
  have hS31 : (-40390826891/10000000000) ≤ SR 31 σ t ∧ SR 31 σ t ≤ (-9820686881/2500000000) := SR_step 30 hS30 hr31 (by norm_num)
  have hI31 : (17653511329/10000000000) ≤ SI 31 σ t ∧ SI 31 σ t ≤ (9402369297/5000000000) := SI_step 30 hI30 hi31 (by norm_num)
  have hL32 := logb32
  have hp32 : (2925937/16777216) ≤ (((32:ℕ)):ℝ)^(-σ) ∧ (((32:ℕ)):ℝ)^(-σ) ≤ (2965823/16777216) := rpow_mid 32 (by norm_num) rp91 rp92 h1 h2
  have hx32 : (4241527/1048576) ≤ t * Real.log (((32:ℕ)):ℝ) ∧ t * Real.log (((32:ℕ)):ℝ) ≤ (4258697/1048576) := imul_nn (4241527/1048576) (4258697/1048576) hT hL32 (by norm_num)
  have hd32 := dtrig _ (8301/2048) (8585/1048576) (by norm_num) hx32
  have hc32 : (-6189301229/10000000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ≤ (-6059654331/10000000000) := cos_encl2 _ (8301/2048) (isub (-6189301229/10000000000) (-6059654331/10000000000) (imul_py (-95696569/156250000) (-765546893/1250000000) pt274.1 hd32.1 (by norm_num)) (imul_nx (-64720813/10000000000) (64720813/10000000000) pt274.2 hd32.2 (by norm_num)) (by norm_num))
  have hs32 : (-3977587359/5000000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ≤ (-785462229/1000000000) := sin_encl2 _ (8301/2048) (iadd (-3977587359/5000000000) (-785462229/1000000000) (imul_py (-7905030977/10000000000) (-7904766031/10000000000) pt274.2 hd32.1 (by norm_num)) (imul_nx (-50143741/10000000000) (50143741/10000000000) pt274.1 hd32.2 (by norm_num)) (by norm_num))
  have hr32 : (-1094125029/10000000000) ≤ rr 32 σ t ∧ rr 32 σ t ≤ (-528400147/5000000000) := imul_px (-1094125029/10000000000) (-528400147/5000000000) hp32 hc32 (by norm_num)
  have hi32 : (-70314527/500000000) ≤ ii 32 σ t ∧ ii 32 σ t ≤ (-1369841693/10000000000) := imul_px (-70314527/500000000) (-1369841693/10000000000) hp32 hs32 (by norm_num)
  have hS32 : (-518561899/125000000) ≤ SR 32 σ t ∧ SR 32 σ t ≤ (-20169773909/5000000000) := SR_step 31 hS31 hr32 (by norm_num)
  have hI32 : (16247220789/10000000000) ≤ SI 32 σ t ∧ SI 32 σ t ≤ (17434896901/10000000000) := SI_step 31 hI31 hi32 (by norm_num)
  have hL33 := logb33
  have hp33 : (1440459/8388608) ≤ (((33:ℕ)):ℝ)^(-σ) ∧ (((33:ℕ)):ℝ)^(-σ) ≤ (2920541/16777216) := rpow_mid 33 (by norm_num) rp94 rp95 h1 h2
  have hx33 : (2139661/524288) ≤ t * Real.log (((33:ℕ)):ℝ) ∧ t * Real.log (((33:ℕ)):ℝ) ≤ (2148339/524288) := imul_nn (2139661/524288) (2148339/524288) hT hL33 (by norm_num)
  have hd33 := dtrig _ (8375/2048) (4339/524288) (by norm_num) hx33
  have hc33 : (-5902224217/10000000000) ≤ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ≤ (-288380191/500000000) := cos_encl2 _ (8375/2048) (isub (-5902224217/10000000000) (-288380191/500000000) (imul_py (-1458753483/2500000000) (-1166962821/2000000000) pt275.1 hd33.1 (by norm_num)) (imul_nx (-13442057/2000000000) (13442057/2000000000) pt275.2 hd33.2 (by norm_num)) (by norm_num))
  have hs33 : (-816941187/1000000000) ≤ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ≤ (-8072552769/10000000000) := sin_encl2 _ (8375/2048) (iadd (-816941187/1000000000) (-8072552769/10000000000) (imul_py (-4060560689/5000000000) (-8120843261/10000000000) pt275.2 hd33.1 (by norm_num)) (imul_nx (-12072623/2500000000) (12072623/2500000000) pt275.1 hd33.2 (by norm_num)) (by norm_num))
  have hr33 : (-51372313/500000000) ≤ rr 33 σ t ∧ rr 33 σ t ≤ (-990390399/10000000000) := imul_px (-51372313/500000000) (-990390399/10000000000) hp33 hc33 (by norm_num)
  have hi33 : (-711056659/5000000000) ≤ ii 33 σ t ∧ ii 33 σ t ≤ (-138618723/1000000000) := imul_px (-711056659/5000000000) (-138618723/1000000000) hp33 hs33 (by norm_num)
  have hS33 : (-2125619909/500000000) ≤ SR 33 σ t ∧ SR 33 σ t ≤ (-41329938217/10000000000) := SR_step 32 hS32 hr33 (by norm_num)
  have hI33 : (14825107471/10000000000) ≤ SI 33 σ t ∧ SI 33 σ t ≤ (16048709671/10000000000) := SI_step 32 hI32 hi33 (by norm_num)
  have hL34 := logb34
  have hp34 : (177369/1048576) ≤ (((34:ℕ)):ℝ)^(-σ) ∧ (((34:ℕ)):ℝ)^(-σ) ≤ (2877271/16777216) := rpow_mid 34 (by norm_num) rp97 rp98 h1 h2
  have hx34 : (539439/131072) ≤ t * Real.log (((34:ℕ)):ℝ) ∧ t * Real.log (((34:ℕ)):ℝ) ≤ (541649/131072) := imul_nn (539439/131072) (541649/131072) hT hL34 (by norm_num)
  have hd34 := dtrig _ (4223/1024) (1105/131072) (by norm_num) hx34
  have hc34 : (-56201503/100000000) ≤ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ≤ (-273984767/500000000) := cos_encl2 _ (4223/1024) (isub (-56201503/100000000) (-273984767/500000000) (imul_py (-1110004287/2000000000) (-1109964841/2000000000) pt276.1 hd34.1 (by norm_num)) (imul_nx (-14025773/2000000000) (14025773/2000000000) pt276.2 hd34.2 (by norm_num)) (by norm_num))
  have hs34 : (-4182639261/5000000000) ≤ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ≤ (-516962763/625000000) := sin_encl2 _ (4223/1024) (iadd (-4182639261/5000000000) (-516962763/625000000) (imul_py (-8318489171/10000000000) (-8318193559/10000000000) pt276.2 hd34.1 (by norm_num)) (imul_nx (-46789351/10000000000) (46789351/10000000000) pt276.1 hd34.2 (by norm_num)) (by norm_num))
  have hr34 : (-12048107/125000000) ≤ rr 34 σ t ∧ rr 34 σ t ≤ (-926902849/10000000000) := imul_px (-12048107/125000000) (-926902849/10000000000) hp34 hc34 (by norm_num)
  have hi34 : (-57385381/400000000) ≤ ii 34 σ t ∧ ii 34 σ t ≤ (-1399126713/10000000000) := imul_px (-57385381/400000000) (-1399126713/10000000000) hp34 hs34 (by norm_num)
  have hS34 : (-2173812337/500000000) ≤ SR 34 σ t ∧ SR 34 σ t ≤ (-21128420533/5000000000) := SR_step 33 hS33 hr34 (by norm_num)
  have hI34 : (6695236473/5000000000) ≤ SI 34 σ t ∧ SI 34 σ t ≤ (7324791479/5000000000) := SI_step 33 hI33 hi34 (by norm_num)
  have hL35 := logb35
  have hp35 : (174797/1048576) ≤ (((35:ℕ)):ℝ)^(-σ) ∧ (((35:ℕ)):ℝ)^(-σ) ≤ (1417935/8388608) := rpow_mid 35 (by norm_num) rp100 rp101 h1 h2
  have hx35 : (543917/131072) ≤ t * Real.log (((35:ℕ)):ℝ) ∧ t * Real.log (((35:ℕ)):ℝ) ≤ (546131/131072) := imul_nn (543917/131072) (546131/131072) hT hL35 (by norm_num)
  have hd35 := dtrig _ (2129/512) (1107/131072) (by norm_num) hx35
  have hc35 : (-5334328427/10000000000) ≤ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ≤ (-5190507559/10000000000) := cos_encl2 _ (2129/512) (isub (-5334328427/10000000000) (-5190507559/10000000000) (imul_py (-2631255919/5000000000) (-1315581037/2500000000) pt277.1 hd35.1 (by norm_num)) (imul_nx (-71816589/10000000000) (71816589/10000000000) pt277.2 hd35.2 (by norm_num)) (by norm_num))
  have hs35 : (-8547737473/10000000000) ≤ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ≤ (-8458542587/10000000000) := sin_encl2 _ (2129/512) (iadd (-8547737473/10000000000) (-8458542587/10000000000) (imul_py (-8503291667/10000000000) (-8502988393/10000000000) pt277.2 hd35.1 (by norm_num)) (imul_nx (-22222903/5000000000) (22222903/5000000000) pt277.1 hd35.2 (by norm_num)) (by norm_num))
  have hr35 : (-901666997/10000000000) ≤ rr 35 σ t ∧ rr 35 σ t ≤ (-173050909/2000000000) := imul_px (-901666997/10000000000) (-173050909/2000000000) hp35 hc35 (by norm_num)
  have hi35 : (-722416409/5000000000) ≤ ii 35 σ t ∧ ii 35 σ t ≤ (-705017027/5000000000) := imul_px (-722416409/5000000000) (-705017027/5000000000) hp35 hs35 (by norm_num)
  have hS35 : (-44377913737/10000000000) ≤ SR 35 σ t ∧ SR 35 σ t ≤ (-43122095611/10000000000) := SR_step 34 hS34 hr35 (by norm_num)
  have hI35 : (186650627/156250000) ≤ SI 35 σ t ∧ SI 35 σ t ≤ (1654943613/1250000000) := SI_step 34 hI34 hi35 (by norm_num)
  have hL36 := logb36
  have hp36 : (2757331/16777216) ≤ (((36:ℕ)):ℝ)^(-σ) ∧ (((36:ℕ)):ℝ)^(-σ) ≤ (2796205/16777216) := rpow_mid 36 (by norm_num) rp103 rp104 h1 h2
  have hx36 : (4385563/1048576) ≤ t * Real.log (((36:ℕ)):ℝ) ∧ t * Real.log (((36:ℕ)):ℝ) ≤ (4403429/1048576) := imul_nn (4385563/1048576) (4403429/1048576) hT hL36 (by norm_num)
  have hd36 := dtrig _ (8583/2048) (8933/1048576) (by norm_num) hx36
  have hc36 : (-5055430387/10000000000) ≤ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ≤ (-122687807/250000000) := cos_encl2 _ (8583/2048) (isub (-5055430387/10000000000) (-122687807/250000000) (imul_py (-124539043/250000000) (-4981380947/10000000000) pt278.1 hd36.1 (by norm_num)) (imul_nx (-73868667/10000000000) (73868667/10000000000) pt278.2 hd36.2 (by norm_num)) (by norm_num))
  have hs36 : (-8713312031/10000000000) ≤ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ≤ (-862811981/1000000000) := sin_encl2 _ (8583/2048) (iadd (-8713312031/10000000000) (-862811981/1000000000) (imul_py (-4335436623/5000000000) (-1734111719/2000000000) pt278.2 hd36.1 (by norm_num)) (imul_nx (-8487757/2000000000) (8487757/2000000000) pt278.1 hd36.2 (by norm_num)) (by norm_num))
  have hr36 : (-168514487/2000000000) ≤ rr 36 σ t ∧ rr 36 σ t ≤ (-806548341/10000000000) := imul_px (-168514487/2000000000) (-806548341/10000000000) hp36 hc36 (by norm_num)
  have hi36 : (-363054971/2500000000) ≤ ii 36 σ t ∧ ii 36 σ t ≤ (-709014601/5000000000) := imul_px (-363054971/2500000000) (-709014601/5000000000) hp36 hs36 (by norm_num)
  have hS36 : (-11305121543/2500000000) ≤ SR 36 σ t ∧ SR 36 σ t ≤ (-2745540247/625000000) := SR_step 35 hS35 hr36 (by norm_num)
  have hI36 : (2623355061/2500000000) ≤ SI 36 σ t ∧ SI 36 σ t ≤ (5910759851/5000000000) := SI_step 35 hI35 hi36 (by norm_num)
  have hL37 := logb37
  have hp37 : (679881/4194304) ≤ (((37:ℕ)):ℝ)^(-σ) ∧ (((37:ℕ)):ℝ)^(-σ) ≤ (172385/1048576) := rpow_mid 37 (by norm_num) rp106 rp107 h1 h2
  have hx37 : (4419347/1048576) ≤ t * Real.log (((37:ℕ)):ℝ) ∧ t * Real.log (((37:ℕ)):ℝ) ≤ (4437229/1048576) := imul_nn (4419347/1048576) (4437229/1048576) hT hL37 (by norm_num)
  have hd37 := dtrig _ (8649/2048) (8941/1048576) (by norm_num) hx37
  have hc37 : (-4774856141/10000000000) ≤ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ≤ (-578019393/1250000000) := cos_encl2 _ (8649/2048) (isub (-4774856141/10000000000) (-578019393/1250000000) (imul_py (-2349795533/5000000000) (-4699420219/10000000000) pt279.1 hd37.1 (by norm_num)) (imul_nx (-3010603/400000000) (3010603/400000000) pt279.2 hd37.2 (by norm_num)) (by norm_num))
  have hs37 : (-8866954369/10000000000) ≤ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ≤ (-2196622129/2500000000) := sin_encl2 _ (8649/2048) (iadd (-8866954369/10000000000) (-2196622129/2500000000) (imul_py (-4413440943/5000000000) (-8826560999/10000000000) pt279.2 hd37.1 (by norm_num)) (imul_nx (-40072483/10000000000) (40072483/10000000000) pt279.1 hd37.2 (by norm_num)) (by norm_num))
  have hr37 : (-784982277/10000000000) ≤ rr 37 σ t ∧ rr 37 σ t ≤ (-749558263/10000000000) := imul_px (-784982277/10000000000) (-749558263/10000000000) hp37 hc37 (by norm_num)
  have hi37 : (-182214967/1250000000) ≤ ii 37 σ t ∧ ii 37 σ t ≤ (-89016059/625000000) := imul_px (-182214967/1250000000) (-89016059/625000000) hp37 hs37 (by norm_num)
  have hS37 : (-46005468449/10000000000) ≤ SR 37 σ t ∧ SR 37 σ t ≤ (-8935640443/2000000000) := SR_step 36 hS36 hr37 (by norm_num)
  have hI37 : (2258925127/2500000000) ≤ SI 37 σ t ∧ SI 37 σ t ≤ (5198631379/5000000000) := SI_step 36 hI36 hi37 (by norm_num)
  have hL38 := logb38
  have hp38 : (1341611/8388608) ≤ (((38:ℕ)):ℝ)^(-σ) ∧ (((38:ℕ)):ℝ)^(-σ) ≤ (1360813/8388608) := rpow_mid 38 (by norm_num) rp109 rp110 h1 h2
  have hx38 : (2225993/524288) ≤ t * Real.log (((38:ℕ)):ℝ) ∧ t * Real.log (((38:ℕ)):ℝ) ≤ (2235063/524288) := imul_nn (2225993/524288) (2235063/524288) hT hL38 (by norm_num)
  have hd38 := dtrig _ (8713/2048) (4535/524288) (by norm_num) hx38
  have hc38 : (-4499085207/10000000000) ≤ Real.cos (t * Real.log (((38:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((38:ℕ)):ℝ)) ≤ (-2171876057/5000000000) := cos_encl2 _ (8713/2048) (isub (-4499085207/10000000000) (-2171876057/5000000000) (imul_py (-884300273/2000000000) (-1105333989/2500000000) pt280.1 hd38.1 (by norm_num)) (imul_nx (-38791921/5000000000) (38791921/5000000000) pt280.2 hd38.2 (by norm_num)) (by norm_num))
  have hs38 : (-2251913943/2500000000) ≤ Real.sin (t * Real.log (((38:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((38:ℕ)):ℝ)) ≤ (-8930829791/10000000000) := sin_encl2 _ (8713/2048) (iadd (-2251913943/2500000000) (-8930829791/10000000000) (imul_py (-4484705277/5000000000) (-8969075009/10000000000) pt280.2 hd38.1 (by norm_num)) (imul_nx (-19122609/5000000000) (19122609/5000000000) pt280.1 hd38.2 (by norm_num)) (by norm_num))
  have hr38 : (-729848581/10000000000) ≤ rr 38 σ t ∧ rr 38 σ t ≤ (-694707109/10000000000) := imul_px (-729848581/10000000000) (-694707109/10000000000) hp38 hc38 (by norm_num)
  have hi38 : (-146123589/1000000000) ≤ ii 38 σ t ∧ ii 38 σ t ≤ (-1428329883/10000000000) := imul_px (-146123589/1000000000) (-1428329883/10000000000) hp38 hs38 (by norm_num)
  have hS38 : (-4673531703/1000000000) ≤ SR 38 σ t ∧ SR 38 σ t ≤ (-11343227331/2500000000) := SR_step 37 hS37 hr38 (by norm_num)
  have hI38 : (3787232309/5000000000) ≤ SI 38 σ t ∧ SI 38 σ t ≤ (71751463/80000000) := SI_step 37 hI37 hi38 (by norm_num)
  have hL39 := logb39
  have hp39 : (1324165/8388608) ≤ (((39:ℕ)):ℝ)^(-σ) ∧ (((39:ℕ)):ℝ)^(-σ) ≤ (2686507/16777216) := rpow_mid 39 (by norm_num) rp112 rp113 h1 h2
  have hx39 : (4483777/1048576) ≤ t * Real.log (((39:ℕ)):ℝ) ∧ t * Real.log (((39:ℕ)):ℝ) ≤ (4501823/1048576) := imul_nn (4483777/1048576) (4501823/1048576) hT hL39 (by norm_num)
  have hd39 := dtrig _ (8775/2048) (9023/1048576) (by norm_num) hx39
  have hc39 : (-169051203/400000000) ≤ Real.cos (t * Real.log (((39:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((39:ℕ)):ℝ)) ≤ (-4069530339/10000000000) := cos_encl2 _ (8775/2048) (isub (-169051203/400000000) (-4069530339/10000000000) (imul_py (-4147981993/10000000000) (-4147828421/10000000000) pt281.1 hd39.1 (by norm_num)) (imul_nx (-39149041/5000000000) (39149041/5000000000) pt281.2 hd39.2 (by norm_num)) (by norm_num))
  have hs39 : (-228370693/250000000) ≤ Real.sin (t * Real.log (((39:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((39:ℕ)):ℝ)) ≤ (-9063104043/10000000000) := sin_encl2 _ (8775/2048) (iadd (-228370693/250000000) (-9063104043/10000000000) (imul_py (-9099134321/10000000000) (-4549398721/5000000000) pt281.2 hd39.1 (by norm_num)) (imul_nx (-35693399/10000000000) (35693399/10000000000) pt281.1 hd39.2 (by norm_num)) (by norm_num))
  have hr39 : (-27069881/400000000) ≤ rr 39 σ t ∧ rr 39 σ t ≤ (-80298329/1250000000) := imul_px (-27069881/400000000) (-80298329/1250000000) hp39 hc39 (by norm_num)
  have hi39 : (-182843049/1250000000) ≤ ii 39 σ t ∧ ii 39 σ t ≤ (-1430636067/10000000000) := imul_px (-182843049/1250000000) (-1430636067/10000000000) hp39 hs39 (by norm_num)
  have hS39 : (-9482412811/2000000000) ≤ SR 39 σ t ∧ SR 39 σ t ≤ (-11503823989/2500000000) := SR_step 38 hS38 hr39 (by norm_num)
  have hI39 : (3055860113/5000000000) ≤ SI 39 σ t ∧ SI 39 σ t ≤ (942287101/1250000000) := SI_step 38 hI38 hi39 (by norm_num)
  have hL40 := logb40
  have hp40 : (1307379/8388608) ≤ (((40:ℕ)):ℝ)^(-σ) ∧ (((40:ℕ)):ℝ)^(-σ) ≤ (2652713/16777216) := rpow_mid 40 (by norm_num) rp115 rp116 h1 h2
  have hx40 : (4514763/1048576) ≤ t * Real.log (((40:ℕ)):ℝ) ∧ t * Real.log (((40:ℕ)):ℝ) ≤ (4533301/1048576) := imul_nn (4514763/1048576) (4533301/1048576) hT hL40 (by norm_num)
  have hd40 := dtrig _ (2209/512) (9269/1048576) (by norm_num) hx40
  have hc40 : (-791330433/2000000000) ≤ Real.cos (t * Real.log (((40:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((40:ℕ)):ℝ)) ≤ (-3793522653/10000000000) := cos_encl2 _ (2209/512) (isub (-791330433/2000000000) (-3793522653/10000000000) (imul_py (-387516311/1000000000) (-968752927/2500000000) pt282.1 hd40.1 (by norm_num)) (imul_nx (-16297811/2000000000) (16297811/2000000000) pt282.2 hd40.2 (by norm_num)) (by norm_num))
  have hs40 : (-9252883391/10000000000) ≤ Real.sin (t * Real.log (((40:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((40:ℕ)):ℝ)) ≤ (-1148001673/1250000000) := sin_encl2 _ (2209/512) (iadd (-9252883391/10000000000) (-1148001673/1250000000) (imul_py (-9218628471/10000000000) (-576141769/625000000) pt282.2 hd40.1 (by norm_num)) (imul_nx (-856373/250000000) (856373/250000000) pt282.1 hd40.2 (by norm_num)) (by norm_num))
  have hr40 : (-156400541/2500000000) ≤ rr 40 σ t ∧ rr 40 σ t ≤ (-591227037/10000000000) := imul_px (-156400541/2500000000) (-591227037/10000000000) hp40 hc40 (by norm_num)
  have hi40 : (-731505277/5000000000) ≤ ii 40 σ t ∧ ii 40 σ t ≤ (-715672149/5000000000) := imul_px (-731505277/5000000000) (-715672149/5000000000) hp40 hs40 (by norm_num)
  have hS40 : (-48037666219/10000000000) ≤ SR 40 σ t ∧ SR 40 σ t ≤ (-46606522993/10000000000) := SR_step 39 hS39 hr40 (by norm_num)
  have hI40 : (581088709/1250000000) ≤ SI 40 σ t ∧ SI 40 σ t ≤ (610695251/1000000000) := SI_step 39 hI39 hi40 (by norm_num)
  have hL41 := logb41
  have hp41 : (322803/2097152) ≤ (((41:ℕ)):ℝ)^(-σ) ∧ (((41:ℕ)):ℝ)^(-σ) ≤ (2620163/16777216) := rpow_mid 41 (by norm_num) rp118 rp119 h1 h2
  have hx41 : (568123/131072) ≤ t * Real.log (((41:ℕ)):ℝ) ∧ t * Real.log (((41:ℕ)):ℝ) ≤ (570437/131072) := imul_nn (568123/131072) (570437/131072) hT hL41 (by norm_num)
  have hd41 := dtrig _ (8895/2048) (1157/131072) (by norm_num) hx41
  have hc41 : (-3690342481/10000000000) ≤ Real.cos (t * Real.log (((41:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((41:ℕ)):ℝ)) ≤ (-1762774641/5000000000) := cos_encl2 _ (8895/2048) (isub (-3690342481/10000000000) (-1762774641/5000000000) (imul_py (-1804008083/5000000000) (-3607875597/10000000000) pt283.1 hd41.1 (by norm_num)) (imul_nx (-16465263/2000000000) (16465263/2000000000) pt283.2 hd41.2 (by norm_num)) (by norm_num))
  have hs41 : (-9358274577/10000000000) ≤ Real.sin (t * Real.log (((41:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((41:ℕ)):ℝ)) ≤ (-929421379/1000000000) := sin_encl2 _ (8895/2048) (iadd (-9358274577/10000000000) (-929421379/1000000000) (imul_py (-4663212931/5000000000) (-1865212501/2000000000) pt283.2 hd41.1 (by norm_num)) (imul_nx (-6369743/2000000000) (6369743/2000000000) pt283.1 hd41.2 (by norm_num)) (by norm_num))
  have hr41 : (-288167561/5000000000) ≤ rr 41 σ t ∧ rr 41 σ t ≤ (-542668287/10000000000) := imul_px (-288167561/5000000000) (-542668287/10000000000) hp41 hc41 (by norm_num)
  have hi41 : (-1461518097/10000000000) ≤ ii 41 σ t ∧ ii 41 σ t ≤ (-715303443/5000000000) := imul_px (-1461518097/10000000000) (-715303443/5000000000) hp41 hs41 (by norm_num)
  have hS41 : (-48614001341/10000000000) ≤ SR 41 σ t ∧ SR 41 σ t ≤ (-589364891/125000000) := SR_step 40 hS40 hr41 (by norm_num)
  have hI41 : (127487663/400000000) ≤ SI 41 σ t ∧ SI 41 σ t ≤ (584543203/1250000000) := SI_step 40 hI40 hi41 (by norm_num)
  have hL42 := logb42
  have hp42 : (318907/2097152) ≤ (((42:ℕ)):ℝ)^(-σ) ∧ (((42:ℕ)):ℝ)^(-σ) ≤ (2588783/16777216) := rpow_mid 42 (by norm_num) rp121 rp122 h1 h2
  have hx42 : (4573999/1048576) ≤ t * Real.log (((42:ℕ)):ℝ) ∧ t * Real.log (((42:ℕ)):ℝ) ≤ (4592849/1048576) := imul_nn (4573999/1048576) (4592849/1048576) hT hL42 (by norm_num)
  have hd42 := dtrig _ (1119/256) (9425/1048576) (by norm_num) hx42
  have hc42 : (-3431778447/10000000000) ≤ Real.cos (t * Real.log (((42:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((42:ℕ)):ℝ)) ≤ (-3262244277/10000000000) := cos_encl2 _ (1119/256) (isub (-3431778447/10000000000) (-3262244277/10000000000) (imul_py (-1673539483/5000000000) (-1673471879/5000000000) pt284.1 hd42.1 (by norm_num)) (imul_nx (-84699481/10000000000) (84699481/10000000000) pt284.2 hd42.2 (by norm_num)) (by norm_num))
  have hs42 : (-9453304143/10000000000) ≤ Real.sin (t * Real.log (((42:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((42:ℕ)):ℝ)) ≤ (-4696376923/5000000000) := sin_encl2 _ (1119/256) (iadd (-9453304143/10000000000) (-4696376923/5000000000) (imul_py (-9423219323/10000000000) (-4711419333/5000000000) pt284.2 hd42.1 (by norm_num)) (imul_nx (-1504241/500000000) (1504241/500000000) pt284.1 hd42.2 (by norm_num)) (by norm_num))
  have hr42 : (-132383849/2500000000) ≤ rr 42 σ t ∧ rr 42 σ t ≤ (-248039373/5000000000) := imul_px (-132383849/2500000000) (-248039373/5000000000) hp42 hc42 (by norm_num)
  have hi42 : (-182334729/1250000000) ≤ ii 42 σ t ∧ ii 42 σ t ≤ (-44635161/312500000) := imul_px (-182334729/1250000000) (-44635161/312500000) hp42 hs42 (by norm_num)
  have hS42 : (-49143536737/10000000000) ≤ SR 42 σ t ∧ SR 42 σ t ≤ (-23822635013/5000000000) := SR_step 41 hS41 hr42 (by norm_num)
  have hI42 : (1728513743/10000000000) ≤ SI 42 σ t ∧ SI 42 σ t ≤ (406002559/1250000000) := SI_step 41 hI41 hi42 (by norm_num)
  have hL43 := logb43
  have hp43 : (78787/524288) ≤ (((43:ℕ)):ℝ)^(-σ) ∧ (((43:ℕ)):ℝ)^(-σ) ≤ (319813/2097152) := rpow_mid 43 (by norm_num) rp124 rp125 h1 h2
  have hx43 : (4603275/1048576) ≤ t * Real.log (((43:ℕ)):ℝ) ∧ t * Real.log (((43:ℕ)):ℝ) ≤ (4621941/1048576) := imul_nn (4603275/1048576) (4621941/1048576) hT hL43 (by norm_num)
  have hd43 := dtrig _ (9009/2048) (9333/1048576) (by norm_num) hx43
  have hc43 : (-3168218477/10000000000) ≤ Real.cos (t * Real.log (((43:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((43:ℕ)):ℝ)) ≤ (-1499378903/5000000000) := cos_encl2 _ (9009/2048) (isub (-3168218477/10000000000) (-1499378903/5000000000) (imul_py (-3083549213/10000000000) (-308342707/1000000000) pt285.1 hd43.1 (by norm_num)) (imul_nx (-5291829/625000000) (5291829/625000000) pt285.2 hd43.2 (by norm_num)) (by norm_num))
  have hs43 : (-9540159391/10000000000) ≤ Real.sin (t * Real.log (((43:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((43:ℕ)):ℝ)) ≤ (-4742445723/5000000000) := sin_encl2 _ (9009/2048) (iadd (-9540159391/10000000000) (-4742445723/5000000000) (imul_py (-4756356911/5000000000) (-1902467403/2000000000) pt285.2 hd43.1 (by norm_num)) (imul_nx (-27445569/10000000000) (27445569/10000000000) pt285.1 hd43.2 (by norm_num)) (by norm_num))
  have hr43 : (-48314927/1000000000) ≤ rr 43 σ t ∧ rr 43 σ t ≤ (-704119/15625000) := imul_px (-48314927/1000000000) (-704119/15625000) hp43 hc43 (by norm_num)
  have hi43 : (-363715529/2500000000) ≤ ii 43 σ t ∧ ii 43 σ t ≤ (-1425335201/10000000000) := imul_px (-363715529/2500000000) (-1425335201/10000000000) hp43 hs43 (by norm_num)
  have hS43 : (-49626686007/10000000000) ≤ SR 43 σ t ∧ SR 43 σ t ≤ (-24047953093/5000000000) := SR_step 42 hS42 hr43 (by norm_num)
  have hI43 : (273651627/10000000000) ≤ SI 43 σ t ∧ SI 43 σ t ≤ (1822685271/10000000000) := SI_step 42 hI42 hi43 (by norm_num)
  have hL44 := logb44
  have hp44 : (2492145/16777216) ≤ (((44:ℕ)):ℝ)^(-σ) ∧ (((44:ℕ)):ℝ)^(-σ) ≤ (2529263/16777216) := rpow_mid 44 (by norm_num) rp127 rp128 h1 h2
  have hx44 : (1157853/262144) ≤ t * Real.log (((44:ℕ)):ℝ) ∧ t * Real.log (((44:ℕ)):ℝ) ≤ (1162531/262144) := imul_nn (1157853/262144) (1162531/262144) hT hL44 (by norm_num)
  have hd44 := dtrig _ (1133/256) (2339/262144) (by norm_num) hx44
  have hc44 : (-364073219/1250000000) ≤ Real.cos (t * Real.log (((44:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((44:ℕ)):ℝ)) ≤ (-685325251/2500000000) := cos_encl2 _ (1133/256) (isub (-364073219/1250000000) (-685325251/2500000000) (imul_py (-565399929/2000000000) (-2826887111/10000000000) pt286.1 hd44.1 (by norm_num)) (imul_nx (-85586107/10000000000) (85586107/10000000000) pt286.2 hd44.2 (by norm_num)) (by norm_num))
  have hs44 : (-1923461599/2000000000) ≤ Real.sin (t * Real.log (((44:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((44:ℕ)):ℝ)) ≤ (-382659117/400000000) := sin_encl2 _ (1133/256) (iadd (-1923461599/2000000000) (-382659117/400000000) (imul_py (-9592083873/10000000000) (-9591702047/10000000000) pt286.2 hd44.1 (by norm_num)) (imul_nx (-12612061/5000000000) (12612061/5000000000) pt286.1 hd44.2 (by norm_num)) (by norm_num))
  have hr44 : (-219544631/5000000000) ≤ rr 44 σ t ∧ rr 44 σ t ≤ (-407202219/10000000000) := imul_px (-219544631/5000000000) (-407202219/10000000000) hp44 hc44 (by norm_num)
  have hi44 : (-1449865179/10000000000) ≤ ii 44 σ t ∧ ii 44 σ t ≤ (-1421037323/10000000000) := imul_px (-1449865179/10000000000) (-1421037323/10000000000) hp44 hs44 (by norm_num)
  have hS44 : (-50065775269/10000000000) ≤ SR 44 σ t ∧ SR 44 σ t ≤ (-9700621681/2000000000) := SR_step 43 hS43 hr44 (by norm_num)
  have hI44 : (-73513347/625000000) ≤ SI 44 σ t ∧ SI 44 σ t ≤ (100411987/2500000000) := SI_step 43 hI43 hi44 (by norm_num)
  have hL45 := logb45
  have hp45 : (2464083/16777216) ≤ (((45:ℕ)):ℝ)^(-σ) ∧ (((45:ℕ)):ℝ)^(-σ) ≤ (1250501/8388608) := rpow_mid 45 (by norm_num) rp130 rp131 h1 h2
  have hx45 : (1164729/262144) ≤ t * Real.log (((45:ℕ)):ℝ) ∧ t * Real.log (((45:ℕ)):ℝ) ≤ (1169479/262144) := imul_nn (1164729/262144) (1169479/262144) hT hL45 (by norm_num)
  have hd45 := dtrig _ (4559/1024) (2375/262144) (by norm_num) hx45
  have hc45 : (-1330339223/5000000000) ≤ Real.cos (t * Real.log (((45:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((45:ℕ)):ℝ)) ≤ (-2485476003/10000000000) := cos_encl2 _ (4559/1024) (isub (-1330339223/5000000000) (-2485476003/10000000000) (imul_py (-2573130027/10000000000) (-1286512211/5000000000) pt287.1 hd45.1 (by norm_num)) (imul_nx (-87548419/10000000000) (87548419/10000000000) pt287.2 hd45.2 (by norm_num)) (by norm_num))
  have hs45 : (-968659343/1000000000) ≤ Real.sin (t * Real.log (((45:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((45:ℕ)):ℝ)) ≤ (-2409893051/2500000000) := sin_encl2 _ (4559/1024) (iadd (-968659343/1000000000) (-2409893051/2500000000) (imul_py (-9663281113/10000000000) (-9662884521/10000000000) pt287.2 hd45.1 (by norm_num)) (imul_nx (-23312317/10000000000) (23312317/10000000000) pt287.1 hd45.2 (by norm_num)) (by norm_num))
  have hr45 : (-396630891/10000000000) ≤ rr 45 σ t ∧ rr 45 σ t ≤ (-91260957/2500000000) := imul_px (-396630891/10000000000) (-91260957/2500000000) hp45 hc45 (by norm_num)
  have hi45 : (-721996711/5000000000) ≤ ii 45 σ t ∧ ii 45 σ t ≤ (-1415771603/10000000000) := imul_px (-721996711/5000000000) (-1415771603/10000000000) hp45 hs45 (by norm_num)
  have hS45 : (-630780077/125000000) ≤ SR 45 σ t ∧ SR 45 σ t ≤ (-48868152233/10000000000) := SR_step 44 hS44 hr45 (by norm_num)
  have hI45 : (-1310103487/5000000000) ≤ SI 45 σ t ∧ SI 45 σ t ≤ (-202824731/2000000000) := SI_step 44 hI44 hi45 (by norm_num)
  have hL46 := logb46
  have hp46 : (2436943/16777216) ≤ (((46:ℕ)):ℝ)^(-σ) ∧ (((46:ℕ)):ℝ)^(-σ) ≤ (618417/4194304) := rpow_mid 46 (by norm_num) rp133 rp134 h1 h2
  have hx46 : (4685445/1048576) ≤ t * Real.log (((46:ℕ)):ℝ) ∧ t * Real.log (((46:ℕ)):ℝ) ≤ (4704635/1048576) := imul_nn (4685445/1048576) (4704635/1048576) hT hL46 (by norm_num)
  have hd46 := dtrig _ (4585/1024) (9595/1048576) (by norm_num) hx46
  have hc46 : (-241596343/1000000000) ≤ Real.cos (t * Real.log (((46:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((46:ℕ)):ℝ)) ≤ (-1118939833/5000000000) := cos_encl2 _ (4585/1024) (isub (-241596343/1000000000) (-1118939833/5000000000) (imul_py (-2326970259/10000000000) (-2326872837/10000000000) pt288.1 hd46.1 (by norm_num)) (imul_nx (-88993171/10000000000) (88993171/10000000000) pt288.2 hd46.2 (by norm_num)) (by norm_num))
  have hs46 : (-4873392857/5000000000) ≤ Real.sin (t * Real.log (((46:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((46:ℕ)):ℝ)) ≤ (-4851896319/5000000000) := sin_encl2 _ (4585/1024) (iadd (-4873392857/5000000000) (-4851896319/5000000000) (imul_py (-243137319/250000000) (-1215635699/1250000000) pt288.2 hd46.1 (by norm_num)) (imul_nx (-10646477/5000000000) (10646477/5000000000) pt288.1 hd46.2 (by norm_num)) (by norm_num))
  have hr46 : (-44526841/1250000000) ≤ rr 46 σ t ∧ rr 46 σ t ≤ (-325059007/10000000000) := imul_px (-44526841/1250000000) (-325059007/10000000000) hp46 hc46 (by norm_num)
  have hi46 : (-718543289/5000000000) ≤ ii 46 σ t ∧ ii 46 σ t ≤ (-704753087/5000000000) := imul_px (-718543289/5000000000) (-704753087/5000000000) hp46 hs46 (by norm_num)
  have hS46 : (-6352327611/1250000000) ≤ SR 46 σ t ∧ SR 46 σ t ≤ (-1229830281/250000000) := SR_step 45 hS45 hr46 (by norm_num)
  have hI46 : (-253580847/625000000) ≤ SI 46 σ t ∧ SI 46 σ t ≤ (-2423629829/10000000000) := SI_step 45 hI45 hi46 (by norm_num)
  have hL47 := logb47
  have hp47 : (602669/4194304) ≤ (((47:ℕ)):ℝ)^(-σ) ∧ (((47:ℕ)):ℝ)^(-σ) ≤ (2447211/16777216) := rpow_mid 47 (by norm_num) rp136 rp137 h1 h2
  have hx47 : (4712137/1048576) ≤ t * Real.log (((47:ℕ)):ℝ) ∧ t * Real.log (((47:ℕ)):ℝ) ≤ (4731191/1048576) := imul_nn (4712137/1048576) (4731191/1048576) hT hL47 (by norm_num)
  have hd47 := dtrig _ (4611/1024) (9527/1048576) (by norm_num) hx47
  have hc47 : (-2168181157/10000000000) ≤ Real.cos (t * Real.log (((47:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((47:ℕ)):ℝ)) ≤ (-1990353843/10000000000) := cos_encl2 _ (4611/1024) (isub (-2168181157/10000000000) (-1990353843/10000000000) (imul_py (-519827603/2500000000) (-519806147/2500000000) pt289.1 hd47.1 (by norm_num)) (imul_nx (-17774149/2000000000) (17774149/2000000000) pt289.2 hd47.2 (by norm_num)) (by norm_num))
  have hs47 : (-9800326773/10000000000) ≤ Real.sin (t * Real.log (((47:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((47:ℕ)):ℝ)) ≤ (-9762139251/10000000000) := sin_encl2 _ (4611/1024) (iadd (-9800326773/10000000000) (-9762139251/10000000000) (imul_py (-78251479/80000000) (-9781031149/10000000000) pt289.2 hd47.1 (by norm_num)) (imul_nx (-9445949/5000000000) (9445949/5000000000) pt289.1 hd47.2 (by norm_num)) (by norm_num))
  have hr47 : (-158131027/5000000000) ≤ rr 47 σ t ∧ rr 47 σ t ≤ (-285988941/10000000000) := imul_px (-158131027/5000000000) (-285988941/10000000000) hp47 hc47 (by norm_num)
  have hi47 : (-71476303/500000000) ≤ ii 47 σ t ∧ ii 47 σ t ≤ (-1402697253/10000000000) := imul_px (-71476303/500000000) (-1402697253/10000000000) hp47 hs47 (by norm_num)
  have hS47 : (-25567441471/5000000000) ≤ SR 47 σ t ∧ SR 47 σ t ≤ (-49479200181/10000000000) := SR_step 46 hS46 hr47 (by norm_num)
  have hI47 : (-1371704903/2500000000) ≤ SI 47 σ t ∧ SI 47 σ t ≤ (-1913163541/5000000000) := SI_step 46 hI46 hi47 (by norm_num)
  have hL48 := logb48
  have hp48 : (2385237/16777216) ≤ (((48:ℕ)):ℝ)^(-σ) ∧ (((48:ℕ)):ℝ)^(-σ) ≤ (2421585/16777216) := rpow_mid 48 (by norm_num) rp139 rp140 h1 h2
  have hx48 : (1184399/262144) ≤ t * Real.log (((48:ℕ)):ℝ) ∧ t * Real.log (((48:ℕ)):ℝ) ≤ (1189233/262144) := imul_nn (1184399/262144) (1189233/262144) hT hL48 (by norm_num)
  have hd48 := dtrig _ (1159/256) (2417/262144) (by norm_num) hx48
  have hc48 : (-1930537087/10000000000) ≤ Real.cos (t * Real.log (((48:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((48:ℕ)):ℝ)) ≤ (-874602273/5000000000) := cos_encl2 _ (1159/256) (isub (-1930537087/10000000000) (-874602273/5000000000) (imul_py (-11499437/62500000) (-1839831713/10000000000) pt290.1 hd48.1 (by norm_num)) (imul_nx (-90627167/10000000000) (90627167/10000000000) pt290.2 hd48.2 (by norm_num)) (by norm_num))
  have hs48 : (-4923121747/5000000000) ≤ Real.sin (t * Real.log (((48:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((48:ℕ)):ℝ)) ≤ (-4905948651/5000000000) := sin_encl2 _ (1159/256) (iadd (-4923121747/5000000000) (-4905948651/5000000000) (imul_py (-9829279297/10000000000) (-9828861499/10000000000) pt290.2 hd48.1 (by norm_num)) (imul_nx (-16964197/10000000000) (16964197/10000000000) pt290.1 hd48.2 (by norm_num)) (by norm_num))
  have hr48 : (-27864931/1000000000) ≤ rr 48 σ t ∧ rr 48 σ t ≤ (-62171629/2500000000) := imul_px (-27864931/1000000000) (-62171629/2500000000) hp48 hc48 (by norm_num)
  have hi48 : (-56847371/400000000) ≤ ii 48 σ t ∧ ii 48 σ t ≤ (-1394969253/10000000000) := imul_px (-56847371/400000000) (-1394969253/10000000000) hp48 hs48 (by norm_num)
  have hS48 : (-12853383063/2500000000) ≤ SR 48 σ t ∧ SR 48 σ t ≤ (-49727886697/10000000000) := SR_step 47 hS47 hr48 (by norm_num)
  have hI48 : (-6908003887/10000000000) ≤ SI 48 σ t ∧ SI 48 σ t ≤ (-1044259267/2000000000) := SI_step 47 hI47 hi48 (by norm_num)
  have hL49 := logb49
  have hp49 : (1180291/8388608) ≤ (((49:ℕ)):ℝ)^(-σ) ∧ (((49:ℕ)):ℝ)^(-σ) ≤ (599187/4194304) := rpow_mid 49 (by norm_num) rp142 rp143 h1 h2
  have hx49 : (4763139/1048576) ≤ t * Real.log (((49:ℕ)):ℝ) ∧ t * Real.log (((49:ℕ)):ℝ) ≤ (4782589/1048576) := imul_nn (4763139/1048576) (4782589/1048576) hT hL49 (by norm_num)
  have hd49 := dtrig _ (4661/1024) (9725/1048576) (by norm_num) hx49
  have hc49 : (-169096369/1000000000) ≤ Real.cos (t * Real.log (((49:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((49:ℕ)):ℝ)) ≤ (-1507793141/10000000000) := cos_encl2 _ (4661/1024) (isub (-169096369/1000000000) (-1507793141/10000000000) (imul_py (-159941281/1000000000) (-1599344021/10000000000) pt291.1 hd49.1 (by norm_num)) (imul_nx (-572193/62500000) (572193/62500000) pt291.2 hd49.2 (by norm_num)) (by norm_num))
  have hs49 : (-988609903/1000000000) ≤ Real.sin (t * Real.log (((49:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((49:ℕ)):ℝ)) ≤ (-9856007031/10000000000) := sin_encl2 _ (4661/1024) (iadd (-988609903/1000000000) (-9856007031/10000000000) (imul_py (-9871265303/10000000000) (-4935420379/5000000000) pt291.2 hd49.1 (by norm_num)) (imul_nx (-14833727/10000000000) (14833727/10000000000) pt291.1 hd49.2 (by norm_num)) (by norm_num))
  have hr49 : (-24156653/1000000000) ≤ rr 49 σ t ∧ rr 49 σ t ≤ (-42429797/2000000000) := imul_px (-24156653/1000000000) (-42429797/2000000000) hp49 hc49 (by norm_num)
  have hi49 : (-706150773/5000000000) ≤ ii 49 σ t ∧ ii 49 σ t ≤ (-1386756467/10000000000) := imul_px (-706150773/5000000000) (-1386756467/10000000000) hp49 hs49 (by norm_num)
  have hS49 : (-25827549391/5000000000) ≤ SR 49 σ t ∧ SR 49 σ t ≤ (-24970017841/5000000000) := SR_step 48 hS48 hr49 (by norm_num)
  have hI49 : (-8320305433/10000000000) ≤ SI 49 σ t ∧ SI 49 σ t ≤ (-3304026401/5000000000) := SI_step 48 hI48 hi49 (by norm_num)
  have hL50 := logb50
  have hp50 : (73021/524288) ≤ (((50:ℕ)):ℝ)^(-σ) ∧ (((50:ℕ)):ℝ)^(-σ) ≤ (2372659/16777216) := rpow_mid 50 (by norm_num) rp145 rp146 h1 h2
  have hx50 : (2393893/524288) ≤ t * Real.log (((50:ℕ)):ℝ) ∧ t * Real.log (((50:ℕ)):ℝ) ≤ (2403547/524288) := imul_nn (2393893/524288) (2403547/524288) hT hL50 (by norm_num)
  have hd50 := dtrig _ (4685/1024) (4827/524288) (by norm_num) hx50
  have hc50 : (-729419781/5000000000) ≤ Real.cos (t * Real.log (((50:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((50:ℕ)):ℝ)) ≤ (-1276376351/10000000000) := cos_encl2 _ (4685/1024) (isub (-729419781/5000000000) (-1276376351/10000000000) (imul_py (-1367636939/10000000000) (-683789487/5000000000) pt292.1 hd50.1 (by norm_num)) (imul_nx (-91202623/10000000000) (91202623/10000000000) pt292.2 hd50.2 (by norm_num)) (by norm_num))
  have hs50 : (-9918628531/10000000000) ≤ Real.sin (t * Real.log (((50:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((50:ℕ)):ℝ)) ≤ (-1978605129/2000000000) := sin_encl2 _ (4685/1024) (iadd (-9918628531/10000000000) (-1978605129/2000000000) (imul_py (-9906037009/10000000000) (-9905617167/10000000000) pt292.2 hd50.1 (by norm_num)) (imul_nx (-6295761/5000000000) (6295761/5000000000) pt292.1 hd50.2 (by norm_num)) (by norm_num))
  have hr50 : (-8252451/400000000) ≤ rr 50 σ t ∧ rr 50 σ t ≤ (-44442309/2500000000) := imul_px (-8252451/400000000) (-44442309/2500000000) hp50 hc50 (by norm_num)
  have hi50 : (-701353647/5000000000) ≤ ii 50 σ t ∧ ii 50 σ t ≤ (-137786603/1000000000) := imul_px (-701353647/5000000000) (-137786603/1000000000) hp50 hs50 (by norm_num)
  have hS50 : (-51861410057/10000000000) ≤ SR 50 σ t ∧ SR 50 σ t ≤ (-25058902459/5000000000) := SR_step 49 hS49 hr50 (by norm_num)
  have hI50 : (-9723012727/10000000000) ≤ SI 50 σ t ∧ SI 50 σ t ≤ (-499119927/625000000) := SI_step 49 hI49 hi50 (by norm_num)
  have hL51 := logb51
  have hp51 : (2313471/16777216) ≤ (((51:ℕ)):ℝ)^(-σ) ∧ (((51:ℕ)):ℝ)^(-σ) ≤ (2349283/16777216) := rpow_mid 51 (by norm_num) rp148 rp149 h1 h2
  have hx51 : (4812101/1048576) ≤ t * Real.log (((51:ℕ)):ℝ) ∧ t * Real.log (((51:ℕ)):ℝ) ≤ (4831931/1048576) := imul_nn (4812101/1048576) (4831931/1048576) hT hL51 (by norm_num)
  have hd51 := dtrig _ (4709/1024) (9915/1048576) (by norm_num) hx51
  have hc51 : (-1229055501/10000000000) ≤ Real.cos (t * Real.log (((51:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((51:ℕ)):ℝ)) ≤ (-520556713/5000000000) := cos_encl2 _ (4709/1024) (isub (-1229055501/10000000000) (-520556713/5000000000) (imul_py (-1135109837/10000000000) (-113505909/1000000000) pt293.1 hd51.1 (by norm_num)) (imul_nx (-1467901/156250000) (1467901/156250000) pt293.2 hd51.2 (by norm_num)) (by norm_num))
  have hs51 : (-2486525163/2500000000) ≤ Real.sin (t * Real.log (((51:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((51:ℕ)):ℝ)) ≤ (-155065469/156250000) := sin_encl2 _ (4709/1024) (iadd (-2486525163/2500000000) (-155065469/156250000) (imul_py (-1987073483/2000000000) (-9934923253/10000000000) pt293.2 hd51.1 (by norm_num)) (imul_nx (-10733237/10000000000) (10733237/10000000000) pt293.1 hd51.2 (by norm_num)) (by norm_num))
  have hr51 : (-43025601/2500000000) ≤ rr 51 σ t ∧ rr 51 σ t ≤ (-8972681/625000000) := imul_px (-43025601/2500000000) (-8972681/625000000) hp51 hc51 (by norm_num)
  have hi51 : (-34818359/250000000) ≤ ii 51 σ t ∧ ii 51 σ t ≤ (-684241229/5000000000) := imul_px (-34818359/250000000) (-684241229/5000000000) hp51 hs51 (by norm_num)
  have hS51 : (-52033512461/10000000000) ≤ SR 51 σ t ∧ SR 51 σ t ≤ (-25130683907/5000000000) := SR_step 50 hS50 hr51 (by norm_num)
  have hI51 : (-11115747087/10000000000) ≤ SI 51 σ t ∧ SI 51 σ t ≤ (-935440129/1000000000) := SI_step 50 hI50 hi51 (by norm_num)
  have hL52 := logb52
  have hp52 : (2290945/16777216) ≤ (((52:ℕ)):ℝ)^(-σ) ∧ (((52:ℕ)):ℝ)^(-σ) ≤ (290823/2097152) := rpow_mid 52 (by norm_num) rp151 rp152 h1 h2
  have hx52 : (4835847/1048576) ≤ t * Real.log (((52:ℕ)):ℝ) ∧ t * Real.log (((52:ℕ)):ℝ) ≤ (4855289/1048576) := imul_nn (4835847/1048576) (4855289/1048576) hT hL52 (by norm_num)
  have hd52 := dtrig _ (1183/256) (9721/1048576) (by norm_num) hx52
  have hc52 : (-1004005219/10000000000) ≤ Real.cos (t * Real.log (((52:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((52:ℕ)):ℝ)) ≤ (-204831209/2500000000) := cos_encl2 _ (1183/256) (isub (-1004005219/10000000000) (-204831209/2500000000) (imul_py (-911684617/10000000000) (-455822719/5000000000) pt294.1 hd52.1 (by norm_num)) (imul_nx (-46160301/5000000000) (46160301/5000000000) pt294.2 hd52.2 (by norm_num)) (by norm_num))
  have hs52 : (-9966806769/10000000000) ≤ Real.sin (t * Real.log (((52:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((52:ℕ)):ℝ)) ≤ (-9949474979/10000000000) := sin_encl2 _ (1183/256) (iadd (-9966806769/10000000000) (-9949474979/10000000000) (imul_py (-9958354843/10000000000) (-1991585381/2000000000) pt294.2 hd52.1 (by norm_num)) (imul_nx (-4225963/5000000000) (4225963/5000000000) pt294.1 hd52.2 (by norm_num)) (by norm_num))
  have hr52 : (-69615319/5000000000) ≤ rr 52 σ t ∧ rr 52 σ t ≤ (-22375919/2000000000) := imul_px (-69615319/5000000000) (-22375919/2000000000) hp52 hc52 (by norm_num)
  have hi52 : (-1382149051/10000000000) ≤ ii 52 σ t ∧ ii 52 σ t ≤ (-339652597/2500000000) := imul_px (-1382149051/10000000000) (-339652597/2500000000) hp52 hs52 (by norm_num)
  have hS52 : (-52172743099/10000000000) ≤ SR 52 σ t ∧ SR 52 σ t ≤ (-50373247409/10000000000) := SR_step 51 hS51 hr52 (by norm_num)
  have hI52 : (-6248948069/5000000000) ≤ SI 52 σ t ∧ SI 52 σ t ≤ (-5356505839/5000000000) := SI_step 51 hI51 hi52 (by norm_num)
  have hL53 := logb53
  have hp53 : (567265/4194304) ≤ (((53:ℕ)):ℝ)^(-σ) ∧ (((53:ℕ)):ℝ)^(-σ) ≤ (1152265/8388608) := rpow_mid 53 (by norm_num) rp154 rp155 h1 h2
  have hx53 : (4859179/1048576) ≤ t * Real.log (((53:ℕ)):ℝ) ∧ t * Real.log (((53:ℕ)):ℝ) ≤ (4879061/1048576) := imul_nn (4859179/1048576) (4879061/1048576) hT hL53 (by norm_num)
  have hd53 := dtrig _ (4755/1024) (9941/1048576) (by norm_num) hx53
  have hc53 : (-782379731/10000000000) ≤ Real.cos (t * Real.log (((53:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((53:ℕ)):ℝ)) ≤ (-296594157/5000000000) := cos_encl2 _ (4755/1024) (isub (-782379731/10000000000) (-296594157/5000000000) (imul_py (-343899739/5000000000) (-687768567/10000000000) pt295.1 hd53.1 (by norm_num)) (imul_nx (-94580253/10000000000) (94580253/10000000000) pt295.2 hd53.2 (by norm_num)) (by norm_num))
  have hs53 : (-9982839221/10000000000) ≤ Real.sin (t * Real.log (((53:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((53:ℕ)):ℝ)) ≤ (-9969349553/10000000000) := sin_encl2 _ (4755/1024) (iadd (-9982839221/10000000000) (-9969349553/10000000000) (imul_py (-4988159277/5000000000) (-498793511/500000000) pt295.2 hd53.1 (by norm_num)) (imul_nx (-6520667/10000000000) (6520667/10000000000) pt295.1 hd53.2 (by norm_num)) (by norm_num))
  have hr53 : (-53734111/5000000000) ≤ rr 53 σ t ∧ rr 53 σ t ≤ (-20056663/2500000000) := imul_px (-53734111/5000000000) (-20056663/2500000000) hp53 hc53 (by norm_num)
  have hi53 : (-171406213/1250000000) ≤ ii 53 σ t ∧ ii 53 σ t ≤ (-674159893/5000000000) := imul_px (-171406213/1250000000) (-674159893/5000000000) hp53 hs53 (by norm_num)
  have hS53 : (-52280211321/10000000000) ≤ SR 53 σ t ∧ SR 53 σ t ≤ (-50453474061/10000000000) := SR_step 52 hS52 hr53 (by norm_num)
  have hI53 : (-6934572921/5000000000) ≤ SI 53 σ t ∧ SI 53 σ t ≤ (-1507666433/1250000000) := SI_step 52 hI52 hi53 (by norm_num)
  have e1 := imul_nx (25029653147/10000000000) (26140105661/10000000000) hM hS53 (by norm_num)
  have e2 := imul_px (-4063226321/2500000000) (-7038917659/5000000000) hT hI53 (by norm_num)
  have e3 := icmul (-2847907883/5000000000) (-1063003139/2500000000) (((53:ℕ)):ℝ) (by positivity) hr53 (by norm_num)
  have hPR : (3080932097/10000000000) ≤ PRe 53 σ t ∧ PRe 53 σ t ≤ (7810257787/10000000000) := iadd (3080932097/10000000000) (7810257787/10000000000) (iadd (8776747863/10000000000) (12062270343/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-30632936321/5000000000) (-11777732851/2000000000) hT hS53 (by norm_num)
  have f2 := imul_nx (1196710231/2000000000) (6934572921/10000000000) hM hI53 (by norm_num)
  have f3 := icmul (-9084529289/1250000000) (-35730474329/5000000000) (((53:ℕ)):ℝ) (by positivity) hi53 (by norm_num)
  have hPI : (652100619/2000000000) ≤ PIm 53 σ t ∧ PIm 53 σ t ≤ (3902009451/5000000000) := isub (652100619/2000000000) (3902009451/5000000000) (isub (-68200445563/10000000000) (-6487221541/1000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3080932097/10000000000)^2 ≤ PRe 53 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (652100619/2000000000)^2 ≤ PIm 53 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 53 σ t (1/2) (129/256) (75/64) (1152265/8388608) (3080932097/10000000000) (652100619/2000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp53.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx3 (σ t : ℝ) (h1 : (129/256) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (747/640) ≤ t) (h4 : t ≤ (75/64)) : ZC σ t := by
  refine ⟨46, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (747/640) ≤ t ∧ t ≤ (75/64) := ⟨h3, h4⟩
  have hM : (-127/256) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1478901/2097152) := rpow_mid 2 (by norm_num) rp156 rp157 h1 h2
  have hx2 : (212025/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (212935/262144) := imul_nn (212025/262144) (212935/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (415/512) (455/262144) (by norm_num) hx2
  have hc2 : (6878434069/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3451800129/5000000000) := cos_encl2 _ (415/512) (isub (6878434069/10000000000) (3451800129/5000000000) (imul_nn (6891011973/10000000000) (3445511177/5000000000) pt244.1 hd2.1 (by norm_num)) (imul_px (-786119/625000000) (786119/625000000) pt244.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3617334889/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1451720403/2000000000) := sin_encl2 _ (415/512) (iadd (3617334889/5000000000) (1451720403/2000000000) (imul_nn (3623315219/5000000000) (1449328271/2000000000) pt244.2 hd2.1 (by norm_num)) (imul_px (-598033/500000000) (598033/500000000) pt244.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2418759519/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (121709601/250000000) := imul_nn (2418759519/5000000000) (121709601/250000000) hp2 hc2 (by norm_num)
  have hi2 : (63600691/125000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2559364743/5000000000) := imul_nn (63600691/125000000) (2559364743/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (7418759519/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (371709601/250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (63600691/125000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2559364743/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9644853/16777216) := rpow_mid 3 (by norm_num) rp158 rp159 h1 h2
  have hx3 : (1344169/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1349975/1048576) := imul_nn (1344169/1048576) (1349975/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2631/2048) (2903/1048576) (by norm_num) hx3
  have hc3 : (2795830731/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2848960733/10000000000) := cos_encl2 _ (2631/2048) (isub (2795830731/10000000000) (2848960733/10000000000) (imul_nn (2822390323/10000000000) (2822401141/10000000000) pt245.1 hd3.1 (by norm_num)) (imul_px (-3319949/1250000000) (3319949/1250000000) pt245.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (2396396831/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9601251821/10000000000) := sin_encl2 _ (2631/2048) (iadd (2396396831/2500000000) (9601251821/10000000000) (imul_nn (9593401189/10000000000) (2398359489/2500000000) pt245.2 hd3.1 (by norm_num)) (imul_px (-1562773/2000000000) (1562773/2000000000) pt245.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (200047283/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (818902477/5000000000) := imul_nn (200047283/1250000000) (818902477/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (43895549/80000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1724859/3125000) := imul_nn (43895549/80000000) (1724859/3125000) hp3 hs3 (by norm_num)
  have hS3 : (8218948651/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8253094497/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2114999781/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (5319139143/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8343307/16777216) := rpow_mid 4 (by norm_num) rp160 rp161 h1 h2
  have hx4 : (1696201/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1703479/1048576) := imul_nn (1696201/1048576) (1703479/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (415/256) (3639/1048576) (by norm_num) hx4
  have hc4 : (-268711253/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-468098837/10000000000) := cos_encl2 _ (415/256) (isub (-268711253/5000000000) (-468098837/10000000000) (imul_py (-251381093/5000000000) (-502759157/10000000000) pt246.1 hd4.1 (by norm_num)) (imul_px (-216627/62500000) (216627/62500000) pt246.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (2496387143/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (998909831/1000000000) := sin_encl2 _ (415/256) (iadd (2496387143/2500000000) (998909831/1000000000) (imul_nn (9987293369/10000000000) (9987353513/10000000000) pt246.2 hd4.1 (by norm_num)) (imul_nx (-1744797/10000000000) (1744797/10000000000) pt246.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-66815033/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-28941023/1250000000) := imul_px (-66815033/2500000000) (-28941023/1250000000) hp4 hc4 (by norm_num)
  have hi4 : (4938990981/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1241894273/2500000000) := imul_nn (4938990981/10000000000) (1241894273/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (1617063717/1000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1627466081/1000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (7756994943/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7802927689/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7455979/16777216) := rpow_mid 5 (by norm_num) rp162 rp163 h1 h2
  have hx5 : (984883/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (988877/524288) := imul_nn (984883/524288) (988877/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3855/2048) (1997/524288) (by norm_num) hx5
  have hc5 : (-3101389781/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-3028854837/10000000000) := cos_encl2 _ (3855/2048) (isub (-3101389781/10000000000) (-3028854837/10000000000) (imul_py (-3065133427/10000000000) (-3065111191/10000000000) pt247.1 hd5.1 (by norm_num)) (imul_px (-18128177/5000000000) (18128177/5000000000) pt247.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (190138391/200000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9530338637/10000000000) := sin_encl2 _ (3855/2048) (iadd (190138391/200000000) (9530338637/10000000000) (imul_nn (1189824321/1250000000) (9518663619/10000000000) pt247.2 hd5.1 (by norm_num)) (imul_nx (-5837509/5000000000) (5837509/5000000000) pt247.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-172286459/1250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1337619639/10000000000) := imul_px (-172286459/1250000000) (-1337619639/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (4198498437/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4235387131/10000000000) := imul_nn (4198498437/10000000000) (4235387131/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (7396172749/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (14937041171/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (19712488323/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19841242509/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6801501/16777216) := rpow_mid 6 (by norm_num) rp164 rp165 h1 h2
  have hx6 : (2192907/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2202101/1048576) := imul_nn (2192907/1048576) (2202101/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1073/512) (4597/1048576) (by norm_num) hx6
  have hc6 : (-5049261731/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-994667433/2000000000) := cos_encl2 _ (1073/512) (isub (-5049261731/10000000000) (-994667433/2000000000) (imul_py (-626415441/1250000000) (-626409421/1250000000) pt248.1 hd6.1 (by norm_num)) (imul_px (-37938203/10000000000) (37938203/10000000000) pt248.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (8631653509/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4337838183/5000000000) := sin_encl2 _ (1073/512) (iadd (8631653509/10000000000) (4337838183/5000000000) (imul_nn (2163405839/2500000000) (8653706519/10000000000) pt248.2 hd6.1 (by norm_num)) (imul_nx (-21969847/10000000000) (21969847/10000000000) pt248.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-2046976013/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-400426479/2000000000) := imul_px (-2046976013/10000000000) (-400426479/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (694974523/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1758564159/5000000000) := imul_nn (694974523/2000000000) (1758564159/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (2549073897/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1616863597/1250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (11593680469/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (23358370827/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (786647/2097152) := rpow_mid 7 (by norm_num) rp166 rp167 h1 h2
  have hx7 : (2381569/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2391295/1048576) := imul_nn (2381569/1048576) (2391295/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4661/2048) (4863/1048576) (by norm_num) hx7
  have hc7 : (-1629071531/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-6445578593/10000000000) := cos_encl2 _ (4661/2048) (isub (-1629071531/2500000000) (-6445578593/10000000000) (imul_py (-810120901/1250000000) (-6480897509/10000000000) pt249.1 hd7.1 (by norm_num)) (imul_px (-8829729/2500000000) (8829729/2500000000) pt249.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (1896360387/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (7645637249/10000000000) := sin_encl2 _ (4661/2048) (iadd (1896360387/2500000000) (7645637249/10000000000) (imul_nn (475968653/625000000) (7615580349/10000000000) pt249.2 hd7.1 (by norm_num)) (imul_nx (-300569/100000000) (300569/100000000) pt249.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-2444275347/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-149965177/625000000) := imul_px (-2444275347/10000000000) (-149965177/625000000) hp7 hc7 (by norm_num)
  have hi7 : (2823770293/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (14339489/50000000) := imul_nn (2823770293/10000000000) (14339489/50000000) hp7 hs7 (by norm_num)
  have hS7 : (5150547069/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1316933243/1250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (26011131231/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (26226268627/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2941829/8388608) := rpow_mid 8 (by norm_num) rp168 rp169 h1 h2
  have hx8 : (636249/262144) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (638887/262144) := imul_nn (636249/262144) (638887/262144) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4981/2048) (1319/262144) (by norm_num) hx8
  have hc8 : (-3809945127/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1888559999/2500000000) := cos_encl2 _ (4981/2048) (isub (-3809945127/5000000000) (-1888559999/2500000000) (imul_py (-3793556573/5000000000) (-474188569/625000000) pt250.1 hd8.1 (by norm_num)) (imul_px (-8194277/2500000000) (8194277/2500000000) pt250.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3238006183/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (102381957/156250000) := sin_encl2 _ (4981/2048) (iadd (3238006183/5000000000) (102381957/156250000) (imul_nn (814273447/1250000000) (3257135019/5000000000) pt250.2 hd8.1 (by norm_num)) (imul_nx (-3817521/1000000000) (3817521/1000000000) pt250.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2672244803/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-525557429/2000000000) := imul_px (-2672244803/10000000000) (-525557429/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (90108771/400000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2297898943/10000000000) := imul_nn (90108771/400000000) (2297898943/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (1525769867/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (7907678799/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (14131925253/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2852416757/1000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2772307/8388608) := rpow_mid 9 (by norm_num) rp170 rp171 h1 h2
  have hx9 : (2689149/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2700163/1048576) := imul_nn (2689149/1048576) (2700163/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5263/2048) (5507/1048576) (by norm_num) hx9
  have hc9 : (-8437872551/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4190459287/5000000000) := cos_encl2 _ (5263/2048) (isub (-8437872551/10000000000) (-4190459287/5000000000) (imul_py (-8409453551/10000000000) (-4204668787/5000000000) pt251.1 hd9.1 (by norm_num)) (imul_px (-28419/10000000) (28419/10000000) pt251.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (1073392081/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (5455365991/10000000000) := sin_encl2 _ (5263/2048) (iadd (1073392081/2000000000) (5455365991/10000000000) (imul_nn (1352781471/2500000000) (10568751/19531250) pt251.2 hd9.1 (by norm_num)) (imul_nx (-44165479/10000000000) (44165479/10000000000) pt251.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2788588183/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1373046241/5000000000) := imul_px (-2788588183/10000000000) (-1373046241/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (351707739/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (360583051/2000000000) := imul_nn (351707739/2000000000) (360583051/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (151258161/312500000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (5161586317/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (30022389201/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (1213083313/400000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5257919/16777216) := rpow_mid 10 (by norm_num) rp172 rp173 h1 h2
  have hx10 : (2817943/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2829417/1048576) := imul_nn (2817943/1048576) (2829417/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5515/2048) (5737/1048576) (by norm_num) hx10
  have hc10 : (-9033759399/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8986154621/10000000000) := cos_encl2 _ (5515/2048) (isub (-9033759399/10000000000) (-8986154621/10000000000) (imul_py (-4505012219/5000000000) (-4504944791/5000000000) pt252.1 hd10.1 (by norm_num)) (imul_px (-23734961/10000000000) (23734961/10000000000) pt252.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (428877927/1000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (175497441/400000000) := sin_encl2 _ (5515/2048) (iadd (428877927/1000000000) (175497441/400000000) (imul_nn (2169037591/5000000000) (4338140113/10000000000) pt252.2 hd10.1 (by norm_num)) (imul_nx (-6161989/1250000000) (6161989/1250000000) pt252.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2831147623/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-558201683/2000000000) := imul_px (-2831147623/10000000000) (-558201683/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (1332051309/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1375006631/10000000000) := imul_nn (1332051309/10000000000) (1375006631/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2009113529/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1185288951/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (3135444051/1000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1981380591/625000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5011363/16777216) := rpow_mid 11 (by norm_num) rp174 rp175 h1 h2
  have hx11 : (1467149/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1473267/524288) := imul_nn (1467149/524288) (1473267/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5743/2048) (3059/524288) (by norm_num) hx11
  have hc11 : (-4727760653/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-9416732433/10000000000) := cos_encl2 _ (5743/2048) (isub (-4727760653/5000000000) (-9416732433/10000000000) (imul_py (-4718103589/5000000000) (-9436046561/10000000000) pt253.1 hd11.1 (by norm_num)) (imul_px (-1207133/625000000) (1207133/625000000) pt253.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (3255173459/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (3365342407/10000000000) := sin_encl2 _ (5743/2048) (iadd (3255173459/10000000000) (3365342407/10000000000) (imul_nn (2586117/7812500) (1655143053/5000000000) pt253.2 hd11.1 (by norm_num)) (imul_nx (-55056301/10000000000) (55056301/10000000000) pt253.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2824369051/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2786555817/10000000000) := imul_px (-2824369051/10000000000) (-2786555817/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (481627921/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1005229499/10000000000) := imul_nn (481627921/5000000000) (1005229499/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (-407627761/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (-83195583/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1009928011/312500000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (6541463791/2000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (149887/524288) := rpow_mid 12 (by norm_num) rp176 rp177 h1 h2
  have hx12 : (3041239/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (3053609/1048576) := imul_nn (3041239/1048576) (3053609/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (93/32) (6185/1048576) (by norm_num) hx12
  have hc12 : (-243452471/250000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-971042199/1000000000) := cos_encl2 _ (93/32) (isub (-243452471/250000000) (-971042199/1000000000) (imul_py (-4862172499/5000000000) (-1215521979/1250000000) pt254.1 hd12.1 (by norm_num)) (imul_px (-6876921/5000000000) (6876921/5000000000) pt254.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (284295337/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (2389120887/10000000000) := sin_encl2 _ (93/32) (iadd (284295337/1250000000) (2389120887/10000000000) (imul_nn (2331721509/10000000000) (1165881037/5000000000) pt254.2 hd12.1 (by norm_num)) (imul_nx (-57358813/10000000000) (57358813/10000000000) pt254.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2783993571/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1374630953/5000000000) := imul_px (-2783993571/10000000000) (-1374630953/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (643928629/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (683018041/10000000000) := imul_nn (643928629/10000000000) (683018041/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-3599249093/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-3165239821/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (32961624981/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (8347584249/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (575847/2097152) := rpow_mid 13 (by norm_num) rp178 rp179 h1 h2
  have hx13 : (1569601/524288) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1576127/524288) := imul_nn (1569601/524288) (1576127/524288) hT hL13 (by norm_num)
  have hd13 := dtrig _ (3) (3263/524288) (by norm_num) hx13
  have hc13 : (-9908707823/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9890950377/10000000000) := cos_encl2 _ (3) (isub (-9908707823/10000000000) (-9890950377/10000000000) (imul_py (-9899924967/10000000000) (-9899733233/10000000000) pt255.1 hd13.1 (by norm_num)) (imul_px (-1097857/1250000000) (1097857/1250000000) pt255.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (1349558797/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (1472814033/10000000000) := sin_encl2 _ (3) (iadd (1349558797/10000000000) (1472814033/10000000000) (imul_nn (1411172749/10000000000) (1411200081/10000000000) pt255.2 hd13.1 (by norm_num)) (imul_nx (-481359/78125000) (481359/78125000) pt255.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-1360392493/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-672207647/2500000000) := imul_px (-1360392493/5000000000) (-672207647/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (366874247/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (202206503/5000000000) := imul_nn (366874247/10000000000) (202206503/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-6320034079/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-5854070409/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (8332124807/2500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (16897375001/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1109479/4194304) := rpow_mid 14 (by norm_num) rp180 rp181 h1 h2
  have hx14 : (1614915/524288) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1621437/524288) := imul_nn (1614915/524288) (1621437/524288) hT hL14 (by norm_num)
  have hd14 := dtrig _ (6321/2048) (3261/524288) (by norm_num) hx14
  have hc14 : (-1997643301/2000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-4990582117/5000000000) := cos_encl2 _ (6321/2048) (isub (-1997643301/2000000000) (-4990582117/5000000000) (imul_py (-499239347/500000000) (-9984593799/10000000000) pt256.1 hd14.1 (by norm_num)) (imul_px (-685913/2000000000) (685913/2000000000) pt256.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (24463713/500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (613492959/10000000000) := sin_encl2 _ (6321/2048) (iadd (24463713/500000000) (613492959/10000000000) (imul_nn (137844569/2500000000) (551388943/10000000000) pt256.2 hd14.1 (by norm_num)) (imul_nx (-3881501/625000000) (3881501/625000000) pt256.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-2642087093/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-2613140693/10000000000) := imul_px (-2642087093/10000000000) (-2613140693/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (5123821/400000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (2535647/156250000) := imul_nn (5123821/400000000) (2535647/156250000) hp14 hs14 (by norm_num)
  have hS14 : (-2240530293/2500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-4233605551/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (33456594753/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (3395703141/1000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4241171/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4286279/16777216) := rpow_mid 15 (by norm_num) rp182 rp183 h1 h2
  have hx15 : (3314011/1048576) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (3327653/1048576) := imul_nn (3314011/1048576) (3327653/1048576) hT hL15 (by norm_num)
  have hd15 := dtrig _ (3243/1024) (6821/1048576) (by norm_num) hx15
  have hc15 : (-4999213279/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-9994910917/10000000000) := cos_encl2 _ (3243/1024) (isub (-4999213279/5000000000) (-9994910917/10000000000) (imul_py (-2499193623/2500000000) (-9996562983/10000000000) pt257.1 hd15.1 (by norm_num)) (imul_nx (-826033/5000000000) (826033/5000000000) pt257.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (-159498587/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-188933511/10000000000) := sin_encl2 _ (3243/1024) (iadd (-159498587/5000000000) (-188933511/10000000000) (imul_py (-25396803/1000000000) (-50792531/2000000000) pt257.2 hd15.1 (by norm_num)) (imul_nx (-8128643/1250000000) (8128643/1250000000) pt257.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-1277209693/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-2526648421/10000000000) := imul_px (-1277209693/5000000000) (-2526648421/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-509363/62500000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-47761161/10000000000) := imul_px (-509363/62500000) (-47761161/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (-5758270279/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-10993859523/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (33375096673/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (33909270249/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (2052213/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2074563/8388608) := rpow_mid 16 (by norm_num) rp184 rp185 h1 h2
  have hx16 : (3393329/1048576) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3407055/1048576) := imul_nn (3393329/1048576) (3407055/1048576) hT hL16 (by norm_num)
  have hd16 := dtrig _ (6641/2048) (6863/1048576) (by norm_num) hx16
  have hc16 : (-1244444899/1250000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-4971068349/5000000000) := cos_encl2 _ (6641/2048) (isub (-1244444899/1250000000) (-4971068349/5000000000) (imul_py (-4974477247/5000000000) (-2487185349/2500000000) pt258.1 hd16.1 (by norm_num)) (imul_nx (-3302349/5000000000) (3302349/5000000000) pt258.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-537113659/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-235993139/2500000000) := sin_encl2 _ (6641/2048) (iadd (-537113659/5000000000) (-235993139/2500000000) (imul_py (-201822149/2000000000) (-1009089129/10000000000) pt258.2 hd16.1 (by norm_num)) (imul_nx (-65116573/10000000000) (65116573/10000000000) pt258.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-2462081283/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-1216136347/5000000000) := imul_px (-2462081283/10000000000) (-1216136347/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (-265664131/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-230936139/10000000000) := imul_px (-265664131/10000000000) (-230936139/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (-13978621841/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-13426132217/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (16554716271/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (3367833411/1000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3979993/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (2012145/8388608) := rpow_mid 17 (by norm_num) rp186 rp187 h1 h2
  have hx17 : (3467411/1048576) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (3481453/1048576) := imul_nn (3467411/1048576) (3481453/1048576) hT hL17 (by norm_num)
  have hd17 := dtrig _ (3393/1024) (7021/1048576) (by norm_num) hx17
  have hc17 : (-4932047633/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-9840969751/10000000000) := cos_encl2 _ (3393/1024) (isub (-4932047633/5000000000) (-9840969751/10000000000) (imul_py (-492632147/500000000) (-9852422077/10000000000) pt259.1 hd17.1 (by norm_num)) (imul_nx (-5726163/5000000000) (5726163/5000000000) pt259.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-888179403/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-822189423/5000000000) := sin_encl2 _ (3393/1024) (iadd (-888179403/5000000000) (-822189423/5000000000) (imul_py (-1710387997/10000000000) (-342069931/2000000000) pt259.2 hd17.1 (by norm_num)) (imul_nx (-65970809/10000000000) (65970809/10000000000) pt259.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-147879049/625000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-291816821/1250000000) := imul_px (-147879049/625000000) (-291816821/1250000000) hp17 hc17 (by norm_num)
  have hi17 : (-340871/8000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-390089529/10000000000) := imul_px (-340871/8000000) (-390089529/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (-130757493/80000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-3152133357/2000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2042708987/625000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (33288244581/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3866131/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1955017/8388608) := rpow_mid 18 (by norm_num) rp188 rp189 h1 h2
  have hx18 : (3537463/1048576) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (3551689/1048576) := imul_nn (3537463/1048576) (3551689/1048576) hT hL18 (by norm_num)
  have hd18 := dtrig _ (6923/2048) (7113/1048576) (by norm_num) hx18
  have hc18 : (-9732320203/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9700008607/10000000000) := cos_encl2 _ (6923/2048) (isub (-9732320203/10000000000) (-9700008607/10000000000) (imul_py (-9716276181/10000000000) (-9716052629/10000000000) pt260.1 hd18.1 (by norm_num)) (imul_nx (-8022011/5000000000) (8022011/5000000000) pt260.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-1215534619/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-2299194383/10000000000) := sin_encl2 _ (6923/2048) (iadd (-1215534619/5000000000) (-2299194383/10000000000) (imul_py (-118257951/500000000) (-2365104601/10000000000) pt260.2 hd18.1 (by norm_num)) (imul_nx (-32955109/5000000000) (32955109/5000000000) pt260.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-567044361/2500000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-2235263823/10000000000) := imul_px (-567044361/2500000000) (-2235263823/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (-566575729/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-529824893/10000000000) := imul_px (-566575729/10000000000) (-529824893/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (-18612864069/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-1124745663/625000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (32116768063/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (4094802461/1250000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1880713/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (237809/1048576) := rpow_mid 19 (by norm_num) rp190 rp191 h1 h2
  have hx19 : (1801827/524288) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (1809309/524288) := imul_nn (1801827/524288) (1809309/524288) hT hL19 (by norm_num)
  have hd19 := dtrig _ (7053/2048) (3741/524288) (by norm_num) hx19
  have hc19 : (-1913583361/2000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9525193403/10000000000) := cos_encl2 _ (7053/2048) (isub (-1913583361/2000000000) (-9525193403/10000000000) (imul_py (-9546676619/10000000000) (-9546433589/10000000000) pt261.1 hd19.1 (by norm_num)) (imul_nx (-10620093/5000000000) (10620093/5000000000) pt261.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-3044856671/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-581708469/2000000000) := sin_encl2 _ (7053/2048) (iadd (-3044856671/10000000000) (-581708469/2000000000) (imul_py (-1488368699/5000000000) (-1488330809/5000000000) pt261.2 hd19.1 (by norm_num)) (imul_nx (-68119273/10000000000) (68119273/10000000000) pt261.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-2169930199/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-2135533697/10000000000) := imul_px (-2169930199/10000000000) (-2135533697/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-172637539/2500000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-163022679/2500000000) := imul_px (-172637539/2500000000) (-163022679/2500000000) hp19 hs19 (by norm_num)
  have hS19 : (-5195698567/2500000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-4026292861/2000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (31426217907/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (8026582243/2500000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (916179/4194304) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1853929/8388608) := rpow_mid 20 (by norm_num) rp192 rp193 h1 h2
  have hx20 : (916511/262144) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (920289/262144) := imul_nn (916511/262144) (920289/262144) hT hL20 (by norm_num)
  have hd20 := dtrig _ (7175/2048) (1889/262144) (by norm_num) hx20
  have hc20 : (-1172253793/1250000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-1865354381/2000000000) := cos_encl2 _ (7175/2048) (isub (-1172253793/1250000000) (-1865354381/2000000000) (imul_py (-1870504507/2000000000) (-4676139857/5000000000) pt262.1 hd20.1 (by norm_num)) (imul_nx (-25507809/10000000000) (25507809/10000000000) pt262.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-721442691/2000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-3472333683/10000000000) := sin_encl2 _ (7175/2048) (iadd (-721442691/2000000000) (-3472333683/10000000000) (imul_py (-1769909761/5000000000) (-13827061/39062500) pt262.2 hd20.1 (by norm_num)) (imul_nx (-67393933/10000000000) (67393933/10000000000) pt262.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-2072596839/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-2037284983/10000000000) := imul_px (-2072596839/10000000000) (-2037284983/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-398607113/5000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-379238033/5000000000) := imul_px (-398607113/5000000000) (-379238033/5000000000) hp20 hs20 (by norm_num)
  have hS20 : (-22855391107/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-2771093661/1250000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (30629003681/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (15673926453/5000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3575033/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3617809/16777216) := rpow_mid 21 (by norm_num) rp194 rp195 h1 h2
  have hx21 : (1862949/524288) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1870555/524288) := imul_nn (1862949/524288) (1870555/524288) hT hL21 (by norm_num)
  have hd21 := dtrig _ (1823/512) (3803/524288) (by norm_num) hx21
  have hc21 : (-1145582113/1250000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-2276350033/2500000000) := cos_encl2 _ (1823/512) (isub (-1145582113/1250000000) (-2276350033/2500000000) (imul_py (-9135148681/10000000000) (-1826981671/2000000000) pt263.1 hd21.1 (by norm_num)) (imul_nx (-29508223/10000000000) (29508223/10000000000) pt263.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-4134316557/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-250105203/625000000) := sin_encl2 _ (1823/512) (iadd (-4134316557/10000000000) (-250105203/625000000) (imul_py (-2034026707/5000000000) (-4067946391/10000000000) pt263.2 hd21.1 (by norm_num)) (imul_nx (-66263143/10000000000) (66263143/10000000000) pt263.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-395250061/2000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-1940256711/10000000000) := imul_px (-395250061/2000000000) (-1940256711/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-178303333/2000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-852712969/10000000000) := imul_px (-178303333/2000000000) (-852712969/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-6207910353/2500000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-24109005999/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (3717185877/1250000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (30495139937/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3491569/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (883497/4194304) := rpow_mid 22 (by norm_num) rp196 rp197 h1 h2
  have hx22 : (3783079/1048576) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (3798617/1048576) := imul_nn (3783079/1048576) (3798617/1048576) hT hL22 (by norm_num)
  have hd22 := dtrig _ (1851/512) (7769/1048576) (by norm_num) hx22
  have hc22 : (-446646303/500000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-1773018313/2000000000) := cos_encl2 _ (1851/512) (isub (-446646303/500000000) (-1773018313/2000000000) (imul_py (-4449565471/5000000000) (-8898886683/10000000000) pt264.1 hd22.1 (by norm_num)) (imul_nx (-16897559/5000000000) (16897559/5000000000) pt264.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-4627235699/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-2247620737/5000000000) := sin_encl2 _ (1851/512) (iadd (-4627235699/10000000000) (-2247620737/5000000000) (imul_py (-912260237/2000000000) (-1140293997/2500000000) pt264.2 hd22.1 (by norm_num)) (imul_nx (-32967257/5000000000) (32967257/5000000000) pt264.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-1881650299/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-1844947271/10000000000) := imul_px (-1881650299/10000000000) (-1844947271/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-487345321/5000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-93552147/1000000000) := imul_px (-487345321/5000000000) (-93552147/1000000000) hp22 hs22 (by norm_num)
  have hS22 : (-26713291711/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-2595395327/1000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (14381398187/5000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (29559618467/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (853409/4194304) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (863927/4194304) := rpow_mid 23 (by norm_num) rp198 rp199 h1 h2
  have hx23 : (119917/32768) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (120403/32768) := imul_nn (119917/32768) (120403/32768) hT hL23 (by norm_num)
  have hd23 := dtrig _ (3755/1024) (243/32768) (by norm_num) hx23
  have hc23 : (-8688430657/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-215345097/250000000) := cos_encl2 _ (3755/1024) (isub (-8688430657/10000000000) (-215345097/250000000) (imul_py (-865123621/1000000000) (-8650998327/10000000000) pt265.1 hd23.1 (by norm_num)) (imul_nx (-37194447/10000000000) (37194447/10000000000) pt265.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-5079742501/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-990258681/2000000000) := sin_encl2 _ (3755/1024) (iadd (-5079742501/10000000000) (-990258681/2000000000) (imul_py (-501558691/1000000000) (-1253862249/2500000000) pt265.2 hd23.1 (by norm_num)) (imul_nx (-64155591/10000000000) (64155591/10000000000) pt265.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-894805173/5000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-1752638281/10000000000) := imul_px (-894805173/5000000000) (-1752638281/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-1046306301/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-201486509/2000000000) := imul_px (-1046306301/10000000000) (-201486509/2000000000) hp23 hs23 (by norm_num)
  have hS23 : (-28502902057/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-27706591551/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (27716490073/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (14276092961/5000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3340651/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (1691193/8388608) := rpow_mid 24 (by norm_num) rp200 rp201 h1 h2
  have hx24 : (3889495/1048576) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (3905193/1048576) := imul_nn (3889495/1048576) (3905193/1048576) hT hL24 (by norm_num)
  have hd24 := dtrig _ (1903/512) (7849/1048576) (by norm_num) hx24
  have hc24 : (-1686306641/2000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (-4174928083/5000000000) := cos_encl2 _ (1903/512) (isub (-1686306641/2000000000) (-4174928083/5000000000) (imul_py (-8390812223/10000000000) (-2097644287/2500000000) pt266.1 hd24.1 (by norm_num)) (imul_nx (-20360491/5000000000) (20360491/5000000000) pt266.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24 : (-687858763/1250000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (-672137587/1250000000) := sin_encl2 _ (1903/512) (iadd (-687858763/1250000000) (-672137587/1250000000) (imul_py (-1360015401/2500000000) (-1359977299/2500000000) pt266.2 hd24.1 (by norm_num)) (imul_nx (-125617/20000000) (125617/20000000) pt266.1 hd24.2 (by norm_num)) (by norm_num))
  have hr24 : (-26560109/156250000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (-16626093/100000000) := imul_px (-26560109/156250000) (-16626093/100000000) hp24 hc24 (by norm_num)
  have hi24 : (-1109411169/10000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (-267669809/2500000000) := imul_px (-1109411169/10000000000) (-267669809/2500000000) hp24 hs24 (by norm_num)
  have hS24 : (-30202749033/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (-29369200851/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (3325884863/1250000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (13740753343/5000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (204507/1048576) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (3313519/16777216) := rpow_mid 25 (by norm_num) rp202 rp203 h1 h2
  have hx25 : (3939533/1048576) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (3955507/1048576) := imul_nn (3939533/1048576) (3955507/1048576) hT hL25 (by norm_num)
  have hd25 := dtrig _ (3855/1024) (7987/1048576) (by norm_num) hx25
  have hc25 : (-8165438077/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (-8076309171/10000000000) := cos_encl2 _ (3855/1024) (isub (-8165438077/10000000000) (-8076309171/10000000000) (imul_py (-8120991417/10000000000) (-8120755831/10000000000) pt267.1 hd25.1 (by norm_num)) (imul_nx (-2222333/500000000) (2222333/500000000) pt267.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25 : (-1474263093/2500000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (-5773167963/10000000000) := sin_encl2 _ (3855/1024) (iadd (-1474263093/2500000000) (-5773167963/10000000000) (imul_py (-2917597403/5000000000) (-5835025529/10000000000) pt267.2 hd25.1 (by norm_num)) (imul_nx (-30928783/5000000000) (30928783/5000000000) pt267.1 hd25.2 (by norm_num)) (by norm_num))
  have hr25 : (-161268319/1000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (-1575147399/10000000000) := imul_px (-161268319/1000000000) (-1575147399/10000000000) hp25 hc25 (by norm_num)
  have hi25 : (-582337233/5000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (-1125958691/10000000000) := imul_px (-582337233/5000000000) (-1125958691/10000000000) hp25 hs25 (by norm_num)
  have hS25 : (-31815432223/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (-123777393/40000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (12721202219/5000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (5271109599/2000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (3207587/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (3248675/16777216) := rpow_mid 26 (by norm_num) rp204 rp205 h1 h2
  have hx26 : (1993767/524288) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (2001881/524288) := imul_nn (1993767/524288) (2001881/524288) hT hL26 (by norm_num)
  have hd26 := dtrig _ (1951/512) (4057/524288) (by norm_num) hx26
  have hc26 : (-1578539131/2000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-7796482499/10000000000) := cos_encl2 _ (1951/512) (isub (-1578539131/2000000000) (-7796482499/10000000000) (imul_py (-784470651/1000000000) (-1961117911/2500000000) pt268.1 hd26.1 (by norm_num)) (imul_nx (-9597829/2000000000) (9597829/2000000000) pt268.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26 : (-3131181333/5000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (-3070385267/5000000000) := sin_encl2 _ (1951/512) (iadd (-3131181333/5000000000) (-3070385267/5000000000) (imul_py (-6201659437/10000000000) (-6201473763/10000000000) pt268.2 hd26.1 (by norm_num)) (imul_nx (-60703229/10000000000) (60703229/10000000000) pt268.1 hd26.2 (by norm_num)) (by norm_num))
  have hr26 : (-764155479/5000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-11645209/78125000) := imul_px (-764155479/5000000000) (-11645209/78125000) hp26 hc26 (by norm_num)
  have hi26 : (-242523921/2000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (-117403601/1000000000) := imul_px (-242523921/2000000000) (-117403601/1000000000) hp26 hs26 (by norm_num)
  have hS26 : (-33343743181/10000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (-16217467501/5000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (24229784833/10000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (5036302397/2000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (3146699/16777216) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (3187477/16777216) := rpow_mid 27 (by norm_num) rp206 rp207 h1 h2
  have hx27 : (4033531/1048576) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (4049925/1048576) := imul_nn (4033531/1048576) (4049925/1048576) hT hL27 (by norm_num)
  have hd27 := dtrig _ (3947/1024) (8197/1048576) (by norm_num) hx27
  have hc27 : (-3807907021/5000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-7513328353/10000000000) := cos_encl2 _ (3947/1024) (isub (-3807907021/5000000000) (-7513328353/10000000000) (imul_py (-7564686767/10000000000) (-1891113907/2500000000) pt269.1 hd27.1 (by norm_num)) (imul_nx (-2045091/400000000) (2045091/400000000) pt269.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27 : (-3299717213/5000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (-6480964213/10000000000) := sin_encl2 _ (3947/1024) (iadd (-3299717213/5000000000) (-6480964213/10000000000) (imul_py (-6540299239/10000000000) (-32700497/50000000) pt269.2 hd27.1 (by norm_num)) (imul_nx (-59135187/10000000000) (59135187/10000000000) pt269.1 hd27.2 (by norm_num)) (by norm_num))
  have hr27 : (-723458293/5000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-352295977/2500000000) := imul_px (-723458293/5000000000) (-352295977/2500000000) hp27 hc27 (by norm_num)
  have hi27 : (-626908107/5000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (-607777941/5000000000) := imul_px (-626908107/5000000000) (-607777941/5000000000) hp27 hs27 (by norm_num)
  have hS27 : (-34790659767/10000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (-3384411891/1000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (22975968619/10000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (23965956103/10000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (3089119/16777216) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (782399/4194304) := rpow_mid 28 (by norm_num) rp208 rp209 h1 h2
  have hx28 : (4077931/1048576) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (4094613/1048576) := imul_nn (4077931/1048576) (4094613/1048576) hT hL28 (by norm_num)
  have hd28 := dtrig _ (7981/2048) (8341/1048576) (by norm_num) hx28
  have hc28 : (-7334644757/10000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-7225346497/10000000000) := cos_encl2 _ (7981/2048) (isub (-7334644757/10000000000) (-7225346497/10000000000) (imul_py (-7280110791/10000000000) (-7279880463/10000000000) pt270.1 hd28.1 (by norm_num)) (imul_nx (-27266983/5000000000) (27266983/5000000000) pt270.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28 : (-3456781997/5000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (-6797526393/10000000000) := sin_encl2 _ (7981/2048) (iadd (-3456781997/5000000000) (-6797526393/10000000000) (imul_py (-6855653643/10000000000) (-856929593/1250000000) pt270.2 hd28.1 (by norm_num)) (imul_nx (-57910351/10000000000) (57910351/10000000000) pt270.1 hd28.2 (by norm_num)) (by norm_num))
  have hr28 : (-684096661/5000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-1330372997/10000000000) := imul_px (-684096661/5000000000) (-1330372997/10000000000) hp28 hc28 (by norm_num)
  have hi28 : (-644822783/5000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (-1251600261/10000000000) := imul_px (-644822783/5000000000) (-1251600261/10000000000) hp28 hs28 (by norm_num)
  have hS28 : (-36158853089/10000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (-35174491907/10000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (21686323053/10000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (11357177921/5000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (3034559/16777216) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (3074743/16777216) := rpow_mid 29 (by norm_num) rp210 rp211 h1 h2
  have hx29 : (2060413/524288) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (2068867/524288) := imul_nn (2060413/524288) (2068867/524288) hT hL29 (by norm_num)
  have hd29 := dtrig _ (8065/2048) (4227/524288) (by norm_num) hx29
  have hc29 : (-352525549/500000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-1733754419/2500000000) := cos_encl2 _ (8065/2048) (isub (-352525549/500000000) (-1733754419/2500000000) (imul_py (-3496438983/5000000000) (-699265069/1000000000) pt271.1 hd29.1 (by norm_num)) (imul_nx (-28816507/5000000000) (28816507/5000000000) pt271.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29 : (-7204781581/10000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (-1772947753/2500000000) := sin_encl2 _ (8065/2048) (iadd (-7204781581/10000000000) (-1772947753/2500000000) (imul_py (-3574201231/5000000000) (-7148170131/10000000000) pt271.2 hd29.1 (by norm_num)) (imul_nx (-56379119/10000000000) (56379119/10000000000) pt271.1 hd29.2 (by norm_num)) (by norm_num))
  have hr29 : (-646069923/5000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-627181539/5000000000) := imul_px (-646069923/5000000000) (-627181539/5000000000) hp29 hc29 (by norm_num)
  have hi29 : (-1320412859/10000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (-320679817/2500000000) := imul_px (-1320412859/10000000000) (-320679817/2500000000) hp29 hs29 (by norm_num)
  have hS29 : (-7490198587/2000000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (-7285770997/2000000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (10182955097/5000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (10715818287/5000000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (745691/4194304) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (1511331/8388608) := rpow_mid 30 (by norm_num) rp212 rp213 h1 h2
  have hx30 : (4162673/1048576) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (4179855/1048576) := imul_nn (4162673/1048576) (4179855/1048576) hT hL30 (by norm_num)
  have hd30 := dtrig _ (8147/2048) (8591/1048576) (by norm_num) hx30
  have hc30 : (-1690486997/2500000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-1660024083/2500000000) := cos_encl2 _ (8147/2048) (isub (-1690486997/2500000000) (-1660024083/2500000000) (imul_py (-1340226923/2000000000) (-1340181941/2000000000) pt272.1 hd30.1 (by norm_num)) (imul_nx (-60813373/10000000000) (60813373/10000000000) pt272.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30 : (-7477489309/10000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-7367435177/10000000000) := sin_encl2 _ (8147/2048) (iadd (-7477489309/10000000000) (-7367435177/10000000000) (imul_py (-1484517361/2000000000) (-7422337681/10000000000) pt272.2 hd30.1 (by norm_num)) (imul_nx (-6862813/1250000000) (6862813/1250000000) pt272.1 hd30.2 (by norm_num)) (by norm_num))
  have hr30 : (-152283037/1250000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-47220803/400000000) := imul_px (-152283037/1250000000) (-47220803/400000000) hp30 hc30 (by norm_num)
  have hi30 : (-67358979/500000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-1309831167/10000000000) := imul_px (-67358979/500000000) (-1309831167/10000000000) hp30 hs30 (by norm_num)
  have hS30 : (-38669257231/10000000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-1880468753/500000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (9509365307/5000000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (20121805407/10000000000) := SI_step 29 hI29 hi30 (by norm_num)
  have hL31 := logb31
  have hp31 : (2933509/16777216) ≤ (((31:ℕ)):ℝ)^(-σ) ∧ (((31:ℕ)):ℝ)^(-σ) ≤ (2973129/16777216) := rpow_mid 31 (by norm_num) rp214 rp215 h1 h2
  have hx31 : (1050679/262144) ≤ t * Real.log (((31:ℕ)):ℝ) ∧ t * Real.log (((31:ℕ)):ℝ) ≤ (1054921/262144) := imul_nn (1050679/262144) (1054921/262144) hT hL31 (by norm_num)
  have hd31 := dtrig _ (8225/2048) (2121/262144) (by norm_num) hx31
  have hc31 : (-1295144821/2000000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ≤ (-6351360437/10000000000) := cos_encl2 _ (8225/2048) (isub (-1295144821/2000000000) (-6351360437/10000000000) (imul_py (-6413647237/10000000000) (-1282687461/2000000000) pt273.1 hd31.1 (by norm_num)) (imul_nx (-15519217/2500000000) (15519217/2500000000) pt273.2 hd31.2 (by norm_num)) (by norm_num))
  have hs31 : (-308970161/400000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ≤ (-1190659/1562500) := sin_encl2 _ (8225/2048) (iadd (-308970161/400000000) (-1190659/1562500) (imul_py (-7672361379/10000000000) (-3836055123/5000000000) pt273.2 hd31.1 (by norm_num)) (imul_nx (-25946323/5000000000) (25946323/5000000000) pt273.1 hd31.2 (by norm_num)) (by norm_num))
  have hr31 : (-22951559/200000000) ≤ rr 31 σ t ∧ rr 31 σ t ≤ (-1110540211/10000000000) := imul_px (-22951559/200000000) (-1110540211/10000000000) hp31 hc31 (by norm_num)
  have hi31 : (-684416403/5000000000) ≤ ii 31 σ t ∧ ii 31 σ t ≤ (-1332400853/10000000000) := imul_px (-684416403/5000000000) (-1332400853/10000000000) hp31 hs31 (by norm_num)
  have hS31 : (-39816835181/10000000000) ≤ SR 31 σ t ∧ SR 31 σ t ≤ (-38719915271/10000000000) := SR_step 30 hS30 hr31 (by norm_num)
  have hI31 : (1103118613/625000000) ≤ SI 31 σ t ∧ SI 31 σ t ≤ (9394702277/5000000000) := SI_step 30 hI30 hi31 (by norm_num)
  have hL32 := logb32
  have hp32 : (2886593/16777216) ≤ (((32:ℕ)):ℝ)^(-σ) ∧ (((32:ℕ)):ℝ)^(-σ) ≤ (1462971/8388608) := rpow_mid 32 (by norm_num) rp216 rp217 h1 h2
  have hx32 : (4241527/1048576) ≤ t * Real.log (((32:ℕ)):ℝ) ∧ t * Real.log (((32:ℕ)):ℝ) ≤ (4258697/1048576) := imul_nn (4241527/1048576) (4258697/1048576) hT hL32 (by norm_num)
  have hd32 := dtrig _ (8301/2048) (8585/1048576) (by norm_num) hx32
  have hc32 : (-6189301229/10000000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ≤ (-6059654331/10000000000) := cos_encl2 _ (8301/2048) (isub (-6189301229/10000000000) (-6059654331/10000000000) (imul_py (-95696569/156250000) (-765546893/1250000000) pt274.1 hd32.1 (by norm_num)) (imul_nx (-64720813/10000000000) (64720813/10000000000) pt274.2 hd32.2 (by norm_num)) (by norm_num))
  have hs32 : (-3977587359/5000000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ≤ (-785462229/1000000000) := sin_encl2 _ (8301/2048) (iadd (-3977587359/5000000000) (-785462229/1000000000) (imul_py (-7905030977/10000000000) (-7904766031/10000000000) pt274.2 hd32.1 (by norm_num)) (imul_nx (-50143741/10000000000) (50143741/10000000000) pt274.1 hd32.2 (by norm_num)) (by norm_num))
  have hr32 : (-539706243/5000000000) ≤ rr 32 σ t ∧ rr 32 σ t ≤ (-1042589889/10000000000) := imul_px (-539706243/5000000000) (-1042589889/10000000000) hp32 hc32 (by norm_num)
  have hi32 : (-10838909/78125000) ≤ ii 32 σ t ∧ ii 32 σ t ≤ (-270284387/2000000000) := imul_px (-10838909/78125000) (-270284387/2000000000) hp32 hs32 (by norm_num)
  have hS32 : (-40896247667/10000000000) ≤ SR 32 σ t ∧ SR 32 σ t ≤ (-994062629/250000000) := SR_step 31 hS31 hr32 (by norm_num)
  have hI32 : (1016407341/625000000) ≤ SI 32 σ t ∧ SI 32 σ t ≤ (17437982619/10000000000) := SI_step 31 hI31 hi32 (by norm_num)
  have hL33 := logb33
  have hp33 : (2841837/16777216) ≤ (((33:ℕ)):ℝ)^(-σ) ∧ (((33:ℕ)):ℝ)^(-σ) ≤ (2880923/16777216) := rpow_mid 33 (by norm_num) rp218 rp219 h1 h2
  have hx33 : (2139661/524288) ≤ t * Real.log (((33:ℕ)):ℝ) ∧ t * Real.log (((33:ℕ)):ℝ) ≤ (2148339/524288) := imul_nn (2139661/524288) (2148339/524288) hT hL33 (by norm_num)
  have hd33 := dtrig _ (8375/2048) (4339/524288) (by norm_num) hx33
  have hc33 : (-5902224217/10000000000) ≤ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ≤ (-288380191/500000000) := cos_encl2 _ (8375/2048) (isub (-5902224217/10000000000) (-288380191/500000000) (imul_py (-1458753483/2500000000) (-1166962821/2000000000) pt275.1 hd33.1 (by norm_num)) (imul_nx (-13442057/2000000000) (13442057/2000000000) pt275.2 hd33.2 (by norm_num)) (by norm_num))
  have hs33 : (-816941187/1000000000) ≤ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ≤ (-8072552769/10000000000) := sin_encl2 _ (8375/2048) (iadd (-816941187/1000000000) (-8072552769/10000000000) (imul_py (-4060560689/5000000000) (-8120843261/10000000000) pt275.2 hd33.1 (by norm_num)) (imul_nx (-12072623/2500000000) (12072623/2500000000) pt275.1 hd33.2 (by norm_num)) (by norm_num))
  have hr33 : (-126688581/1250000000) ≤ rr 33 σ t ∧ rr 33 σ t ≤ (-97695529/1000000000) := imul_px (-126688581/1250000000) (-97695529/1000000000) hp33 hc33 (by norm_num)
  have hi33 : (-350705483/2500000000) ≤ ii 33 σ t ∧ ii 33 σ t ≤ (-170922869/1250000000) := imul_px (-350705483/2500000000) (-170922869/1250000000) hp33 hs33 (by norm_num)
  have hS33 : (-8381951263/2000000000) ≤ SR 33 σ t ∧ SR 33 σ t ≤ (-814789209/200000000) := SR_step 32 hS32 hr33 (by norm_num)
  have hI33 : (3714923881/2500000000) ≤ SI 33 σ t ∧ SI 33 σ t ≤ (16070599667/10000000000) := SI_step 32 hI32 hi33 (by norm_num)
  have hL34 := logb34
  have hp34 : (349885/2097152) ≤ (((34:ℕ)):ℝ)^(-σ) ∧ (((34:ℕ)):ℝ)^(-σ) ≤ (2837909/16777216) := rpow_mid 34 (by norm_num) rp220 rp221 h1 h2
  have hx34 : (539439/131072) ≤ t * Real.log (((34:ℕ)):ℝ) ∧ t * Real.log (((34:ℕ)):ℝ) ≤ (541649/131072) := imul_nn (539439/131072) (541649/131072) hT hL34 (by norm_num)
  have hd34 := dtrig _ (4223/1024) (1105/131072) (by norm_num) hx34
  have hc34 : (-56201503/100000000) ≤ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ≤ (-273984767/500000000) := cos_encl2 _ (4223/1024) (isub (-56201503/100000000) (-273984767/500000000) (imul_py (-1110004287/2000000000) (-1109964841/2000000000) pt276.1 hd34.1 (by norm_num)) (imul_nx (-14025773/2000000000) (14025773/2000000000) pt276.2 hd34.2 (by norm_num)) (by norm_num))
  have hs34 : (-4182639261/5000000000) ≤ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ≤ (-516962763/625000000) := sin_encl2 _ (4223/1024) (iadd (-4182639261/5000000000) (-516962763/625000000) (imul_py (-8318489171/10000000000) (-8318193559/10000000000) pt276.2 hd34.1 (by norm_num)) (imul_nx (-46789351/10000000000) (46789351/10000000000) pt276.1 hd34.2 (by norm_num)) (by norm_num))
  have hr34 : (-950662799/10000000000) ≤ rr 34 σ t ∧ rr 34 σ t ≤ (-914222337/10000000000) := imul_px (-950662799/10000000000) (-914222337/10000000000) hp34 hc34 (by norm_num)
  have hi34 : (-70750413/500000000) ≤ ii 34 σ t ∧ ii 34 σ t ≤ (-1379985933/10000000000) := imul_px (-70750413/500000000) (-1379985933/10000000000) hp34 hs34 (by norm_num)
  have hS34 : (-21430209557/5000000000) ≤ SR 34 σ t ∧ SR 34 σ t ≤ (-41653682787/10000000000) := SR_step 33 hS33 hr34 (by norm_num)
  have hI34 : (420146477/312500000) ≤ SI 34 σ t ∧ SI 34 σ t ≤ (7345306867/5000000000) := SI_step 33 hI33 hi34 (by norm_num)
  have hL35 := logb35
  have hp35 : (2758179/16777216) ≤ (((35:ℕ)):ℝ)^(-σ) ∧ (((35:ℕ)):ℝ)^(-σ) ≤ (2796757/16777216) := rpow_mid 35 (by norm_num) rp222 rp223 h1 h2
  have hx35 : (543917/131072) ≤ t * Real.log (((35:ℕ)):ℝ) ∧ t * Real.log (((35:ℕ)):ℝ) ≤ (546131/131072) := imul_nn (543917/131072) (546131/131072) hT hL35 (by norm_num)
  have hd35 := dtrig _ (2129/512) (1107/131072) (by norm_num) hx35
  have hc35 : (-5334328427/10000000000) ≤ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ≤ (-5190507559/10000000000) := cos_encl2 _ (2129/512) (isub (-5334328427/10000000000) (-5190507559/10000000000) (imul_py (-2631255919/5000000000) (-1315581037/2500000000) pt277.1 hd35.1 (by norm_num)) (imul_nx (-71816589/10000000000) (71816589/10000000000) pt277.2 hd35.2 (by norm_num)) (by norm_num))
  have hs35 : (-8547737473/10000000000) ≤ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ≤ (-8458542587/10000000000) := sin_encl2 _ (2129/512) (iadd (-8547737473/10000000000) (-8458542587/10000000000) (imul_py (-8503291667/10000000000) (-8502988393/10000000000) pt277.2 hd35.1 (by norm_num)) (imul_nx (-22222903/5000000000) (22222903/5000000000) pt277.1 hd35.2 (by norm_num)) (by norm_num))
  have hr35 : (-889230989/10000000000) ≤ rr 35 σ t ∧ rr 35 σ t ≤ (-853320893/10000000000) := imul_px (-889230989/10000000000) (-853320893/10000000000) hp35 hc35 (by norm_num)
  have hi35 : (-1424905337/10000000000) ≤ ii 35 σ t ∧ ii 35 σ t ≤ (-278117353/2000000000) := imul_px (-1424905337/10000000000) (-278117353/2000000000) hp35 hs35 (by norm_num)
  have hS35 : (-43749650103/10000000000) ≤ SR 35 σ t ∧ SR 35 σ t ≤ (-265668773/62500000) := SR_step 34 hS34 hr35 (by norm_num)
  have hI35 : (12019781927/10000000000) ≤ SI 35 σ t ∧ SI 35 σ t ≤ (13300026969/10000000000) := SI_step 34 hI34 hi35 (by norm_num)
  have hL36 := logb36
  have hp36 : (2719003/16777216) ≤ (((36:ℕ)):ℝ)^(-σ) ∧ (((36:ℕ)):ℝ)^(-σ) ≤ (344667/2097152) := rpow_mid 36 (by norm_num) rp224 rp225 h1 h2
  have hx36 : (4385563/1048576) ≤ t * Real.log (((36:ℕ)):ℝ) ∧ t * Real.log (((36:ℕ)):ℝ) ≤ (4403429/1048576) := imul_nn (4385563/1048576) (4403429/1048576) hT hL36 (by norm_num)
  have hd36 := dtrig _ (8583/2048) (8933/1048576) (by norm_num) hx36
  have hc36 : (-5055430387/10000000000) ≤ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ≤ (-122687807/250000000) := cos_encl2 _ (8583/2048) (isub (-5055430387/10000000000) (-122687807/250000000) (imul_py (-124539043/250000000) (-4981380947/10000000000) pt278.1 hd36.1 (by norm_num)) (imul_nx (-73868667/10000000000) (73868667/10000000000) pt278.2 hd36.2 (by norm_num)) (by norm_num))
  have hs36 : (-8713312031/10000000000) ≤ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ≤ (-862811981/1000000000) := sin_encl2 _ (8583/2048) (iadd (-8713312031/10000000000) (-862811981/1000000000) (imul_py (-4335436623/5000000000) (-1734111719/2000000000) pt278.2 hd36.1 (by norm_num)) (imul_nx (-8487757/2000000000) (8487757/2000000000) pt278.1 hd36.2 (by norm_num)) (by norm_num))
  have hr36 : (-16617203/200000000) ≤ rr 36 σ t ∧ rr 36 σ t ≤ (-397668499/5000000000) := imul_px (-16617203/200000000) (-397668499/5000000000) hp36 hc36 (by norm_num)
  have hi36 : (-1432033119/10000000000) ≤ ii 36 σ t ∧ ii 36 σ t ≤ (-1398318031/10000000000) := imul_px (-1432033119/10000000000) (-1398318031/10000000000) hp36 hs36 (by norm_num)
  have hS36 : (-44580510253/10000000000) ≤ SR 36 σ t ∧ SR 36 σ t ≤ (-21651170339/5000000000) := SR_step 35 hS35 hr36 (by norm_num)
  have hI36 : (1323468601/1250000000) ≤ SI 36 σ t ∧ SI 36 σ t ≤ (5950854469/5000000000) := SI_step 35 hI35 hi36 (by norm_num)
  have hL37 := logb37
  have hp37 : (1340717/8388608) ≤ (((37:ℕ)):ℝ)^(-σ) ∧ (((37:ℕ)):ℝ)^(-σ) ≤ (2719529/16777216) := rpow_mid 37 (by norm_num) rp226 rp227 h1 h2
  have hx37 : (4419347/1048576) ≤ t * Real.log (((37:ℕ)):ℝ) ∧ t * Real.log (((37:ℕ)):ℝ) ≤ (4437229/1048576) := imul_nn (4419347/1048576) (4437229/1048576) hT hL37 (by norm_num)
  have hd37 := dtrig _ (8649/2048) (8941/1048576) (by norm_num) hx37
  have hc37 : (-4774856141/10000000000) ≤ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ≤ (-578019393/1250000000) := cos_encl2 _ (8649/2048) (isub (-4774856141/10000000000) (-578019393/1250000000) (imul_py (-2349795533/5000000000) (-4699420219/10000000000) pt279.1 hd37.1 (by norm_num)) (imul_nx (-3010603/400000000) (3010603/400000000) pt279.2 hd37.2 (by norm_num)) (by norm_num))
  have hs37 : (-8866954369/10000000000) ≤ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ≤ (-2196622129/2500000000) := sin_encl2 _ (8649/2048) (iadd (-8866954369/10000000000) (-2196622129/2500000000) (imul_py (-4413440943/5000000000) (-8826560999/10000000000) pt279.2 hd37.1 (by norm_num)) (imul_nx (-40072483/10000000000) (40072483/10000000000) pt279.1 hd37.2 (by norm_num)) (by norm_num))
  have hr37 : (-154797551/2000000000) ≤ rr 37 σ t ∧ rr 37 σ t ≤ (-147811971/2000000000) := imul_px (-154797551/2000000000) (-147811971/2000000000) hp37 hc37 (by norm_num)
  have hi37 : (-1437302801/10000000000) ≤ ii 37 σ t ∧ ii 37 σ t ≤ (-1404308619/10000000000) := imul_px (-1437302801/10000000000) (-1404308619/10000000000) hp37 hs37 (by norm_num)
  have hS37 : (-5669312251/1250000000) ≤ SR 37 σ t ∧ SR 37 σ t ≤ (-44041400533/10000000000) := SR_step 36 hS36 hr37 (by norm_num)
  have hI37 : (9150446007/10000000000) ≤ SI 37 σ t ∧ SI 37 σ t ≤ (10497400319/10000000000) := SI_step 36 hI36 hi37 (by norm_num)
  have hL38 := logb38
  have hp38 : (2645365/16777216) ≤ (((38:ℕ)):ℝ)^(-σ) ∧ (((38:ℕ)):ℝ)^(-σ) ≤ (2683227/16777216) := rpow_mid 38 (by norm_num) rp228 rp229 h1 h2
  have hx38 : (2225993/524288) ≤ t * Real.log (((38:ℕ)):ℝ) ∧ t * Real.log (((38:ℕ)):ℝ) ≤ (2235063/524288) := imul_nn (2225993/524288) (2235063/524288) hT hL38 (by norm_num)
  have hd38 := dtrig _ (8713/2048) (4535/524288) (by norm_num) hx38
  have hc38 : (-4499085207/10000000000) ≤ Real.cos (t * Real.log (((38:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((38:ℕ)):ℝ)) ≤ (-2171876057/5000000000) := cos_encl2 _ (8713/2048) (isub (-4499085207/10000000000) (-2171876057/5000000000) (imul_py (-884300273/2000000000) (-1105333989/2500000000) pt280.1 hd38.1 (by norm_num)) (imul_nx (-38791921/5000000000) (38791921/5000000000) pt280.2 hd38.2 (by norm_num)) (by norm_num))
  have hs38 : (-2251913943/2500000000) ≤ Real.sin (t * Real.log (((38:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((38:ℕ)):ℝ)) ≤ (-8930829791/10000000000) := sin_encl2 _ (8713/2048) (iadd (-2251913943/2500000000) (-8930829791/10000000000) (imul_py (-4484705277/5000000000) (-8969075009/10000000000) pt280.2 hd38.1 (by norm_num)) (imul_nx (-19122609/5000000000) (19122609/5000000000) pt280.1 hd38.2 (by norm_num)) (by norm_num))
  have hr38 : (-35977563/500000000) ≤ rr 38 σ t ∧ rr 38 σ t ≤ (-171226409/2500000000) := imul_px (-35977563/500000000) (-171226409/2500000000) hp38 hc38 (by norm_num)
  have hi38 : (-1440619539/10000000000) ≤ ii 38 σ t ∧ ii 38 σ t ≤ (-281635577/2000000000) := imul_px (-1440619539/10000000000) (-281635577/2000000000) hp38 hs38 (by norm_num)
  have hS38 : (-11518512317/2500000000) ≤ SR 38 σ t ∧ SR 38 σ t ≤ (-44726306169/10000000000) := SR_step 37 hS37 hr38 (by norm_num)
  have hI38 : (1927456617/2500000000) ≤ SI 38 σ t ∧ SI 38 σ t ≤ (4544611217/5000000000) := SI_step 37 hI37 hi38 (by norm_num)
  have hL39 := logb39
  have hp39 : (652675/4194304) ≤ (((39:ℕ)):ℝ)^(-σ) ∧ (((39:ℕ)):ℝ)^(-σ) ≤ (2648335/16777216) := rpow_mid 39 (by norm_num) rp230 rp231 h1 h2
  have hx39 : (4483777/1048576) ≤ t * Real.log (((39:ℕ)):ℝ) ∧ t * Real.log (((39:ℕ)):ℝ) ≤ (4501823/1048576) := imul_nn (4483777/1048576) (4501823/1048576) hT hL39 (by norm_num)
  have hd39 := dtrig _ (8775/2048) (9023/1048576) (by norm_num) hx39
  have hc39 : (-169051203/400000000) ≤ Real.cos (t * Real.log (((39:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((39:ℕ)):ℝ)) ≤ (-4069530339/10000000000) := cos_encl2 _ (8775/2048) (isub (-169051203/400000000) (-4069530339/10000000000) (imul_py (-4147981993/10000000000) (-4147828421/10000000000) pt281.1 hd39.1 (by norm_num)) (imul_nx (-39149041/5000000000) (39149041/5000000000) pt281.2 hd39.2 (by norm_num)) (by norm_num))
  have hs39 : (-228370693/250000000) ≤ Real.sin (t * Real.log (((39:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((39:ℕ)):ℝ)) ≤ (-9063104043/10000000000) := sin_encl2 _ (8775/2048) (iadd (-228370693/250000000) (-9063104043/10000000000) (imul_py (-9099134321/10000000000) (-4549398721/5000000000) pt281.2 hd39.1 (by norm_num)) (imul_nx (-35693399/10000000000) (35693399/10000000000) pt281.1 hd39.2 (by norm_num)) (by norm_num))
  have hr39 : (-83391409/1250000000) ≤ rr 39 σ t ∧ rr 39 σ t ≤ (-633258989/10000000000) := imul_px (-83391409/1250000000) (-633258989/10000000000) hp39 hc39 (by norm_num)
  have hi39 : (-360490143/2500000000) ≤ ii 39 σ t ∧ ii 39 σ t ≤ (-56412329/400000000) := imul_px (-360490143/2500000000) (-56412329/400000000) hp39 hs39 (by norm_num)
  have hS39 : (-2337059027/500000000) ≤ SR 39 σ t ∧ SR 39 σ t ≤ (-22679782579/5000000000) := SR_step 38 hS38 hr39 (by norm_num)
  have hI39 : (783483237/1250000000) ≤ SI 39 σ t ∧ SI 39 σ t ≤ (7678914209/10000000000) := SI_step 38 hI38 hi39 (by norm_num)
  have hL40 := logb40
  have hp40 : (1288675/8388608) ≤ (((40:ℕ)):ℝ)^(-σ) ∧ (((40:ℕ)):ℝ)^(-σ) ≤ (2614763/16777216) := rpow_mid 40 (by norm_num) rp232 rp233 h1 h2
  have hx40 : (4514763/1048576) ≤ t * Real.log (((40:ℕ)):ℝ) ∧ t * Real.log (((40:ℕ)):ℝ) ≤ (4533301/1048576) := imul_nn (4514763/1048576) (4533301/1048576) hT hL40 (by norm_num)
  have hd40 := dtrig _ (2209/512) (9269/1048576) (by norm_num) hx40
  have hc40 : (-791330433/2000000000) ≤ Real.cos (t * Real.log (((40:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((40:ℕ)):ℝ)) ≤ (-3793522653/10000000000) := cos_encl2 _ (2209/512) (isub (-791330433/2000000000) (-3793522653/10000000000) (imul_py (-387516311/1000000000) (-968752927/2500000000) pt282.1 hd40.1 (by norm_num)) (imul_nx (-16297811/2000000000) (16297811/2000000000) pt282.2 hd40.2 (by norm_num)) (by norm_num))
  have hs40 : (-9252883391/10000000000) ≤ Real.sin (t * Real.log (((40:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((40:ℕ)):ℝ)) ≤ (-1148001673/1250000000) := sin_encl2 _ (2209/512) (iadd (-9252883391/10000000000) (-1148001673/1250000000) (imul_py (-9218628471/10000000000) (-576141769/625000000) pt282.2 hd40.1 (by norm_num)) (imul_nx (-856373/250000000) (856373/250000000) pt282.1 hd40.2 (by norm_num)) (by norm_num))
  have hr40 : (-77081529/1250000000) ≤ rr 40 σ t ∧ rr 40 σ t ≤ (-116553731/2000000000) := imul_px (-77081529/1250000000) (-116553731/2000000000) hp40 hc40 (by norm_num)
  have hi40 : (-721040283/5000000000) ≤ ii 40 σ t ∧ ii 40 σ t ≤ (-141086679/1000000000) := imul_px (-721040283/5000000000) (-141086679/1000000000) hp40 hs40 (by norm_num)
  have hS40 : (-11839458193/2500000000) ≤ SR 40 σ t ∧ SR 40 σ t ≤ (-45942333813/10000000000) := SR_step 39 hS39 hr40 (by norm_num)
  have hI40 : (482578533/1000000000) ≤ SI 40 σ t ∧ SI 40 σ t ≤ (6268047419/10000000000) := SI_step 39 hI39 hi40 (by norm_num)
  have hL41 := logb41
  have hp41 : (1272617/8388608) ≤ (((41:ℕ)):ℝ)^(-σ) ∧ (((41:ℕ)):ℝ)^(-σ) ≤ (2582429/16777216) := rpow_mid 41 (by norm_num) rp234 rp235 h1 h2
  have hx41 : (568123/131072) ≤ t * Real.log (((41:ℕ)):ℝ) ∧ t * Real.log (((41:ℕ)):ℝ) ≤ (570437/131072) := imul_nn (568123/131072) (570437/131072) hT hL41 (by norm_num)
  have hd41 := dtrig _ (8895/2048) (1157/131072) (by norm_num) hx41
  have hc41 : (-3690342481/10000000000) ≤ Real.cos (t * Real.log (((41:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((41:ℕ)):ℝ)) ≤ (-1762774641/5000000000) := cos_encl2 _ (8895/2048) (isub (-3690342481/10000000000) (-1762774641/5000000000) (imul_py (-1804008083/5000000000) (-3607875597/10000000000) pt283.1 hd41.1 (by norm_num)) (imul_nx (-16465263/2000000000) (16465263/2000000000) pt283.2 hd41.2 (by norm_num)) (by norm_num))
  have hs41 : (-9358274577/10000000000) ≤ Real.sin (t * Real.log (((41:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((41:ℕ)):ℝ)) ≤ (-929421379/1000000000) := sin_encl2 _ (8895/2048) (iadd (-9358274577/10000000000) (-929421379/1000000000) (imul_py (-4663212931/5000000000) (-1865212501/2000000000) pt283.2 hd41.1 (by norm_num)) (imul_nx (-6369743/2000000000) (6369743/2000000000) pt283.1 hd41.2 (by norm_num)) (by norm_num))
  have hr41 : (-568035093/10000000000) ≤ rr 41 σ t ∧ rr 41 σ t ≤ (-267426607/5000000000) := imul_px (-568035093/10000000000) (-267426607/5000000000) hp41 hc41 (by norm_num)
  have hi41 : (-1440470199/10000000000) ≤ ii 41 σ t ∧ ii 41 σ t ≤ (-1410004433/10000000000) := imul_px (-1440470199/10000000000) (-1410004433/10000000000) hp41 hs41 (by norm_num)
  have hS41 : (-9585173573/2000000000) ≤ SR 41 σ t ∧ SR 41 σ t ≤ (-46477187027/10000000000) := SR_step 40 hS40 hr41 (by norm_num)
  have hI41 : (3385315131/10000000000) ≤ SI 41 σ t ∧ SI 41 σ t ≤ (2429021493/5000000000) := SI_step 40 hI40 hi41 (by norm_num)
  have hL42 := logb42
  have hp42 : (2514277/16777216) ≤ (((42:ℕ)):ℝ)^(-σ) ∧ (((42:ℕ)):ℝ)^(-σ) ≤ (2551261/16777216) := rpow_mid 42 (by norm_num) rp236 rp237 h1 h2
  have hx42 : (4573999/1048576) ≤ t * Real.log (((42:ℕ)):ℝ) ∧ t * Real.log (((42:ℕ)):ℝ) ≤ (4592849/1048576) := imul_nn (4573999/1048576) (4592849/1048576) hT hL42 (by norm_num)
  have hd42 := dtrig _ (1119/256) (9425/1048576) (by norm_num) hx42
  have hc42 : (-3431778447/10000000000) ≤ Real.cos (t * Real.log (((42:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((42:ℕ)):ℝ)) ≤ (-3262244277/10000000000) := cos_encl2 _ (1119/256) (isub (-3431778447/10000000000) (-3262244277/10000000000) (imul_py (-1673539483/5000000000) (-1673471879/5000000000) pt284.1 hd42.1 (by norm_num)) (imul_nx (-84699481/10000000000) (84699481/10000000000) pt284.2 hd42.2 (by norm_num)) (by norm_num))
  have hs42 : (-9453304143/10000000000) ≤ Real.sin (t * Real.log (((42:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((42:ℕ)):ℝ)) ≤ (-4696376923/5000000000) := sin_encl2 _ (1119/256) (iadd (-9453304143/10000000000) (-4696376923/5000000000) (imul_py (-9423219323/10000000000) (-4711419333/5000000000) pt284.2 hd42.1 (by norm_num)) (imul_nx (-1504241/500000000) (1504241/500000000) pt284.1 hd42.2 (by norm_num)) (by norm_num))
  have hr42 : (-521860273/10000000000) ≤ rr 42 σ t ∧ rr 42 σ t ≤ (-30555523/625000000) := imul_px (-521860273/10000000000) (-30555523/625000000) hp42 hc42 (by norm_num)
  have hi42 : (-287507131/2000000000) ≤ ii 42 σ t ∧ ii 42 σ t ≤ (-703811197/5000000000) := imul_px (-287507131/2000000000) (-703811197/5000000000) hp42 hs42 (by norm_num)
  have hS42 : (-24223864069/5000000000) ≤ SR 42 σ t ∧ SR 42 σ t ≤ (-9393215079/2000000000) := SR_step 41 hS41 hr42 (by norm_num)
  have hI42 : (486944869/2500000000) ≤ SI 42 σ t ∧ SI 42 σ t ≤ (215651287/625000000) := SI_step 41 hI41 hi42 (by norm_num)
  have hL43 := logb43
  have hp43 : (2484413/16777216) ≤ (((43:ℕ)):ℝ)^(-σ) ∧ (((43:ℕ)):ℝ)^(-σ) ≤ (2521189/16777216) := rpow_mid 43 (by norm_num) rp238 rp239 h1 h2
  have hx43 : (4603275/1048576) ≤ t * Real.log (((43:ℕ)):ℝ) ∧ t * Real.log (((43:ℕ)):ℝ) ≤ (4621941/1048576) := imul_nn (4603275/1048576) (4621941/1048576) hT hL43 (by norm_num)
  have hd43 := dtrig _ (9009/2048) (9333/1048576) (by norm_num) hx43
  have hc43 : (-3168218477/10000000000) ≤ Real.cos (t * Real.log (((43:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((43:ℕ)):ℝ)) ≤ (-1499378903/5000000000) := cos_encl2 _ (9009/2048) (isub (-3168218477/10000000000) (-1499378903/5000000000) (imul_py (-3083549213/10000000000) (-308342707/1000000000) pt285.1 hd43.1 (by norm_num)) (imul_nx (-5291829/625000000) (5291829/625000000) pt285.2 hd43.2 (by norm_num)) (by norm_num))
  have hs43 : (-9540159391/10000000000) ≤ Real.sin (t * Real.log (((43:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((43:ℕ)):ℝ)) ≤ (-4742445723/5000000000) := sin_encl2 _ (9009/2048) (iadd (-9540159391/10000000000) (-4742445723/5000000000) (imul_py (-4756356911/5000000000) (-1902467403/2000000000) pt285.2 hd43.1 (by norm_num)) (imul_nx (-27445569/10000000000) (27445569/10000000000) pt285.1 hd43.2 (by norm_num)) (by norm_num))
  have hr43 : (-95220537/2000000000) ≤ rr 43 σ t ∧ rr 43 σ t ≤ (-88812743/2000000000) := imul_px (-95220537/2000000000) (-88812743/2000000000) hp43 hc43 (by norm_num)
  have hi43 : (-358410849/2500000000) ≤ ii 43 σ t ∧ ii 43 σ t ≤ (-175568369/1250000000) := imul_px (-358410849/2500000000) (-175568369/1250000000) hp43 hs43 (by norm_num)
  have hS43 : (-48923830823/10000000000) ≤ SR 43 σ t ∧ SR 43 σ t ≤ (-4741013911/1000000000) := SR_step 42 hS42 hr43 (by norm_num)
  have hI43 : (6426701/125000000) ≤ SI 43 σ t ∧ SI 43 σ t ≤ (51146841/250000000) := SI_step 42 hI42 hi43 (by norm_num)
  have hL44 := logb44
  have hp44 : (2455577/16777216) ≤ (((44:ℕ)):ℝ)^(-σ) ∧ (((44:ℕ)):ℝ)^(-σ) ≤ (1246075/8388608) := rpow_mid 44 (by norm_num) rp240 rp241 h1 h2
  have hx44 : (1157853/262144) ≤ t * Real.log (((44:ℕ)):ℝ) ∧ t * Real.log (((44:ℕ)):ℝ) ≤ (1162531/262144) := imul_nn (1157853/262144) (1162531/262144) hT hL44 (by norm_num)
  have hd44 := dtrig _ (1133/256) (2339/262144) (by norm_num) hx44
  have hc44 : (-364073219/1250000000) ≤ Real.cos (t * Real.log (((44:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((44:ℕ)):ℝ)) ≤ (-685325251/2500000000) := cos_encl2 _ (1133/256) (isub (-364073219/1250000000) (-685325251/2500000000) (imul_py (-565399929/2000000000) (-2826887111/10000000000) pt286.1 hd44.1 (by norm_num)) (imul_nx (-85586107/10000000000) (85586107/10000000000) pt286.2 hd44.2 (by norm_num)) (by norm_num))
  have hs44 : (-1923461599/2000000000) ≤ Real.sin (t * Real.log (((44:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((44:ℕ)):ℝ)) ≤ (-382659117/400000000) := sin_encl2 _ (1133/256) (iadd (-1923461599/2000000000) (-382659117/400000000) (imul_py (-9592083873/10000000000) (-9591702047/10000000000) pt286.2 hd44.1 (by norm_num)) (imul_nx (-12612061/5000000000) (12612061/5000000000) pt286.1 hd44.2 (by norm_num)) (by norm_num))
  have hr44 : (-43264631/1000000000) ≤ rr 44 σ t ∧ rr 44 σ t ≤ (-401227217/10000000000) := imul_px (-43264631/1000000000) (-401227217/10000000000) hp44 hc44 (by norm_num)
  have hi44 : (-1428590663/10000000000) ≤ ii 44 σ t ∧ ii 44 σ t ≤ (-350046503/2500000000) := imul_px (-1428590663/10000000000) (-350046503/2500000000) hp44 hs44 (by norm_num)
  have hS44 : (-49356477133/10000000000) ≤ SR 44 σ t ∧ SR 44 σ t ≤ (-47811366327/10000000000) := SR_step 43 hS43 hr44 (by norm_num)
  have hI44 : (-914454583/10000000000) ≤ SI 44 σ t ∧ SI 44 σ t ≤ (161421907/2500000000) := SI_step 43 hI43 hi44 (by norm_num)
  have hL45 := logb45
  have hp45 : (1213857/8388608) ≤ (((45:ℕ)):ℝ)^(-σ) ∧ (((45:ℕ)):ℝ)^(-σ) ≤ (308011/2097152) := rpow_mid 45 (by norm_num) rp242 rp243 h1 h2
  have hx45 : (1164729/262144) ≤ t * Real.log (((45:ℕ)):ℝ) ∧ t * Real.log (((45:ℕ)):ℝ) ≤ (1169479/262144) := imul_nn (1164729/262144) (1169479/262144) hT hL45 (by norm_num)
  have hd45 := dtrig _ (4559/1024) (2375/262144) (by norm_num) hx45
  have hc45 : (-1330339223/5000000000) ≤ Real.cos (t * Real.log (((45:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((45:ℕ)):ℝ)) ≤ (-2485476003/10000000000) := cos_encl2 _ (4559/1024) (isub (-1330339223/5000000000) (-2485476003/10000000000) (imul_py (-2573130027/10000000000) (-1286512211/5000000000) pt287.1 hd45.1 (by norm_num)) (imul_nx (-87548419/10000000000) (87548419/10000000000) pt287.2 hd45.2 (by norm_num)) (by norm_num))
  have hs45 : (-968659343/1000000000) ≤ Real.sin (t * Real.log (((45:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((45:ℕ)):ℝ)) ≤ (-2409893051/2500000000) := sin_encl2 _ (4559/1024) (iadd (-968659343/1000000000) (-2409893051/2500000000) (imul_py (-9663281113/10000000000) (-9662884521/10000000000) pt287.2 hd45.1 (by norm_num)) (imul_nx (-23312317/10000000000) (23312317/10000000000) pt287.1 hd45.2 (by norm_num)) (by norm_num))
  have hr45 : (-48847093/1250000000) ≤ rr 45 σ t ∧ rr 45 σ t ≤ (-35965591/1000000000) := imul_px (-48847093/1250000000) (-35965591/1000000000) hp45 hc45 (by norm_num)
  have hi45 : (-284536107/2000000000) ≤ ii 45 σ t ∧ ii 45 σ t ≤ (-1394875311/10000000000) := imul_px (-284536107/2000000000) (-1394875311/10000000000) hp45 hs45 (by norm_num)
  have hS45 : (-49747253877/10000000000) ≤ SR 45 σ t ∧ SR 45 σ t ≤ (-48171022237/10000000000) := SR_step 44 hS44 hr45 (by norm_num)
  have hI45 : (-1168567559/5000000000) ≤ SI 45 σ t ∧ SI 45 σ t ≤ (-749187683/10000000000) := SI_step 44 hI44 hi45 (by norm_num)
  have hL46 := logb46
  have hp46 : (4689/32768) ≤ (((46:ℕ)):ℝ)^(-σ) ∧ (((46:ℕ)):ℝ)^(-σ) ≤ (609237/4194304) := rpow_mid 46 (by norm_num) rp296 rp297 h1 h2
  have hx46 : (4685445/1048576) ≤ t * Real.log (((46:ℕ)):ℝ) ∧ t * Real.log (((46:ℕ)):ℝ) ≤ (4704635/1048576) := imul_nn (4685445/1048576) (4704635/1048576) hT hL46 (by norm_num)
  have hd46 := dtrig _ (4585/1024) (9595/1048576) (by norm_num) hx46
  have hc46 : (-241596343/1000000000) ≤ Real.cos (t * Real.log (((46:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((46:ℕ)):ℝ)) ≤ (-1118939833/5000000000) := cos_encl2 _ (4585/1024) (isub (-241596343/1000000000) (-1118939833/5000000000) (imul_py (-2326970259/10000000000) (-2326872837/10000000000) pt288.1 hd46.1 (by norm_num)) (imul_nx (-88993171/10000000000) (88993171/10000000000) pt288.2 hd46.2 (by norm_num)) (by norm_num))
  have hs46 : (-4873392857/5000000000) ≤ Real.sin (t * Real.log (((46:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((46:ℕ)):ℝ)) ≤ (-4851896319/5000000000) := sin_encl2 _ (4585/1024) (iadd (-4873392857/5000000000) (-4851896319/5000000000) (imul_py (-243137319/250000000) (-1215635699/1250000000) pt288.2 hd46.1 (by norm_num)) (imul_nx (-10646477/5000000000) (10646477/5000000000) pt288.1 hd46.2 (by norm_num)) (by norm_num))
  have hr46 : (-350926951/10000000000) ≤ rr 46 σ t ∧ rr 46 σ t ≤ (-10007303/312500000) := imul_px (-350926951/10000000000) (-10007303/312500000) hp46 hc46 (by norm_num)
  have hi46 : (-707876979/5000000000) ≤ ii 46 σ t ∧ ii 46 σ t ≤ (-11108663/80000000) := imul_px (-707876979/5000000000) (-11108663/80000000) hp46 hs46 (by norm_num)
  have hS46 : (-12524545207/2500000000) ≤ SR 46 σ t ∧ SR 46 σ t ≤ (-48491255933/10000000000) := SR_step 45 hS45 hr46 (by norm_num)
  have hI46 : (-938222269/2500000000) ≤ SI 46 σ t ∧ SI 46 σ t ≤ (-1068885279/5000000000) := SI_step 45 hI45 hi46 (by norm_num)
  have e1 := imul_nx (23866790029/10000000000) (6213348599/2500000000) hM hS46 (by norm_num)
  have e2 := imul_px (-2198958443/5000000000) (-2495179073/10000000000) hT hI46 (by norm_num)
  have e3 := icmul (-8071319873/5000000000) (-230167969/156250000) (((46:ℕ)):ℝ) (by positivity) hr46 (by norm_num)
  have hPR : (3326233397/10000000000) ≤ PRe 46 σ t ∧ PRe 46 σ t ≤ (7627465307/10000000000) := iadd (3326233397/10000000000) (7627465307/10000000000) (iadd (19468873143/10000000000) (22358215323/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-29354402829/5000000000) (-7074798473/1250000000) hT hS46 (by norm_num)
  have f2 := imul_nx (526091973/5000000000) (116361551/625000000) hM hI46 (by norm_num)
  have f3 := icmul (-16281170517/2500000000) (-255499249/40000000) (((46:ℕ)):ℝ) (by positivity) hi46 (by norm_num)
  have hPI : (206513861/625000000) ≤ PIm 46 σ t ∧ PIm 46 σ t ≤ (3737055169/5000000000) := isub (206513861/625000000) (3737055169/5000000000) (isub (-30285295237/5000000000) (-5765057173/1000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3326233397/10000000000)^2 ≤ PRe 46 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (206513861/625000000)^2 ≤ PIm 46 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 46 σ t (129/256) (65/128) (75/64) (609237/4194304) (3326233397/10000000000) (206513861/625000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp46.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx4 (σ t : ℝ) (h1 : (65/128) ≤ σ) (h2 : σ ≤ (131/256)) (h3 : (93/80) ≤ t) (h4 : t ≤ (747/640)) : ZC σ t := by
  refine ⟨39, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (93/80) ≤ t ∧ t ≤ (747/640) := ⟨h3, h4⟩
  have hM : (-63/128) ≤ σ - 1 ∧ σ - 1 ≤ (-125/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2941827/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11799217/16777216) := rpow_mid 2 (by norm_num) rp298 rp299 h1 h2
  have hx2 : (844925/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (848771/1048576) := imul_nn (844925/1048576) (848771/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (827/1024) (1923/1048576) (by norm_num) hx2
  have hc2 : (6898958871/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3462737897/5000000000) := cos_encl2 _ (827/1024) (isub (6898958871/10000000000) (3462737897/5000000000) (imul_nn (21600661/31250000) (1382444629/2000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-13252649/10000000000) (13252649/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3606866577/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3619549089/5000000000) := sin_encl2 _ (827/1024) (iadd (3606866577/5000000000) (3619549089/5000000000) (imul_nn (7226409589/10000000000) (7226421743/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-2535287/2000000000) (2535287/2000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2419417319/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (304412811/625000000) := imul_nn (2419417319/5000000000) (304412811/625000000) hp2 hc2 (by norm_num)
  have hi2 : (252980649/500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2545585939/5000000000) := imul_nn (252980649/500000000) (2545585939/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (7419417319/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (929412811/625000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (252980649/500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2545585939/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4781211/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (300111/524288) := rpow_mid 3 (by norm_num) rp300 rp301 h1 h2
  have hx3 : (669587/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (672365/524288) := imul_nn (669587/524288) (672365/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2621/2048) (1389/524288) (by norm_num) hx3
  have hc3 : (568764209/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (144729471/500000000) := cos_encl2 _ (2621/2048) (isub (568764209/2000000000) (144729471/500000000) (imul_nn (2869200197/10000000000) (717302567/2500000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-1586197/625000000) (1586197/625000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9571907353/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9587143813/10000000000) := sin_encl2 _ (2621/2048) (iadd (9571907353/10000000000) (9587143813/10000000000) (imul_nn (9579508773/10000000000) (9579542393/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-380071/500000000) (380071/500000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1620877797/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (828455091/5000000000) := imul_nn (1620877797/10000000000) (828455091/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (5455649939/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5487837443/10000000000) := imul_nn (5455649939/10000000000) (5487837443/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (3291942487/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8263757579/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (10515262919/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10579009321/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2063357/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8298249/16777216) := rpow_mid 4 (by norm_num) rp302 rp303 h1 h2
  have hx4 : (1689703/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1696665/1048576) := imul_nn (1689703/1048576) (1696665/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3307/2048) (3481/1048576) (by norm_num) hx4
  have hc4 : (-472521543/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-203094213/5000000000) := cos_encl2 _ (3307/2048) (isub (-472521543/10000000000) (-203094213/5000000000) (imul_py (-109839049/2500000000) (-439353773/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-33165347/10000000000) (33165347/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (2497207511/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4995901097/5000000000) := sin_encl2 _ (3307/2048) (iadd (2497207511/2500000000) (4995901097/5000000000) (imul_nn (9990288593/10000000000) (1998068729/2000000000) pt6.2 hd4.1 (by norm_num)) (imul_nx (-1458549/10000000000) (1458549/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-116857929/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-6244419/312500000) := imul_px (-116857929/5000000000) (-6244419/312500000) hp4 hc4 (by norm_num)
  have hi4 : (4913931463/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (308880443/625000000) := imul_nn (4913931463/10000000000) (308880443/625000000) hp4 hs4 (by norm_num)
  have hS4 : (16225996577/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2612431/1600000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (7714597191/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (15521096409/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1840703/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1852313/4194304) := rpow_mid 5 (by norm_num) rp304 rp305 h1 h2
  have hx5 : (1961369/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1969767/1048576) := imul_nn (1961369/1048576) (1969767/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3839/2048) (4199/1048576) (by norm_num) hx5
  have hc5 : (-94652753/312500000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2952440091/10000000000) := cos_encl2 _ (3839/2048) (isub (-94652753/312500000) (-2952440091/10000000000) (imul_py (-747669021/2500000000) (-2990652103/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-9553003/2500000000) (9553003/2500000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2382566659/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9554295343/10000000000) := sin_encl2 _ (3839/2048) (iadd (2382566659/2500000000) (9554295343/10000000000) (imul_nn (4771121367/5000000000) (1908463849/2000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-5988049/5000000000) (5988049/5000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-1337635231/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-40490667/312500000) := imul_px (-1337635231/10000000000) (-40490667/312500000) hp5 hc5 (by norm_num)
  have hi5 : (418243179/1000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (843884729/2000000000) := imul_nn (418243179/1000000000) (843884729/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (7444180673/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (7515996203/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (4902906543/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9870260027/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6706951/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6754063/16777216) := rpow_mid 6 (by norm_num) rp306 rp307 h1 h2
  have hx6 : (545917/262144) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (548227/262144) := imul_nn (545917/262144) (548227/262144) hT hL6 (by norm_num)
  have hd6 := dtrig _ (2137/1024) (1155/262144) (by norm_num) hx6
  have hc6 : (-1243348397/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4896704479/10000000000) := cos_encl2 _ (2137/1024) (isub (-1243348397/2500000000) (-4896704479/10000000000) (imul_py (-987014597/2000000000) (-2467512541/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-38320603/10000000000) (38320603/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (8675588319/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (217979009/250000000) := sin_encl2 _ (2137/1024) (iadd (8675588319/10000000000) (217979009/250000000) (imul_nn (8697332129/10000000000) (173948331/200000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-2174381/1000000000) (2174381/1000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-2002156593/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-97876659/500000000) := imul_px (-2002156593/10000000000) (-97876659/500000000) hp6 hc6 (by norm_num)
  have hi6 : (3468200311/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (351010313/1000000000) := imul_nn (3468200311/10000000000) (351010313/1000000000) hp6 hs6 (by norm_num)
  have hS6 : (12886204753/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (6537229613/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (23079826483/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1453163949/625000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6198223/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3122761/8388608) := rpow_mid 7 (by norm_num) rp308 rp309 h1 h2
  have hx7 : (1185919/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1190785/524288) := imul_nn (1185919/524288) (1190785/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2321/1024) (2433/524288) (by norm_num) hx7
  have hc7 : (-3222827581/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-6374349741/10000000000) := cos_encl2 _ (2321/1024) (isub (-3222827581/5000000000) (-6374349741/10000000000) (imul_py (-3205018481/5000000000) (-6409967941/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-178091/50000000) (178091/50000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (3822774493/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (3852562101/5000000000) := sin_encl2 _ (2321/1024) (iadd (3822774493/5000000000) (3852562101/5000000000) (imul_nn (7675295271/10000000000) (7675377917/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-5949257/2000000000) (5949257/2000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-2399473257/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-2354958127/10000000000) := imul_px (-2399473257/10000000000) (-2354958127/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2824593637/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2868325873/10000000000) := imul_nn (2824593637/10000000000) (2868325873/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1310841437/1250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (10719501099/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (647610503/250000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (26118949057/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5788841/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5836059/16777216) := rpow_mid 8 (by norm_num) rp310 rp311 h1 h2
  have hx8 : (316847/131072) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (318161/131072) := imul_nn (316847/131072) (318161/131072) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4961/2048) (657/131072) (by norm_num) hx8
  have hc8 : (-7556159147/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7490019261/10000000000) := cos_encl2 _ (4961/2048) (isub (-7556159147/10000000000) (-7490019261/10000000000) (imul_py (-376156823/500000000) (-1880760487/2500000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-33022687/10000000000) (33022687/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (6550258561/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (3312880477/5000000000) := sin_encl2 _ (4961/2048) (iadd (6550258561/10000000000) (3312880477/5000000000) (imul_nn (52703747/80000000) (329402557/500000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-18854907/5000000000) (18854907/5000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1314228493/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2584369813/10000000000) := imul_px (-1314228493/5000000000) (-2584369813/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (2260113079/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (288101523/1250000000) := imul_nn (2260113079/10000000000) (288101523/1250000000) hp8 hs8 (by norm_num)
  have hS8 : (785827451/1000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (4067565643/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (28164533199/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (28423761241/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1362561/4194304) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5497229/16777216) := rpow_mid 9 (by norm_num) rp312 rp313 h1 h2
  have hx9 : (2678349/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2689459/1048576) := imul_nn (2678349/1048576) (2689459/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (2621/1024) (5555/1048576) (by norm_num) hx9
  have hc9 : (-1676529699/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-416214363/500000000) := cos_encl2 _ (2621/1024) (isub (-1676529699/2000000000) (-416214363/500000000) (imul_py (-8353526489/10000000000) (-4176704633/5000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-14561003/5000000000) (14561003/5000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (2726406493/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (5541398429/10000000000) := sin_encl2 _ (2621/1024) (iadd (2726406493/5000000000) (5541398429/10000000000) (imul_nn (5497067137/10000000000) (2748572139/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-44254151/10000000000) (44254151/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2746661807/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2704226773/10000000000) := imul_px (-2746661807/10000000000) (-2704226773/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (1771400049/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (72627869/400000000) := imul_nn (1771400049/10000000000) (72627869/400000000) hp9 hs9 (by norm_num)
  have hS9 : (5111612703/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (5430904513/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (467748957/156250000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (15119728983/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5164175/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2605419/8388608) := rpow_mid 10 (by norm_num) rp314 rp315 h1 h2
  have hx10 : (2806733/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2818099/1048576) := imul_nn (2806733/1048576) (2818099/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5493/2048) (5683/1048576) (by norm_num) hx10
  have hc10 : (-8986939119/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-4469368993/5000000000) := cos_encl2 _ (5493/2048) (isub (-8986939119/10000000000) (-4469368993/5000000000) (imul_py (-8962904371/10000000000) (-4481386367/5000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-6008687/2500000000) (6008687/2500000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (4386033663/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (4483251859/10000000000) := sin_encl2 _ (5493/2048) (iadd (4386033663/10000000000) (4483251859/10000000000) (imul_nn (886922039/2000000000) (4434675327/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-12144133/2500000000) (12144133/2500000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2791254751/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2751422359/10000000000) := imul_px (-2791254751/10000000000) (-2751422359/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (135005983/1000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1392453859/10000000000) := imul_nn (135005983/1000000000) (1392453859/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (36255593/156250000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1339741077/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (15642996539/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1265276473/400000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4918351/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4964641/16777216) := rpow_mid 11 (by norm_num) rp316 rp317 h1 h2
  have hx11 : (730633/262144) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (733687/262144) := imul_nn (730633/262144) (733687/262144) hT hL11 (by norm_num)
  have hd11 := dtrig _ (715/256) (1527/262144) (by norm_num) hx11
  have hc11 : (-1883667093/2000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-234459469/250000000) := cos_encl2 _ (715/256) (isub (-1883667093/2000000000) (-234459469/250000000) (imul_py (-4699218419/5000000000) (-9398277387/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-19898627/10000000000) (19898627/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (13129859/39062500) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (694158891/2000000000) := sin_encl2 _ (715/256) (iadd (13129859/39062500) (694158891/2000000000) (imul_nn (3415990201/10000000000) (1708024079/5000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-54746297/10000000000) (54746297/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-1393516493/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-549866659/2000000000) := imul_px (-1393516493/5000000000) (-549866659/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (492685357/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (256765611/2500000000) := imul_nn (492685357/5000000000) (256765611/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (-233337517/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (-69851141/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2016960237/625000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (32658974269/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4704163/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1187513/4194304) := rpow_mid 12 (by norm_num) rp318 rp319 h1 h2
  have hx12 : (3029025/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (3041247/1048576) := imul_nn (3029025/1048576) (3041247/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (741/256) (6111/1048576) (by norm_num) hx12
  have hc12 : (-4855302523/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9681935441/10000000000) := cos_encl2 _ (741/256) (isub (-4855302523/5000000000) (-9681935441/10000000000) (imul_py (-9696352577/10000000000) (-969618791/1000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-14252469/10000000000) (14252469/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (2389005583/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (156379121/625000000) := sin_encl2 _ (741/256) (iadd (2389005583/10000000000) (156379121/625000000) (imul_nn (2445514993/10000000000) (1222778263/5000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-5650941/1000000000) (5650941/1000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-687329157/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-542943507/2000000000) := imul_px (-687329157/2500000000) (-542943507/2000000000) hp12 hc12 (by norm_num)
  have hi12 : (66985319/1000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (2767179/39062500) := imul_nn (66985319/1000000000) (2767179/39062500) hp12 hs12 (by norm_num)
  have hS12 : (-1607995831/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-696142169/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (16470608491/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (33367372093/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (282211/1048576) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2280425/8388608) := rpow_mid 13 (by norm_num) rp320 rp321 h1 h2
  have hx13 : (3126595/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3139261/1048576) := imul_nn (3126595/1048576) (3139261/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (6119/2048) (6333/1048576) (by norm_num) hx13
  have hc13 : (-9891213577/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1974505733/2000000000) := cos_encl2 _ (6119/2048) (isub (-9891213577/10000000000) (-1974505733/2000000000) (imul_py (-4940980619/5000000000) (-2470445251/2500000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-9252339/10000000000) (9252339/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (368057351/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (795811959/5000000000) := sin_encl2 _ (6119/2048) (iadd (368057351/2500000000) (795811959/5000000000) (imul_nn (153191269/1000000000) (191492579/1250000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-29841643/5000000000) (29841643/5000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2688905087/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2657066523/10000000000) := imul_px (-2688905087/10000000000) (-2657066523/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (12382249/312500000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (432679531/10000000000) := imul_nn (12382249/312500000) (432679531/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-5904896749/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-5441635199/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (666748979/200000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (4225006453/1250000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1086837/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4392401/16777216) := rpow_mid 14 (by norm_num) rp322 rp323 h1 h2
  have hx14 : (1608465/524288) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1615087/524288) := imul_nn (1608465/524288) (1615087/524288) hT hL14 (by norm_num)
  have hd14 := dtrig _ (787/256) (3311/524288) (by norm_num) hx14
  have hc14 : (-998156397/1000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-997286181/1000000000) := cos_encl2 _ (787/256) (isub (-998156397/1000000000) (-997286181/1000000000) (imul_py (-997731237/1000000000) (-997711341/1000000000) pt36.1 hd14.1 (by norm_num)) (imul_px (-10629/25000000) (10629/25000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (610206979/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (736238477/10000000000) := sin_encl2 _ (787/256) (iadd (610206979/10000000000) (736238477/10000000000) (imul_nn (134643203/2000000000) (673229441/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-15752259/2500000000) (15752259/2500000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-2613248323/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-1292094613/5000000000) := imul_px (-2613248323/10000000000) (-1292094613/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (79059067/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (192752757/10000000000) := imul_nn (79059067/5000000000) (192752757/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-532384067/625000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-321032977/400000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (8373891771/2500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (33992804381/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4196543/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (530147/2097152) := rpow_mid 15 (by norm_num) rp324 rp325 h1 h2
  have hx15 : (1650349/524288) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1657171/524288) := imul_nn (1650349/524288) (1657171/524288) hT hL15 (by norm_num)
  have hd15 := dtrig _ (1615/512) (3411/524288) (by norm_num) hx15
  have hc15 : (-625001221/625000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-2499538723/2500000000) := cos_encl2 _ (1615/512) (isub (-625001221/625000000) (-2499538723/2500000000) (imul_py (-399967721/400000000) (-9998981403/10000000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-826511/10000000000) (826511/10000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (-192093209/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-12396339/2000000000) := sin_encl2 _ (1615/512) (iadd (-192093209/10000000000) (-12396339/2000000000) (imul_py (-127038797/10000000000) (-127036107/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_nx (-16263603/2500000000) (16263603/2500000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-631985707/2500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-39076141/156250000) := imul_px (-631985707/2500000000) (-39076141/156250000) hp15 hc15 (by norm_num)
  have hi15 : (-48559971/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-3100739/2000000000) := imul_px (-48559971/10000000000) (-3100739/2000000000) hp15 hs15 (by norm_num)
  have hS15 : (-110460879/100000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-10526697449/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (33447007113/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (16988650343/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4060213/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (4104431/16777216) := rpow_mid 16 (by norm_num) rp326 rp327 h1 h2
  have hx16 : (1689703/524288) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (1696665/524288) := imul_nn (1689703/524288) (1696665/524288) hT hL16 (by norm_num)
  have hd16 := dtrig _ (3307/1024) (3481/524288) (by norm_num) hx16
  have hc16 : (-2491805447/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-4977672551/5000000000) := cos_encl2 _ (3307/1024) (isub (-2491805447/2500000000) (-4977672551/5000000000) (imul_py (-9961393227/10000000000) (-9961173663/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_nx (-5828561/10000000000) (5828561/10000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-944002353/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-12682907/156250000) := sin_encl2 _ (3307/1024) (iadd (-944002353/10000000000) (-12682907/156250000) (imul_py (-219465969/2500000000) (-35113781/400000000) pt42.2 hd16.1 (by norm_num)) (imul_nx (-66138477/10000000000) (66138477/10000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-2438412553/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-2409268713/10000000000) := imul_px (-2438412553/10000000000) (-2409268713/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (-230943711/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-98219497/5000000000) := imul_px (-230943711/10000000000) (-98219497/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (-13484500453/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-6467983081/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (16608031701/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (8445215423/2500000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (984047/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1989999/8388608) := rpow_mid 17 (by norm_num) rp328 rp329 h1 h2
  have hx17 : (107925/32768) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (108363/32768) := imul_nn (107925/32768) (108363/32768) hT hL17 (by norm_num)
  have hd17 := dtrig _ (6759/2048) (219/32768) (by norm_num) hx17
  have hc17 : (-9884897161/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-1232944071/1250000000) := cos_encl2 _ (6759/2048) (isub (-9884897161/10000000000) (-1232944071/1250000000) (imul_py (-987433513/1000000000) (-9874114599/10000000000) pt45.1 hd17.1 (by norm_num)) (imul_nx (-10562031/10000000000) (10562031/10000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-329268703/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-1514320951/10000000000) := sin_encl2 _ (6759/2048) (iadd (-329268703/2000000000) (-1514320951/10000000000) (imul_py (-1580349881/10000000000) (-316062917/2000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-32996817/5000000000) (32996817/5000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-1172479121/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-289267281/1250000000) := imul_px (-1172479121/5000000000) (-289267281/1250000000) hp17 hc17 (by norm_num)
  have hi17 : (-390556091/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-177641271/5000000000) := imul_px (-390556091/10000000000) (-177641271/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (-3165891739/2000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-1525010441/1000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (32825507311/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (668511583/200000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (1911363/8388608) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (483267/2097152) := rpow_mid 18 (by norm_num) rp330 rp331 h1 h2
  have hx18 : (3522997/1048576) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (3537483/1048576) := imul_nn (3522997/1048576) (3537483/1048576) hT hL18 (by norm_num)
  have hd18 := dtrig _ (6895/2048) (7243/1048576) (by norm_num) hx18
  have hc18 : (-9763121427/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9732052549/10000000000) := cos_encl2 _ (6895/2048) (isub (-9763121427/10000000000) (-9732052549/10000000000) (imul_py (-4873851631/5000000000) (-4873735357/5000000000) pt48.1 hd18.1 (by norm_num)) (imul_nx (-3083633/2000000000) (3083633/2000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-2299434301/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-2164717247/10000000000) := sin_encl2 _ (6895/2048) (iadd (-2299434301/10000000000) (-2164717247/10000000000) (imul_py (-174383/781250) (-558012287/2500000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-67331901/10000000000) (67331901/10000000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-2249810411/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-221746983/1000000000) := imul_px (-2249810411/10000000000) (-221746983/1000000000) hp18 hc18 (by norm_num)
  have hi18 : (-264940433/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-493235641/10000000000) := imul_px (-264940433/5000000000) (-493235641/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (-9039634553/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-109172339/62500000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (6459125289/2000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (32932343509/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3718411/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3761431/16777216) := rpow_mid 19 (by norm_num) rp332 rp333 h1 h2
  have hx19 : (3588921/1048576) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (3603655/1048576) := imul_nn (3588921/1048576) (3603655/1048576) hT hL19 (by norm_num)
  have hd19 := dtrig _ (439/128) (7367/1048576) (by norm_num) hx19
  have hc19 : (-2401957773/2500000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-74747427/78125000) := cos_encl2 _ (439/128) (isub (-2401957773/2500000000) (-74747427/78125000) (imul_py (-9587869191/10000000000) (-9587632557/10000000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-19961901/10000000000) (19961901/10000000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-363577841/1250000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2773829259/10000000000) := sin_encl2 _ (439/128) (iadd (-363577841/1250000000) (-2773829259/10000000000) (imul_py (-2774669/9765625) (-2841190931/10000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-8420209/1250000000) (8420209/1250000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-538515951/2500000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-106026327/500000000) := imul_px (-538515951/2500000000) (-106026327/500000000) hp19 hc19 (by norm_num)
  have hi19 : (-130421921/2000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-307388223/5000000000) := imul_px (-130421921/2000000000) (-307388223/5000000000) hp19 hs19 (by norm_num)
  have hS19 : (-2023333291/1000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-979405039/500000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (791087921/250000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (32317567063/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3622081/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3664721/16777216) := rpow_mid 20 (by norm_num) rp334 rp335 h1 h2
  have hx20 : (1825853/524288) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (1833411/524288) := imul_nn (1825853/524288) (1833411/524288) hT hL20 (by norm_num)
  have hd20 := dtrig _ (7147/2048) (3779/524288) (by norm_num) hx20
  have hc20 : (-9424633483/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-9375208179/10000000000) := cos_encl2 _ (7147/2048) (isub (-9424633483/10000000000) (-9375208179/10000000000) (imul_py (-9400042923/10000000000) (-9399798739/10000000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-153691/62500000) (153691/62500000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-869845113/2500000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-835945811/2500000000) := sin_encl2 _ (7147/2048) (iadd (-869845113/2500000000) (-835945811/2500000000) (imul_py (-42645327/125000000) (-26652637/78125000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-16938573/2500000000) (16938573/2500000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-1029332049/5000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-80961617/400000000) := imul_px (-1029332049/5000000000) (-80961617/400000000) hp20 hc20 (by norm_num)
  have hi20 : (-760016359/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-360949449/5000000000) := imul_px (-760016359/10000000000) (-360949449/5000000000) hp20 hs20 (by norm_num)
  have hS20 : (-1393249813/625000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-4322428241/2000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (30883500481/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (6319133633/2000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3532769/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1787519/8388608) := rpow_mid 21 (by norm_num) rp336 rp337 h1 h2
  have hx21 : (3711167/1048576) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (3726145/1048576) := imul_nn (3711167/1048576) (3726145/1048576) hT hL21 (by norm_num)
  have hd21 := dtrig _ (7263/2048) (7489/1048576) (by norm_num) hx21
  have hc21 : (-2304990691/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9163473199/10000000000) := cos_encl2 _ (7263/2048) (isub (-2304990691/2500000000) (-9163473199/10000000000) (imul_py (-9191835199/10000000000) (-2297900191/2500000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-5625513/2000000000) (5625513/2000000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-250246467/625000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-193627281/500000000) := sin_encl2 _ (7263/2048) (iadd (-250246467/625000000) (-193627281/500000000) (imul_py (-3938294769/10000000000) (-3938194323/10000000000) pt57.2 hd21.1 (by norm_num)) (imul_nx (-65648703/10000000000) (65648703/10000000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-245583931/1250000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-241193429/1250000000) := imul_px (-245583931/1250000000) (-241193429/1250000000) hp21 hc21 (by norm_num)
  have hi21 : (-853195791/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-815439767/10000000000) := imul_px (-853195791/10000000000) (-815439767/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-3032083557/1250000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-23541688637/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (3003030469/1000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (15390114199/5000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3449663/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (1745787/8388608) := rpow_mid 22 (by norm_num) rp338 rp339 h1 h2
  have hx22 : (1883943/524288) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (1891545/524288) := imul_nn (1883943/524288) (1891545/524288) hT hL22 (by norm_num)
  have hd22 := dtrig _ (3687/1024) (3801/524288) (by norm_num) hx22
  have hc22 : (-8997109809/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-8932634051/10000000000) := cos_encl2 _ (3687/1024) (isub (-8997109809/10000000000) (-8932634051/10000000000) (imul_py (-8964989731/10000000000) (-8964754129/10000000000) pt60.1 hd22.1 (by norm_num)) (imul_nx (-16060039/5000000000) (16060039/5000000000) pt60.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-1123863197/2500000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-1091336753/2500000000) := sin_encl2 _ (3687/1024) (iadd (-1123863197/2500000000) (-1091336753/2500000000) (imul_py (-4430458117/10000000000) (-4430341683/10000000000) pt60.2 hd22.1 (by norm_num)) (imul_nx (-64994671/10000000000) (64994671/10000000000) pt60.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-1872424763/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-918345963/5000000000) := imul_px (-1872424763/10000000000) (-918345963/5000000000) hp22 hc22 (by norm_num)
  have hi22 : (-233891697/2500000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-897584919/10000000000) := imul_px (-233891697/2500000000) (-897584919/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-26129093219/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-25378380563/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (14547368951/5000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (29882643479/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (210755/1048576) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (3413641/16777216) := rpow_mid 23 (by norm_num) rp340 rp341 h1 h2
  have hx23 : (955509/262144) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (959371/262144) := imul_nn (955509/262144) (959371/262144) hT hL23 (by norm_num)
  have hd23 := dtrig _ (935/256) (1931/262144) (by norm_num) hx23
  have hc23 : (-2189946057/2500000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-108594137/125000000) := cos_encl2 _ (935/256) (isub (-2189946057/2500000000) (-108594137/125000000) (imul_py (-4361887967/5000000000) (-4361769627/5000000000) pt63.1 hd23.1 (by norm_num)) (imul_nx (-18004147/5000000000) (18004147/5000000000) pt63.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-309536697/625000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-4823932713/10000000000) := sin_encl2 _ (935/256) (iadd (-309536697/625000000) (-4823932713/10000000000) (imul_py (-1222081561/2500000000) (-4888193621/10000000000) pt63.2 hd23.1 (by norm_num)) (imul_nx (-16065227/2500000000) (16065227/2500000000) pt63.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-222792913/1250000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-1746121013/10000000000) := imul_px (-222792913/1250000000) (-1746121013/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-503848629/5000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-969570101/10000000000) := imul_px (-503848629/5000000000) (-969570101/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (-27911436523/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-3390562697/1250000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (7021760161/2500000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (14456536689/5000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3299435/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (208791/1048576) := rpow_mid 24 (by norm_num) rp342 rp343 h1 h2
  have hx24 : (3873951/1048576) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (3890017/1048576) := imul_nn (3873951/1048576) (3890017/1048576) hT hL24 (by norm_num)
  have hd24 := dtrig _ (3791/1024) (8033/1048576) (by norm_num) hx24
  have hc24 : (-1702065417/2000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (-263394359/312500000) := cos_encl2 _ (3791/1024) (isub (-1702065417/2000000000) (-263394359/312500000) (imul_py (-1693919511/2000000000) (-4234674509/5000000000) pt66.1 hd24.1 (by norm_num)) (imul_nx (-4072953/1000000000) (4072953/1000000000) pt66.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24 : (-2690727259/5000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (-5251529603/10000000000) := sin_encl2 _ (3791/1024) (iadd (-2690727259/5000000000) (-5251529603/10000000000) (imul_py (-5316570067/10000000000) (-2658207027/5000000000) pt66.2 hd24.1 (by norm_num)) (imul_nx (-64884451/10000000000) (64884451/10000000000) pt66.1 hd24.2 (by norm_num)) (by norm_num))
  have hr24 : (-211820567/1250000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (-66303449/400000000) := imul_px (-211820567/1250000000) (-66303449/400000000) hp24 hc24 (by norm_num)
  have hi24 : (-535773883/5000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (-516387241/5000000000) := imul_px (-535773883/5000000000) (-516387241/5000000000) hp24 hs24 (by norm_num)
  have hS24 : (-29606001059/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (-28782087801/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (13507746439/5000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (1742518681/625000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (3231227/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (3272117/16777216) := rpow_mid 25 (by norm_num) rp344 rp345 h1 h2
  have hx25 : (3923711/1048576) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (3939585/1048576) := imul_nn (3923711/1048576) (3939585/1048576) hT hL25 (by norm_num)
  have hd25 := dtrig _ (7679/2048) (7937/1048576) (by norm_num) hx25
  have hc25 : (-1650323271/2000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (-408245767/500000000) := cos_encl2 _ (7679/2048) (isub (-1650323271/2000000000) (-408245767/500000000) (imul_py (-4104191711/5000000000) (-8208148273/10000000000) pt69.1 hd25.1 (by norm_num)) (imul_nx (-43232933/10000000000) (43232933/10000000000) pt69.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25 : (-5773737693/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (-2824655211/5000000000) := sin_encl2 _ (7679/2048) (iadd (-5773737693/10000000000) (-2824655211/5000000000) (imul_py (-5711605869/10000000000) (-2855721123/5000000000) pt69.2 hd25.1 (by norm_num)) (imul_nx (-3883239/625000000) (3883239/625000000) pt69.1 hd25.2 (by norm_num)) (by norm_num))
  have hr25 : (-804670279/5000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (-1572531157/10000000000) := imul_px (-804670279/5000000000) (-1572531157/10000000000) hp25 hc25 (by norm_num)
  have hi25 : (-1126071529/10000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (-544017683/5000000000) := imul_px (-1126071529/10000000000) (-544017683/5000000000) hp25 hs25 (by norm_num)
  have hS25 : (-31215341617/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (-15177309479/5000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (25889421349/10000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (2679226353/1000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (3167023/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (400949/2097152) := rpow_mid 26 (by norm_num) rp346 rp347 h1 h2
  have hx26 : (62055/16384) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (62313/16384) := imul_nn (62055/16384) (62313/16384) hT hL26 (by norm_num)
  have hd26 := dtrig _ (7773/2048) (129/16384) (by norm_num) hx26
  have hc26 : (-319422621/400000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-7889542489/10000000000) := cos_encl2 _ (7773/2048) (isub (-319422621/400000000) (-7889542489/10000000000) (imul_py (-7937677027/10000000000) (-7937430987/10000000000) pt72.1 hd26.1 (by norm_num)) (imul_nx (-23944249/5000000000) (23944249/5000000000) pt72.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26 : (-3072353993/5000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (-6019524299/10000000000) := sin_encl2 _ (7773/2048) (iadd (-3072353993/5000000000) (-6019524299/10000000000) (imul_py (-3041105203/5000000000) (-6082021879/10000000000) pt72.2 hd26.1 (by norm_num)) (imul_nx (-3124879/500000000) (3124879/500000000) pt72.1 hd26.2 (by norm_num)) (by norm_num))
  have hr26 : (-305347873/2000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-744651631/5000000000) := imul_px (-305347873/2000000000) (-744651631/5000000000) hp26 hc26 (by norm_num)
  have hi26 : (-146848829/1250000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (-1136301273/10000000000) := imul_px (-146848829/1250000000) (-1136301273/10000000000) hp26 hs26 (by norm_num)
  have hS26 : (-16371040491/5000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (-1592196111/500000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (24714630717/10000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (25655962257/10000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (1553223/8388608) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (196669/1048576) := rpow_mid 27 (by norm_num) rp348 rp349 h1 h2
  have hx27 : (1004381/262144) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (1008547/262144) := imul_nn (1004381/262144) (1008547/262144) hT hL27 (by norm_num)
  have hd27 := dtrig _ (7863/2048) (2083/262144) (by norm_num) hx27
  have hc27 : (-7713868601/10000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-761151961/1000000000) := cos_encl2 _ (7863/2048) (isub (-7713868601/10000000000) (-761151961/1000000000) (imul_py (-3831407531/5000000000) (-7662573149/10000000000) pt75.1 hd27.1 (by norm_num)) (imul_nx (-51053539/10000000000) (51053539/10000000000) pt75.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27 : (-6485938671/10000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (-1272791631/2000000000) := sin_encl2 _ (7863/2048) (iadd (-6485938671/10000000000) (-1272791631/2000000000) (imul_py (-803131229/1250000000) (-3212423497/5000000000) pt75.2 hd27.1 (by norm_num)) (imul_nx (-60888839/10000000000) (60888839/10000000000) pt75.1 hd27.2 (by norm_num)) (by norm_num))
  have hr27 : (-1446799111/10000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-1409338393/10000000000) := imul_px (-1446799111/10000000000) (-1409338393/10000000000) hp27 hc27 (by norm_num)
  have hi27 : (-243298163/2000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (-73646353/625000000) := imul_px (-243298163/2000000000) (-73646353/625000000) hp27 hs27 (by norm_num)
  have hS27 : (-34188880093/10000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (-33253260613/10000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (11749069951/5000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (24477620609/10000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (1524585/8388608) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (772281/4194304) := rpow_mid 28 (by norm_num) rp350 rp351 h1 h2
  have hx28 : (4061541/1048576) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (4078235/1048576) := imul_nn (4061541/1048576) (4078235/1048576) hT hL28 (by norm_num)
  have hd28 := dtrig _ (7949/2048) (8347/1048576) (by norm_num) hx28
  have hc28 : (-7439998423/10000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-366622113/500000000) := cos_encl2 _ (7949/2048) (isub (-7439998423/10000000000) (-366622113/500000000) (imul_py (-3693168677/5000000000) (-7386103329/10000000000) pt78.1 hd28.1 (by norm_num)) (imul_nx (-53661069/10000000000) (53661069/10000000000) pt78.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28 : (-1699966823/2500000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (-6682058499/10000000000) := sin_encl2 _ (7949/2048) (iadd (-1699966823/2500000000) (-6682058499/10000000000) (imul_py (-3370534843/5000000000) (-1348171221/2000000000) pt78.2 hd28.1 (by norm_num)) (imul_nx (-29398803/5000000000) (29398803/5000000000) pt78.1 hd28.2 (by norm_num)) (by norm_num))
  have hr28 : (-684949091/5000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-8328953/62500000) := imul_px (-684949091/5000000000) (-8328953/62500000) hp28 hc28 (by norm_num)
  have hi28 : (-1252033309/10000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (-1214428681/10000000000) := imul_px (-1252033309/10000000000) (-1214428681/10000000000) hp28 hs28 (by norm_num)
  have hS28 : (-1422351131/400000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (-34585893093/10000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (22246106593/10000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (2907898991/1250000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (2994905/16777216) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (758641/4194304) := rpow_mid 29 (by norm_num) rp352 rp353 h1 h2
  have hx29 : (4104609/1048576) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (4121183/1048576) := imul_nn (4104609/1048576) (4121183/1048576) hT hL29 (by norm_num)
  have hd29 := dtrig _ (8033/2048) (8287/1048576) (by norm_num) hx29
  have hc29 : (-3579668877/5000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-7047867607/10000000000) := cos_encl2 _ (8033/2048) (isub (-3579668877/5000000000) (-7047867607/10000000000) (imul_py (-1775928401/2500000000) (-7103491757/10000000000) pt81.1 hd29.1 (by norm_num)) (imul_nx (-1112483/200000000) (1112483/200000000) pt81.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29 : (-7094411953/10000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (-1745477361/2500000000) := sin_encl2 _ (8033/2048) (iadd (-7094411953/10000000000) (-1745477361/2500000000) (imul_py (-35191353/50000000) (-7038050797/10000000000) pt81.2 hd29.1 (by norm_num)) (imul_nx (-56141353/10000000000) (56141353/10000000000) pt81.1 hd29.2 (by norm_num)) (by norm_num))
  have hr29 : (-32373471/250000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-1258116599/10000000000) := imul_px (-32373471/250000000) (-1258116599/10000000000) hp29 hc29 (by norm_num)
  have hi29 : (-1283195443/10000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (-124634239/1000000000) := imul_px (-1283195443/10000000000) (-124634239/1000000000) hp29 hs29 (by norm_num)
  have hS29 : (-7370743423/2000000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (-8961002423/2500000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (419258223/200000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (11008424769/5000000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (2943397/16777216) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (2982769/16777216) := rpow_mid 30 (by norm_num) rp354 rp355 h1 h2
  have hx30 : (1036489/262144) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (1040695/262144) := imul_nn (1036489/262144) (1040695/262144) hT hL30 (by norm_num)
  have hd30 := dtrig _ (4057/1024) (2103/262144) (by norm_num) hx30
  have hc30 : (-3439267057/5000000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-422560621/625000000) := cos_encl2 _ (4057/1024) (isub (-3439267057/5000000000) (-422560621/625000000) (imul_py (-6819861753/10000000000) (-6819642297/10000000000) pt84.1 hd30.1 (by norm_num)) (imul_nx (-58672361/10000000000) (58672361/10000000000) pt84.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30 : (-3684180837/5000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-7258704261/10000000000) := sin_encl2 _ (4057/1024) (iadd (-3684180837/5000000000) (-7258704261/10000000000) (imul_py (-91420633/125000000) (-1462683059/2000000000) pt84.2 hd30.1 (by norm_num)) (imul_nx (-27355517/5000000000) (27355517/5000000000) pt84.1 hd30.2 (by norm_num)) (by norm_num))
  have hr30 : (-611456583/5000000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-593072731/5000000000) := imul_px (-611456583/5000000000) (-593072731/5000000000) hp30 hc30 (by norm_num)
  have hi30 : (-1309998083/10000000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-636734019/5000000000) := imul_px (-1309998083/10000000000) (-636734019/5000000000) hp30 hs30 (by norm_num)
  have hS30 : (-38076630281/10000000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-18515077577/5000000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (19652913067/10000000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (41486763/20000000) := SI_step 29 hI29 hi30 (by norm_num)
  have hL31 := logb31
  have hp31 : (1447211/8388608) ≤ (((31:ℕ)):ℝ)^(-σ) ∧ (((31:ℕ)):ℝ)^(-σ) ≤ (1466757/8388608) := rpow_mid 31 (by norm_num) rp356 rp357 h1 h2
  have hx31 : (4185803/1048576) ≤ t * Real.log (((31:ℕ)):ℝ) ∧ t * Real.log (((31:ℕ)):ℝ) ≤ (4202805/1048576) := imul_nn (4185803/1048576) (4202805/1048576) hT hL31 (by norm_num)
  have hd31 := dtrig _ (4) (8501/1048576) (by norm_num) hx31
  have hc31 : (-6597791591/10000000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ≤ (-6474866017/10000000000) := cos_encl2 _ (4) (isub (-6597791591/10000000000) (-6474866017/10000000000) (imul_py (-6536436209/10000000000) (-6536221399/10000000000) pt87.1 hd31.1 (by norm_num)) (imul_nx (-30677691/5000000000) (30677691/5000000000) pt87.2 hd31.2 (by norm_num)) (by norm_num))
  have hs31 : (-3810508527/5000000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ≤ (-7514784143/10000000000) := sin_encl2 _ (4) (iadd (-3810508527/5000000000) (-7514784143/10000000000) (imul_py (-3784012477/5000000000) (-7567776243/10000000000) pt87.2 hd31.1 (by norm_num)) (imul_nx (-529921/100000000) (529921/100000000) pt87.1 hd31.2 (by norm_num)) (by norm_num))
  have hr31 : (-1153630853/10000000000) ≤ rr 31 σ t ∧ rr 31 σ t ≤ (-139631291/1250000000) := imul_px (-1153630853/10000000000) (-139631291/1250000000) hp31 hc31 (by norm_num)
  have hi31 : (-133254291/1000000000) ≤ ii 31 σ t ∧ ii 31 σ t ≤ (-648229019/5000000000) := imul_px (-133254291/1000000000) (-648229019/5000000000) hp31 hs31 (by norm_num)
  have hS31 : (-19615130567/5000000000) ≤ SR 31 σ t ∧ SR 31 σ t ≤ (-19073602741/5000000000) := SR_step 30 hS30 hr31 (by norm_num)
  have hI31 : (18320370157/10000000000) ≤ SI 31 σ t ∧ SI 31 σ t ≤ (9723461731/5000000000) := SI_step 30 hI30 hi31 (by norm_num)
  have hL32 := logb32
  have hp32 : (2847777/16777216) ≤ (((32:ℕ)):ℝ)^(-σ) ∧ (((32:ℕ)):ℝ)^(-σ) ≤ (1443299/8388608) := rpow_mid 32 (by norm_num) rp358 rp359 h1 h2
  have hx32 : (2112313/524288) ≤ t * Real.log (((32:ℕ)):ℝ) ∧ t * Real.log (((32:ℕ)):ℝ) ≤ (2120903/524288) := imul_nn (2112313/524288) (2120903/524288) hT hL32 (by norm_num)
  have hd32 := dtrig _ (2067/512) (4295/524288) (by norm_num) hx32
  have hc32 : (-6315097507/10000000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ≤ (-3093502189/5000000000) := cos_encl2 _ (2067/512) (isub (-6315097507/10000000000) (-3093502189/5000000000) (imul_py (-3125577911/5000000000) (-6250946063/10000000000) pt90.1 hd32.1 (by norm_num)) (imul_nx (-12788337/2000000000) (12788337/2000000000) pt90.2 hd32.2 (by norm_num)) (by norm_num))
  have hs32 : (-7856531819/10000000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ≤ (-484615637/625000000) := sin_encl2 _ (2067/512) (iadd (-7856531819/10000000000) (-484615637/625000000) (imul_py (-195133049/250000000) (-7805060051/10000000000) pt90.2 hd32.1 (by norm_num)) (imul_nx (-51209859/10000000000) (51209859/10000000000) pt90.1 hd32.2 (by norm_num)) (by norm_num))
  have hr32 : (-543270941/5000000000) ≤ rr 32 σ t ∧ rr 32 σ t ≤ (-1050186679/10000000000) := imul_px (-543270941/5000000000) (-1050186679/10000000000) hp32 hc32 (by norm_num)
  have hi32 : (-67587641/500000000) ≤ ii 32 σ t ∧ ii 32 σ t ≤ (-658072121/5000000000) := imul_px (-67587641/500000000) (-658072121/5000000000) hp32 hs32 (by norm_num)
  have hS32 : (-5039600377/1250000000) ≤ SR 32 σ t ∧ SR 32 σ t ≤ (-39197392161/10000000000) := SR_step 31 hS31 hr32 (by norm_num)
  have hI32 : (16968617337/10000000000) ≤ SI 32 σ t ∧ SI 32 σ t ≤ (906538961/500000000) := SI_step 31 hI31 hi32 (by norm_num)
  have hL33 := logb33
  have hp33 : (1401643/8388608) ≤ (((33:ℕ)):ℝ)^(-σ) ∧ (((33:ℕ)):ℝ)^(-σ) ≤ (1420921/8388608) := rpow_mid 33 (by norm_num) rp360 rp361 h1 h2
  have hx33 : (4261861/1048576) ≤ t * Real.log (((33:ℕ)):ℝ) ∧ t * Real.log (((33:ℕ)):ℝ) ≤ (4279323/1048576) := imul_nn (4261861/1048576) (4279323/1048576) hT hL33 (by norm_num)
  have hd33 := dtrig _ (8341/2048) (8731/1048576) (by norm_num) hx33
  have hc33 : (-1508957963/2500000000) ≤ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ≤ (-5902015151/10000000000) := cos_encl2 _ (8341/2048) (isub (-1508957963/2500000000) (-5902015151/10000000000) (imul_py (-2984513481/5000000000) (-5968820041/10000000000) pt93.1 hd33.1 (by norm_num)) (imul_nx (-6680489/1000000000) (6680489/1000000000) pt93.2 hd33.2 (by norm_num)) (by norm_num))
  have hs33 : (-8072837651/10000000000) ≤ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ≤ (-7973156953/10000000000) := sin_encl2 _ (8341/2048) (iadd (-8072837651/10000000000) (-7973156953/10000000000) (imul_py (-4011568183/5000000000) (-4011429119/5000000000) pt93.2 hd33.1 (by norm_num)) (imul_nx (-9940257/2000000000) (9940257/2000000000) pt93.1 hd33.2 (by norm_num)) (by norm_num))
  have hr33 : (-1022391347/10000000000) ≤ rr 33 σ t ∧ rr 33 σ t ≤ (-49308051/500000000) := imul_px (-1022391347/10000000000) (-49308051/500000000) hp33 hc33 (by norm_num)
  have hi33 : (-683716807/5000000000) ≤ ii 33 σ t ∧ ii 33 σ t ≤ (-266445151/2000000000) := imul_px (-683716807/5000000000) (-266445151/2000000000) hp33 hs33 (by norm_num)
  have hS33 : (-41339194363/10000000000) ≤ SR 33 σ t ∧ SR 33 σ t ≤ (-40183553181/10000000000) := SR_step 32 hS32 hr33 (by norm_num)
  have hI33 : (15601183723/10000000000) ≤ SI 33 σ t ∧ SI 33 σ t ≤ (3359710693/2000000000) := SI_step 32 hI32 hi33 (by norm_num)
  have hL34 := logb34
  have hp34 : (690197/4194304) ≤ (((34:ℕ)):ℝ)^(-σ) ∧ (((34:ℕ)):ℝ)^(-σ) ≤ (2799085/16777216) := rpow_mid 34 (by norm_num) rp362 rp363 h1 h2
  have hx34 : (1074507/262144) ≤ t * Real.log (((34:ℕ)):ℝ) ∧ t * Real.log (((34:ℕ)):ℝ) ≤ (1078965/262144) := imul_nn (1074507/262144) (1078965/262144) hT hL34 (by norm_num)
  have hd34 := dtrig _ (2103/512) (2229/262144) (by norm_num) hx34
  have hc34 : (-2878644409/5000000000) ≤ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ≤ (-175537687/312500000) := cos_encl2 _ (2103/512) (isub (-2878644409/5000000000) (-175537687/312500000) (imul_py (-5687350201/10000000000) (-5687144601/10000000000) pt96.1 hd34.1 (by norm_num)) (imul_nx (-69938617/10000000000) (69938617/10000000000) pt96.2 hd34.2 (by norm_num)) (by norm_num))
  have hs34 : (-8273567377/10000000000) ≤ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ≤ (-8176551407/10000000000) := sin_encl2 _ (2103/512) (iadd (-8273567377/10000000000) (-8176551407/10000000000) (imul_py (-32129719/39062500) (-12851423/15625000) pt96.2 hd34.1 (by norm_num)) (imul_nx (-48359313/10000000000) (48359313/10000000000) pt96.1 hd34.2 (by norm_num)) (by norm_num))
  have hr34 : (-480268621/5000000000) ≤ rr 34 σ t ∧ rr 34 σ t ≤ (-924343757/10000000000) := imul_px (-480268621/5000000000) (-924343757/10000000000) hp34 hc34 (by norm_num)
  have hi34 : (-1380349299/10000000000) ≤ ii 34 σ t ∧ ii 34 σ t ≤ (-67274943/500000000) := imul_px (-1380349299/10000000000) (-67274943/500000000) hp34 hs34 (by norm_num)
  have hS34 : (-8459946321/2000000000) ≤ SR 34 σ t ∧ SR 34 σ t ≤ (-20553948469/5000000000) := SR_step 33 hS33 hr34 (by norm_num)
  have hI34 : (1777604303/1250000000) ≤ SI 34 σ t ∧ SI 34 σ t ≤ (3090610921/2000000000) := SI_step 33 hI33 hi34 (by norm_num)
  have hL35 := logb35
  have hp35 : (1360069/8388608) ≤ (((35:ℕ)):ℝ)^(-σ) ∧ (((35:ℕ)):ℝ)^(-σ) ≤ (344773/2097152) := rpow_mid 35 (by norm_num) rp364 rp365 h1 h2
  have hx35 : (4333861/1048576) ≤ t * Real.log (((35:ℕ)):ℝ) ∧ t * Real.log (((35:ℕ)):ℝ) ≤ (4351707/1048576) := imul_nn (4333861/1048576) (4351707/1048576) hT hL35 (by norm_num)
  have hd35 := dtrig _ (4241/1024) (8923/1048576) (by norm_num) hx35
  have hc35 : (-273727731/500000000) ≤ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ≤ (-266557297/500000000) := cos_encl2 _ (4241/1024) (isub (-273727731/500000000) (-266557297/500000000) (imul_py (-5402948093/10000000000) (-5402752467/10000000000) pt99.1 hd35.1 (by norm_num)) (imul_nx (-71606527/10000000000) (71606527/10000000000) pt99.2 hd35.2 (by norm_num)) (by norm_num))
  have hs35 : (-1692147021/2000000000) ≤ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ≤ (-8368476187/10000000000) := sin_encl2 _ (4241/1024) (iadd (-1692147021/2000000000) (-8368476187/10000000000) (imul_py (-8414757983/10000000000) (-8414453309/10000000000) pt99.2 hd35.1 (by norm_num)) (imul_nx (-22988561/5000000000) (22988561/5000000000) pt99.1 hd35.2 (by norm_num)) (by norm_num))
  have hr35 : (-450009971/5000000000) ≤ rr 35 σ t ∧ rr 35 σ t ≤ (-432176967/5000000000) := imul_px (-450009971/5000000000) (-432176967/5000000000) hp35 hc35 (by norm_num)
  have hi35 : (-695474869/5000000000) ≤ ii 35 σ t ∧ ii 35 σ t ≤ (-1356804971/10000000000) := imul_px (-695474869/5000000000) (-1356804971/10000000000) hp35 hs35 (by norm_num)
  have hS35 : (-43199751547/10000000000) ≤ SR 35 σ t ∧ SR 35 σ t ≤ (-5246531359/1250000000) := SR_step 34 hS34 hr35 (by norm_num)
  have hI35 : (6414942343/5000000000) ≤ SI 35 σ t ∧ SI 35 σ t ≤ (7048124817/5000000000) := SI_step 34 hI34 hi35 (by norm_num)
  have hL36 := logb36
  have hp36 : (2681207/16777216) ≤ (((36:ℕ)):ℝ)^(-σ) ∧ (((36:ℕ)):ℝ)^(-σ) ≤ (84969/524288) := rpow_mid 36 (by norm_num) rp366 rp367 h1 h2
  have hx36 : (546025/131072) ≤ t * Real.log (((36:ℕ)):ℝ) ∧ t * Real.log (((36:ℕ)):ℝ) ≤ (548247/131072) := imul_nn (546025/131072) (548247/131072) hT hL36 (by norm_num)
  have hd36 := dtrig _ (8549/2048) (1111/131072) (by norm_num) hx36
  have hc36 : (-1039520827/2000000000) ≤ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ≤ (-2525924559/5000000000) := cos_encl2 _ (8549/2048) (isub (-1039520827/2000000000) (-2525924559/5000000000) (imul_py (-2562409339/5000000000) (-204985383/400000000) pt102.1 hd36.1 (by norm_num)) (imul_nx (-72785457/10000000000) (72785457/10000000000) pt102.2 hd36.2 (by norm_num)) (by norm_num))
  have hs36 : (-2157604937/2500000000) ≤ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ≤ (-2135808177/2500000000) := sin_encl2 _ (8549/2048) (iadd (-2157604937/2500000000) (-2135808177/2500000000) (imul_py (-4293490233/5000000000) (-858667199/1000000000) pt102.2 hd36.1 (by norm_num)) (imul_nx (-21719641/5000000000) (21719641/5000000000) pt102.1 hd36.2 (by norm_num)) (by norm_num))
  have hr36 : (-168470469/2000000000) ≤ rr 36 σ t ∧ rr 36 σ t ≤ (-161469617/2000000000) := imul_px (-168470469/2000000000) (-161469617/2000000000) hp36 hc36 (by norm_num)
  have hi36 : (-43709167/312500000) ≤ ii 36 σ t ∧ ii 36 σ t ≤ (-341328611/2500000000) := imul_px (-43709167/312500000) (-341328611/2500000000) hp36 hs36 (by norm_num)
  have hS36 : (-11010525973/2500000000) ≤ SR 36 σ t ∧ SR 36 σ t ≤ (-42779598957/10000000000) := SR_step 35 hS35 hr36 (by norm_num)
  have hI36 : (5715595671/5000000000) ≤ SI 36 σ t ∧ SI 36 σ t ≤ (1273093519/1000000000) := SI_step 35 hI35 hi36 (by norm_num)
  have hL37 := logb37
  have hp37 : (2643877/16777216) ≤ (((37:ℕ)):ℝ)^(-σ) ∧ (((37:ℕ)):ℝ)^(-σ) ≤ (2681439/16777216) := rpow_mid 37 (by norm_num) rp368 rp369 h1 h2
  have hx37 : (1100347/262144) ≤ t * Real.log (((37:ℕ)):ℝ) ∧ t * Real.log (((37:ℕ)):ℝ) ≤ (1104837/262144) := imul_nn (1100347/262144) (1104837/262144) hT hL37 (by norm_num)
  have hd37 := dtrig _ (4307/1024) (2245/262144) (by norm_num) hx37
  have hc37 : (-984928407/2000000000) ≤ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ≤ (-2387337543/5000000000) := cos_encl2 _ (4307/1024) (isub (-984928407/2000000000) (-2387337543/5000000000) (imul_py (-1212436871/2500000000) (-4849569637/10000000000) pt105.1 hd37.1 (by norm_num)) (imul_nx (-74894551/10000000000) (74894551/10000000000) pt105.2 hd37.2 (by norm_num)) (by norm_num))
  have hs37 : (-8786814763/10000000000) ≤ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ≤ (-8703427633/10000000000) := sin_encl2 _ (4307/1024) (iadd (-8786814763/10000000000) (-8703427633/10000000000) (imul_py (-2186320387/2500000000) (-546560053/625000000) pt105.2 hd37.1 (by norm_num)) (imul_nx (-8306643/2000000000) (8306643/2000000000) pt105.1 hd37.2 (by norm_num)) (by norm_num))
  have hr37 : (-787086917/10000000000) ≤ rr 37 σ t ∧ rr 37 σ t ≤ (-752428391/10000000000) := imul_px (-787086917/10000000000) (-752428391/10000000000) hp37 hc37 (by norm_num)
  have hi37 : (-702181691/5000000000) ≤ ii 37 σ t ∧ ii 37 σ t ≤ (-1371550091/10000000000) := imul_px (-702181691/5000000000) (-1371550091/10000000000) hp37 hs37 (by norm_num)
  have hS37 : (-44829190809/10000000000) ≤ SR 37 σ t ∧ SR 37 σ t ≤ (-10883006837/2500000000) := SR_step 36 hS36 hr37 (by norm_num)
  have hI37 : (250670699/250000000) ≤ SI 37 σ t ∧ SI 37 σ t ≤ (11359385099/10000000000) := SI_step 36 hI36 hi37 (by norm_num)
  have hL38 := logb38
  have hp38 : (1304021/8388608) ≤ (((38:ℕ)):ℝ)^(-σ) ∧ (((38:ℕ)):ℝ)^(-σ) ≤ (1322685/8388608) := rpow_mid 38 (by norm_num) rp370 rp371 h1 h2
  have hx38 : (2217053/524288) ≤ t * Real.log (((38:ℕ)):ℝ) ∧ t * Real.log (((38:ℕ)):ℝ) ≤ (2226083/524288) := imul_nn (2217053/524288) (2226083/524288) hT hL38 (by norm_num)
  have hd38 := dtrig _ (4339/1024) (4515/524288) (by norm_num) hx38
  have hc38 : (-4650713783/10000000000) ≤ Real.cos (t * Real.log (((38:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((38:ℕ)):ℝ)) ≤ (-2248692369/5000000000) := cos_encl2 _ (4339/1024) (isub (-4650713783/10000000000) (-2248692369/5000000000) (imul_py (-4574134067/10000000000) (-2286982227/5000000000) pt108.1 hd38.1 (by norm_num)) (imul_nx (-19144929/2500000000) (19144929/2500000000) pt108.2 hd38.2 (by norm_num)) (by norm_num))
  have hs38 : (-558245791/625000000) ≤ Real.sin (t * Real.log (((38:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((38:ℕ)):ℝ)) ≤ (-1770564193/2000000000) := sin_encl2 _ (4339/1024) (iadd (-558245791/625000000) (-1770564193/2000000000) (imul_py (-8892541681/10000000000) (-444610597/500000000) pt108.2 hd38.1 (by norm_num)) (imul_nx (-1575639/400000000) (1575639/400000000) pt108.1 hd38.2 (by norm_num)) (by norm_num))
  have hr38 : (-183326881/2500000000) ≤ rr 38 σ t ∧ rr 38 σ t ≤ (-69912483/1000000000) := imul_px (-183326881/2500000000) (-69912483/1000000000) hp38 hc38 (by norm_num)
  have hi38 : (-1408354443/10000000000) ≤ ii 38 σ t ∧ ii 38 σ t ≤ (-1376183563/10000000000) := imul_px (-1408354443/10000000000) (-1376183563/10000000000) hp38 hs38 (by norm_num)
  have hS38 : (-45562498333/10000000000) ≤ SR 38 σ t ∧ SR 38 σ t ≤ (-22115576089/5000000000) := SR_step 37 hS37 hr38 (by norm_num)
  have hI38 : (8618473517/10000000000) ≤ SI 38 σ t ∧ SI 38 σ t ≤ (38996881/39062500) := SI_step 37 hI37 hi38 (by norm_num)
  have hL39 := logb39
  have hp39 : (2573605/16777216) ≤ (((39:ℕ)):ℝ)^(-σ) ∧ (((39:ℕ)):ℝ)^(-σ) ≤ (2610705/16777216) := rpow_mid 39 (by norm_num) rp372 rp373 h1 h2
  have hx39 : (2232885/524288) ≤ t * Real.log (((39:ℕ)):ℝ) ∧ t * Real.log (((39:ℕ)):ℝ) ≤ (2241995/524288) := imul_nn (2232885/524288) (2241995/524288) hT hL39 (by norm_num)
  have hd39 := dtrig _ (2185/512) (4555/524288) (by norm_num) hx39
  have hc39 : (-4381297131/10000000000) ≤ Real.cos (t * Real.log (((39:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((39:ℕ)):ℝ)) ≤ (-4224283449/10000000000) := cos_encl2 _ (2185/512) (isub (-4381297131/10000000000) (-4224283449/10000000000) (imul_py (-4302871487/10000000000) (-4302709093/10000000000) pt111.1 hd39.1 (by norm_num)) (imul_nx (-19606411/2500000000) (19606411/2500000000) pt111.2 hd39.2 (by norm_num)) (by norm_num))
  have hs39 : (-9064303913/10000000000) ≤ Real.sin (t * Real.log (((39:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((39:ℕ)):ℝ)) ≤ (-280912399/312500000) := sin_encl2 _ (2185/512) (iadd (-9064303913/10000000000) (-280912399/312500000) (imul_py (-9026920681/10000000000) (-451329/500000) pt111.2 hd39.1 (by norm_num)) (imul_nx (-584113/156250000) (584113/156250000) pt111.1 hd39.2 (by norm_num)) (by norm_num))
  have hr39 : (-681774279/10000000000) ≤ rr 39 σ t ∧ rr 39 σ t ≤ (-648000061/10000000000) := imul_px (-681774279/10000000000) (-648000061/10000000000) hp39 hc39 (by norm_num)
  have hi39 : (-1410497639/10000000000) ≤ ii 39 σ t ∧ ii 39 σ t ≤ (-1378932103/10000000000) := imul_px (-1410497639/10000000000) (-1378932103/10000000000) hp39 hs39 (by norm_num)
  have hS39 : (-11561068153/2500000000) ≤ SR 39 σ t ∧ SR 39 σ t ≤ (-44879152239/10000000000) := SR_step 38 hS38 hr39 (by norm_num)
  have hI39 : (3603987939/5000000000) ≤ SI 39 σ t ∧ SI 39 σ t ≤ (8604269433/10000000000) := SI_step 38 hI38 hi39 (by norm_num)
  have e1 := imul_nx (10956824277/5000000000) (22760852927/10000000000) hM hS39 (by norm_num)
  have e2 := imul_nn (4189635979/5000000000) (10042795729/10000000000) hT hI39 (by norm_num)
  have e3 := icmul (-26589196881/10000000000) (-25272002379/10000000000) (((39:ℕ)):ℝ) (by positivity) hr39 (by norm_num)
  have hPR : (3703723631/10000000000) ≤ PRe 39 σ t ∧ PRe 39 σ t ≤ (7531646277/10000000000) := iadd (3703723631/10000000000) (7531646277/10000000000) (iadd (473326883/156250000) (2050228041/625000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-2698786847/500000000) (-52172014477/10000000000) hT hS39 (by norm_num)
  have f2 := imul_py (-2117456931/5000000000) (-3519519471/10000000000) hM hI39 (by norm_num)
  have f3 := icmul (-55009407921/10000000000) (-53778352017/10000000000) (((39:ℕ)):ℝ) (by positivity) hi39 (by norm_num)
  have hPI : (830533637/2500000000) ≤ PIm 39 σ t ∧ PIm 39 σ t ≤ (3536153653/5000000000) := isub (830533637/2500000000) (3536153653/5000000000) (isub (-50456217469/10000000000) (-9587420123/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3703723631/10000000000)^2 ≤ PRe 39 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (830533637/2500000000)^2 ≤ PIm 39 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 39 σ t (65/128) (131/256) (747/640) (2610705/16777216) (3703723631/10000000000) (830533637/2500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp39.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx5 (σ t : ℝ) (h1 : (131/256) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (93/80) ≤ t) (h4 : t ≤ (747/640)) : ZC σ t := by
  refine ⟨33, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (93/80) ≤ t ∧ t ≤ (747/640) := ⟨h3, h4⟩
  have hM : (-125/256) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11767313/16777216) := rpow_mid 2 (by norm_num) rp374 rp375 h1 h2
  have hx2 : (844925/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (848771/1048576) := imul_nn (844925/1048576) (848771/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (827/1024) (1923/1048576) (by norm_num) hx2
  have hc2 : (6898958871/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3462737897/5000000000) := cos_encl2 _ (827/1024) (isub (6898958871/10000000000) (3462737897/5000000000) (imul_nn (21600661/31250000) (1382444629/2000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-13252649/10000000000) (13252649/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3606866577/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3619549089/5000000000) := sin_encl2 _ (827/1024) (iadd (3606866577/5000000000) (3619549089/5000000000) (imul_nn (7226409589/10000000000) (7226421743/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-2535287/2000000000) (2535287/2000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2412875379/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4857435307/10000000000) := imul_nn (2412875379/5000000000) (4857435307/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (5045932131/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (5077405817/10000000000) := imul_nn (5045932131/10000000000) (5077405817/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (7412875379/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14857435307/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (5045932131/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (5077405817/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9562427/16777216) := rpow_mid 3 (by norm_num) rp376 rp377 h1 h2
  have hx3 : (669587/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (672365/524288) := imul_nn (669587/524288) (672365/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2621/2048) (1389/524288) (by norm_num) hx3
  have hc3 : (568764209/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (144729471/500000000) := cos_encl2 _ (2621/2048) (isub (568764209/2000000000) (144729471/500000000) (imul_nn (2869200197/10000000000) (717302567/2500000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-1586197/625000000) (1586197/625000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9571907353/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9587143813/10000000000) := sin_encl2 _ (2621/2048) (iadd (9571907353/10000000000) (9587143813/10000000000) (imul_nn (9579508773/10000000000) (9579542393/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-380071/500000000) (380071/500000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1613936739/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (824907423/5000000000) := imul_nn (1613936739/10000000000) (824907423/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (54322873/100000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2732168521/5000000000) := imul_nn (54322873/100000000) (2732168521/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (16439687497/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16507250153/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (10478219431/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10541742859/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8253433/16777216) := rpow_mid 4 (by norm_num) rp378 rp379 h1 h2
  have hx4 : (1689703/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1696665/1048576) := imul_nn (1689703/1048576) (1696665/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3307/2048) (3481/1048576) (by norm_num) hx4
  have hc4 : (-472521543/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-203094213/5000000000) := cos_encl2 _ (3307/2048) (isub (-472521543/10000000000) (-203094213/5000000000) (imul_py (-109839049/2500000000) (-439353773/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-33165347/10000000000) (33165347/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (2497207511/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4995901097/5000000000) := sin_encl2 _ (3307/2048) (iadd (2497207511/2500000000) (4995901097/5000000000) (imul_nn (9990288593/10000000000) (1998068729/2000000000) pt6.2 hd4.1 (by norm_num)) (imul_nx (-1458549/10000000000) (1458549/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-232453639/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-24842783/1250000000) := imul_px (-232453639/10000000000) (-24842783/1250000000) hp4 hc4 (by norm_num)
  have hi4 : (4887393561/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4915396569/10000000000) := imul_nn (4887393561/10000000000) (4915396569/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (8103616929/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (16308507889/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (240087703/156250000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3864284857/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7362817/16777216) := rpow_mid 5 (by norm_num) rp380 rp381 h1 h2
  have hx5 : (1961369/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1969767/1048576) := imul_nn (1961369/1048576) (1969767/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3839/2048) (4199/1048576) (by norm_num) hx5
  have hc5 : (-94652753/312500000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2952440091/10000000000) := cos_encl2 _ (3839/2048) (isub (-94652753/312500000) (-2952440091/10000000000) (imul_py (-747669021/2500000000) (-2990652103/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-9553003/2500000000) (9553003/2500000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2382566659/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9554295343/10000000000) := sin_encl2 _ (3839/2048) (iadd (2382566659/2500000000) (9554295343/10000000000) (imul_nn (4771121367/5000000000) (1908463849/2000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-5988049/5000000000) (5988049/5000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-1329252051/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1287580963/10000000000) := imul_px (-1329252051/10000000000) (-1287580963/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (32470467/78125000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (262061239/625000000) := imul_nn (32470467/78125000) (262061239/625000000) hp5 hs5 (by norm_num)
  have hS5 : (14877981807/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (7510463463/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (305028637/156250000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (4912529813/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1676739/4194304) := rpow_mid 6 (by norm_num) rp382 rp383 h1 h2
  have hx6 : (545917/262144) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (548227/262144) := imul_nn (545917/262144) (548227/262144) hT hL6 (by norm_num)
  have hd6 := dtrig _ (2137/1024) (1155/262144) (by norm_num) hx6
  have hc6 : (-1243348397/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4896704479/10000000000) := cos_encl2 _ (2137/1024) (isub (-1243348397/2500000000) (-4896704479/10000000000) (imul_py (-987014597/2000000000) (-2467512541/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-38320603/10000000000) (38320603/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (8675588319/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (217979009/250000000) := sin_encl2 _ (2137/1024) (iadd (8675588319/10000000000) (217979009/250000000) (imul_nn (8697332129/10000000000) (173948331/200000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-2174381/1000000000) (2174381/1000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-994096159/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1943880257/10000000000) := imul_px (-994096159/5000000000) (-1943880257/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (861002789/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1742810753/5000000000) := imul_nn (861002789/2500000000) (1742810753/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (12889789489/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (13077046669/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (5741460981/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (11567870379/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1549557/4194304) := rpow_mid 7 (by norm_num) rp384 rp385 h1 h2
  have hx7 : (1185919/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1190785/524288) := imul_nn (1185919/524288) (1190785/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2321/1024) (2433/524288) (by norm_num) hx7
  have hc7 : (-3222827581/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-6374349741/10000000000) := cos_encl2 _ (2321/1024) (isub (-3222827581/5000000000) (-6374349741/10000000000) (imul_py (-3205018481/5000000000) (-6409967941/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-178091/50000000) (178091/50000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (3822774493/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (3852562101/5000000000) := sin_encl2 _ (2321/1024) (iadd (3822774493/5000000000) (3852562101/5000000000) (imul_nn (7675295271/10000000000) (7675377917/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-5949257/2000000000) (5949257/2000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-2381303329/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-2337125603/10000000000) := imul_px (-2381303329/10000000000) (-2337125603/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1401602439/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1423302787/5000000000) := imul_nn (1401602439/5000000000) (1423302787/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (131356077/125000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (5369960533/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (12884524401/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (6495586583/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2894423/8388608) := rpow_mid 8 (by norm_num) rp386 rp387 h1 h2
  have hx8 : (316847/131072) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (318161/131072) := imul_nn (316847/131072) (318161/131072) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4961/2048) (657/131072) (by norm_num) hx8
  have hc8 : (-7556159147/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7490019261/10000000000) := cos_encl2 _ (4961/2048) (isub (-7556159147/10000000000) (-7490019261/10000000000) (imul_py (-376156823/500000000) (-1880760487/2500000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-33022687/10000000000) (33022687/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (6550258561/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (3312880477/5000000000) := sin_encl2 _ (4961/2048) (iadd (6550258561/10000000000) (3312880477/5000000000) (imul_nn (52703747/80000000) (329402557/500000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-18854907/5000000000) (18854907/5000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-651798273/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-512692517/2000000000) := imul_px (-651798273/2500000000) (-512692517/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (2241829047/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2286166537/10000000000) := imul_nn (2241829047/10000000000) (2286166537/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (1975323267/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (8176458481/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (28010877849/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (28268512869/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5450249/16777216) := rpow_mid 9 (by norm_num) rp388 rp389 h1 h2
  have hx9 : (2678349/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2689459/1048576) := imul_nn (2678349/1048576) (2689459/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (2621/1024) (5555/1048576) (by norm_num) hx9
  have hc9 : (-1676529699/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-416214363/500000000) := cos_encl2 _ (2621/1024) (isub (-1676529699/2000000000) (-416214363/500000000) (imul_py (-8353526489/10000000000) (-4176704633/5000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-14561003/5000000000) (14561003/5000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (2726406493/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (5541398429/10000000000) := sin_encl2 _ (2621/1024) (iadd (2726406493/5000000000) (5541398429/10000000000) (imul_nn (5497067137/10000000000) (2748572139/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-44254151/10000000000) (44254151/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-544637699/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-335139481/1250000000) := imul_px (-544637699/2000000000) (-335139481/1250000000) hp9 hc9 (by norm_num)
  have hi9 : (175626127/1000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (450044889/2500000000) := imul_nn (175626127/1000000000) (450044889/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (5178104573/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (5495342633/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (29767139119/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (1202747697/400000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1291045/4194304) := rpow_mid 10 (by norm_num) rp390 rp391 h1 h2
  have hx10 : (2806733/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2818099/1048576) := imul_nn (2806733/1048576) (2818099/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5493/2048) (5683/1048576) (by norm_num) hx10
  have hc10 : (-8986939119/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-4469368993/5000000000) := cos_encl2 _ (5493/2048) (isub (-8986939119/10000000000) (-4469368993/5000000000) (imul_py (-8962904371/10000000000) (-4481386367/5000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-6008687/2500000000) (6008687/2500000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (4386033663/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (4483251859/10000000000) := sin_encl2 _ (5493/2048) (iadd (4386033663/10000000000) (4483251859/10000000000) (imul_nn (886922039/2000000000) (4434675327/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-12144133/2500000000) (12144133/2500000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-691565443/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2726785603/10000000000) := imul_px (-691565443/2500000000) (-2726785603/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1337971139/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (275997157/2000000000) := imul_nn (1337971139/10000000000) (275997157/2000000000) hp10 hs10 (by norm_num)
  have hS10 : (2411842801/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (276855703/1000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (15552555129/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (3144867821/1000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (1229589/4194304) := rpow_mid 11 (by norm_num) rp392 rp393 h1 h2
  have hx11 : (730633/262144) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (733687/262144) := imul_nn (730633/262144) (733687/262144) hT hL11 (by norm_num)
  have hd11 := dtrig _ (715/256) (1527/262144) (by norm_num) hx11
  have hc11 : (-1883667093/2000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-234459469/250000000) := cos_encl2 _ (715/256) (isub (-1883667093/2000000000) (-234459469/250000000) (imul_py (-4699218419/5000000000) (-9398277387/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-19898627/10000000000) (19898627/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (13129859/39062500) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (694158891/2000000000) := sin_encl2 _ (715/256) (iadd (13129859/39062500) (694158891/2000000000) (imul_nn (3415990201/10000000000) (1708024079/5000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-54746297/10000000000) (54746297/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2761049673/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2723701141/10000000000) := imul_px (-2761049673/10000000000) (-2723701141/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (48809203/500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (254371803/2500000000) := imul_nn (48809203/500000000) (254371803/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (-43650859/1250000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (44855889/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (16040647159/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (16233082711/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (588021/2097152) := rpow_mid 12 (by norm_num) rp394 rp395 h1 h2
  have hx12 : (3029025/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (3041247/1048576) := imul_nn (3029025/1048576) (3041247/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (741/256) (6111/1048576) (by norm_num) hx12
  have hc12 : (-4855302523/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9681935441/10000000000) := cos_encl2 _ (741/256) (isub (-4855302523/5000000000) (-9681935441/10000000000) (imul_py (-9696352577/10000000000) (-969618791/1000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-14252469/10000000000) (14252469/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (2389005583/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (156379121/625000000) := sin_encl2 _ (741/256) (iadd (2389005583/10000000000) (156379121/625000000) (imul_nn (2445514993/10000000000) (1222778263/5000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-5650941/1000000000) (5650941/1000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2722759099/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-168030879/625000000) := imul_px (-2722759099/10000000000) (-168030879/625000000) hp12 hc12 (by norm_num)
  have hi12 : (663382581/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (28062197/400000000) := imul_nn (663382581/10000000000) (28062197/400000000) hp12 hs12 (by norm_num)
  have hS12 : (-3071965971/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-105745527/400000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (32744676899/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (33167720347/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4515381/16777216) := rpow_mid 13 (by norm_num) rp396 rp397 h1 h2
  have hx13 : (3126595/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3139261/1048576) := imul_nn (3126595/1048576) (3139261/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (6119/2048) (6333/1048576) (by norm_num) hx13
  have hc13 : (-9891213577/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1974505733/2000000000) := cos_encl2 _ (6119/2048) (isub (-9891213577/10000000000) (-1974505733/2000000000) (imul_py (-4940980619/5000000000) (-2470445251/2500000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-9252339/10000000000) (9252339/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (368057351/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (795811959/5000000000) := sin_encl2 _ (6119/2048) (iadd (368057351/2500000000) (795811959/5000000000) (imul_nn (153191269/1000000000) (191492579/1250000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-29841643/5000000000) (29841643/5000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-66552457/250000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2630577511/10000000000) := imul_px (-66552457/250000000) (-2630577511/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (12258807/312500000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (42836597/1000000000) := imul_nn (12258807/312500000) (42836597/1000000000) hp13 hs13 (by norm_num)
  have hS13 : (-5734064251/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-2637107843/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (33136958723/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (33596086317/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4347353/16777216) := rpow_mid 14 (by norm_num) rp398 rp399 h1 h2
  have hx14 : (1608465/524288) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1615087/524288) := imul_nn (1608465/524288) (1615087/524288) hT hL14 (by norm_num)
  have hd14 := dtrig _ (787/256) (3311/524288) (by norm_num) hx14
  have hc14 : (-998156397/1000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-997286181/1000000000) := cos_encl2 _ (787/256) (isub (-998156397/1000000000) (-997286181/1000000000) (imul_py (-997731237/1000000000) (-997711341/1000000000) pt36.1 hd14.1 (by norm_num)) (imul_px (-10629/25000000) (10629/25000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (610206979/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (736238477/10000000000) := sin_encl2 _ (787/256) (iadd (610206979/10000000000) (736238477/10000000000) (imul_nn (134643203/2000000000) (673229441/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-15752259/2500000000) (15752259/2500000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-646611781/2500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-511537323/2000000000) := imul_px (-646611781/2500000000) (-511537323/2000000000) hp14 hc14 (by norm_num)
  have hi14 : (6259861/400000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (38155181/2000000000) := imul_nn (6259861/400000000) (38155181/2000000000) hp14 hs14 (by norm_num)
  have hS14 : (-66564091/80000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-7831902301/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (2080840953/625000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (16893431111/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1049137/4194304) := rpow_mid 15 (by norm_num) rp400 rp401 h1 h2
  have hx15 : (1650349/524288) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1657171/524288) := imul_nn (1650349/524288) (1657171/524288) hT hL15 (by norm_num)
  have hd15 := dtrig _ (1615/512) (3411/524288) (by norm_num) hx15
  have hc15 : (-625001221/625000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-2499538723/2500000000) := cos_encl2 _ (1615/512) (isub (-625001221/625000000) (-2499538723/2500000000) (imul_py (-399967721/400000000) (-9998981403/10000000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-826511/10000000000) (826511/10000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (-192093209/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-12396339/2000000000) := sin_encl2 _ (1615/512) (iadd (-192093209/10000000000) (-12396339/2000000000) (imul_py (-127038797/10000000000) (-127036107/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_nx (-16263603/2500000000) (16263603/2500000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-500268483/2000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-1237278831/5000000000) := imul_px (-500268483/2000000000) (-1237278831/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (-12012249/2500000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-7670279/5000000000) := imul_px (-12012249/2500000000) (-7670279/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (-1082185379/1000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-10306459963/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (8311351563/2500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (263840013/78125000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2030109/8388608) := rpow_mid 16 (by norm_num) rp402 rp403 h1 h2
  have hx16 : (1689703/524288) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (1696665/524288) := imul_nn (1689703/524288) (1696665/524288) hT hL16 (by norm_num)
  have hd16 := dtrig _ (3307/1024) (3481/524288) (by norm_num) hx16
  have hc16 : (-2491805447/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-4977672551/5000000000) := cos_encl2 _ (3307/1024) (isub (-2491805447/2500000000) (-4977672551/5000000000) (imul_py (-9961393227/10000000000) (-9961173663/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_nx (-5828561/10000000000) (5828561/10000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-944002353/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-12682907/156250000) := sin_encl2 _ (3307/1024) (iadd (-944002353/10000000000) (-12682907/156250000) (imul_py (-219465969/2500000000) (-35113781/400000000) pt42.2 hd16.1 (by norm_num)) (imul_nx (-66138477/10000000000) (66138477/10000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-603036483/2500000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-476663287/2000000000) := imul_px (-603036483/2500000000) (-476663287/2000000000) hp16 hc16 (by norm_num)
  have hi16 : (-114227991/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-194322983/10000000000) := imul_px (-114227991/5000000000) (-194322983/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (-6616999861/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-6344888199/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (3301695027/1000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (33577198681/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3892865/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3936193/16777216) := rpow_mid 17 (by norm_num) rp404 rp405 h1 h2
  have hx17 : (107925/32768) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (108363/32768) := imul_nn (107925/32768) (108363/32768) hT hL17 (by norm_num)
  have hd17 := dtrig _ (6759/2048) (219/32768) (by norm_num) hx17
  have hc17 : (-9884897161/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-1232944071/1250000000) := cos_encl2 _ (6759/2048) (isub (-9884897161/10000000000) (-1232944071/1250000000) (imul_py (-987433513/1000000000) (-9874114599/10000000000) pt45.1 hd17.1 (by norm_num)) (imul_nx (-10562031/10000000000) (10562031/10000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-329268703/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-1514320951/10000000000) := sin_encl2 _ (6759/2048) (iadd (-329268703/2000000000) (-1514320951/10000000000) (imul_py (-1580349881/10000000000) (-316062917/2000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-32996817/5000000000) (32996817/5000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-2319148959/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-228866807/1000000000) := imul_px (-2319148959/10000000000) (-228866807/1000000000) hp17 hc17 (by norm_num)
  have hi17 : (-386257519/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-43921523/1250000000) := imul_px (-386257519/10000000000) (-43921523/1250000000) hp17 hs17 (by norm_num)
  have hS17 : (-15553148681/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-3744611117/2500000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (32630692751/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (33225826497/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (118119/524288) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3822731/16777216) := rpow_mid 18 (by norm_num) rp406 rp407 h1 h2
  have hx18 : (3522997/1048576) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (3537483/1048576) := imul_nn (3522997/1048576) (3537483/1048576) hT hL18 (by norm_num)
  have hd18 := dtrig _ (6895/2048) (7243/1048576) (by norm_num) hx18
  have hc18 : (-9763121427/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9732052549/10000000000) := cos_encl2 _ (6895/2048) (isub (-9763121427/10000000000) (-9732052549/10000000000) (imul_py (-4873851631/5000000000) (-4873735357/5000000000) pt48.1 hd18.1 (by norm_num)) (imul_nx (-3083633/2000000000) (3083633/2000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-2299434301/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-2164717247/10000000000) := sin_encl2 _ (6895/2048) (iadd (-2299434301/10000000000) (-2164717247/10000000000) (imul_py (-174383/781250) (-558012287/2500000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-67331901/10000000000) (67331901/10000000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-2224551853/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-548143537/2500000000) := imul_px (-2224551853/10000000000) (-548143537/2500000000) hp18 hc18 (by norm_num)
  have hi18 : (-130982977/2500000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-121924513/2500000000) := imul_px (-130982977/2500000000) (-121924513/2500000000) hp18 hs18 (by norm_num)
  have hS18 : (-8888850267/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-2146377327/1250000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (32106760843/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (6547625689/2000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (229743/1048576) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (232401/1048576) := rpow_mid 19 (by norm_num) rp408 rp409 h1 h2
  have hx19 : (3588921/1048576) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (3603655/1048576) := imul_nn (3588921/1048576) (3603655/1048576) hT hL19 (by norm_num)
  have hd19 := dtrig _ (439/128) (7367/1048576) (by norm_num) hx19
  have hc19 : (-2401957773/2500000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-74747427/78125000) := cos_encl2 _ (439/128) (isub (-2401957773/2500000000) (-74747427/78125000) (imul_py (-9587869191/10000000000) (-9587632557/10000000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-19961901/10000000000) (19961901/10000000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-363577841/1250000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2773829259/10000000000) := sin_encl2 _ (439/128) (iadd (-363577841/1250000000) (-2773829259/10000000000) (imul_py (-2774669/9765625) (-2841190931/10000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-8420209/1250000000) (8420209/1250000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-1064715173/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1048138313/5000000000) := imul_px (-1064715173/5000000000) (-1048138313/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (-322326103/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-303872993/5000000000) := imul_px (-322326103/5000000000) (-303872993/5000000000) hp19 hs19 (by norm_num)
  have hS19 : (-7776223/3906250) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-9633647621/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (31462108637/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (32130382459/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (1789971/8388608) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1811043/8388608) := rpow_mid 20 (by norm_num) rp410 rp411 h1 h2
  have hx20 : (1825853/524288) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (1833411/524288) := imul_nn (1825853/524288) (1833411/524288) hT hL20 (by norm_num)
  have hd20 := dtrig _ (7147/2048) (3779/524288) (by norm_num) hx20
  have hc20 : (-9424633483/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-9375208179/10000000000) := cos_encl2 _ (7147/2048) (isub (-9424633483/10000000000) (-9375208179/10000000000) (imul_py (-9400042923/10000000000) (-9399798739/10000000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-153691/62500000) (153691/62500000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-869845113/2500000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-835945811/2500000000) := sin_encl2 _ (7147/2048) (iadd (-869845113/2500000000) (-835945811/2500000000) (imul_py (-42645327/125000000) (-26652637/78125000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-16938573/2500000000) (16938573/2500000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-406942761/2000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-2000492901/10000000000) := imul_px (-406942761/2000000000) (-2000492901/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-187793601/2500000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-22296887/312500000) := imul_px (-187793601/2500000000) (-22296887/312500000) hp20 hs20 (by norm_num)
  have hS20 : (-4388368937/2000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-21267788143/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (30710934233/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1256675283/400000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3491003/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1766387/8388608) := rpow_mid 21 (by norm_num) rp412 rp413 h1 h2
  have hx21 : (3711167/1048576) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (3726145/1048576) := imul_nn (3711167/1048576) (3726145/1048576) hT hL21 (by norm_num)
  have hd21 := dtrig _ (7263/2048) (7489/1048576) (by norm_num) hx21
  have hc21 : (-2304990691/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9163473199/10000000000) := cos_encl2 _ (7263/2048) (isub (-2304990691/2500000000) (-9163473199/10000000000) (imul_py (-9191835199/10000000000) (-2297900191/2500000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-5625513/2000000000) (5625513/2000000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-250246467/625000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-193627281/500000000) := sin_encl2 _ (7263/2048) (iadd (-250246467/625000000) (-193627281/500000000) (imul_py (-3938294769/10000000000) (-3938194323/10000000000) pt57.2 hd21.1 (by norm_num)) (imul_nx (-65648703/10000000000) (65648703/10000000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-485361289/2500000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-381347089/2000000000) := imul_px (-485361289/2500000000) (-381347089/2000000000) hp21 hc21 (by norm_num)
  have hi21 : (-421554667/5000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-201449817/2500000000) := imul_px (-421554667/5000000000) (-201449817/2500000000) hp21 hs21 (by norm_num)
  have hS21 : (-23883289841/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-5793630897/2500000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (29867824899/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (30611082807/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3408261/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (862417/4194304) := rpow_mid 22 (by norm_num) rp414 rp415 h1 h2
  have hx22 : (1883943/524288) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (1891545/524288) := imul_nn (1883943/524288) (1891545/524288) hT hL22 (by norm_num)
  have hd22 := dtrig _ (3687/1024) (3801/524288) (by norm_num) hx22
  have hc22 : (-8997109809/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-8932634051/10000000000) := cos_encl2 _ (3687/1024) (isub (-8997109809/10000000000) (-8932634051/10000000000) (imul_py (-8964989731/10000000000) (-8964754129/10000000000) pt60.1 hd22.1 (by norm_num)) (imul_nx (-16060039/5000000000) (16060039/5000000000) pt60.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-1123863197/2500000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-1091336753/2500000000) := sin_encl2 _ (3687/1024) (iadd (-1123863197/2500000000) (-1091336753/2500000000) (imul_py (-4430458117/10000000000) (-4430341683/10000000000) pt60.2 hd22.1 (by norm_num)) (imul_nx (-64994671/10000000000) (64994671/10000000000) pt60.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-462487963/2500000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-362929681/2000000000) := imul_px (-462487963/2500000000) (-362929681/2000000000) hp22 hc22 (by norm_num)
  have hi22 : (-924338081/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-886812327/10000000000) := imul_px (-924338081/10000000000) (-886812327/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-25733241693/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-24989171993/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (14471743409/5000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (371553381/125000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3331031/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (3372085/16777216) := rpow_mid 23 (by norm_num) rp416 rp417 h1 h2
  have hx23 : (955509/262144) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (959371/262144) := imul_nn (955509/262144) (959371/262144) hT hL23 (by norm_num)
  have hd23 := dtrig _ (935/256) (1931/262144) (by norm_num) hx23
  have hc23 : (-2189946057/2500000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-108594137/125000000) := cos_encl2 _ (935/256) (isub (-2189946057/2500000000) (-108594137/125000000) (imul_py (-4361887967/5000000000) (-4361769627/5000000000) pt63.1 hd23.1 (by norm_num)) (imul_nx (-18004147/5000000000) (18004147/5000000000) pt63.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-309536697/625000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-4823932713/10000000000) := sin_encl2 _ (935/256) (iadd (-309536697/625000000) (-4823932713/10000000000) (imul_py (-1222081561/2500000000) (-4888193621/10000000000) pt63.2 hd23.1 (by norm_num)) (imul_nx (-16065227/2500000000) (16065227/2500000000) pt63.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-880322963/5000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-344973027/2000000000) := imul_px (-880322963/5000000000) (-344973027/2000000000) hp23 hc23 (by norm_num)
  have hi23 : (-248857511/2500000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-239441833/2500000000) := imul_px (-248857511/2500000000) (-239441833/2500000000) hp23 hs23 (by norm_num)
  have hS23 : (-27493887619/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-3339254641/1250000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (13974028387/5000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (7191625787/2500000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (407341/2097152) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (206215/1048576) := rpow_mid 24 (by norm_num) rp418 rp419 h1 h2
  have hx24 : (3873951/1048576) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (3890017/1048576) := imul_nn (3873951/1048576) (3890017/1048576) hT hL24 (by norm_num)
  have hd24 := dtrig _ (3791/1024) (8033/1048576) (by norm_num) hx24
  have hc24 : (-1702065417/2000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (-263394359/312500000) := cos_encl2 _ (3791/1024) (isub (-1702065417/2000000000) (-263394359/312500000) (imul_py (-1693919511/2000000000) (-4234674509/5000000000) pt66.1 hd24.1 (by norm_num)) (imul_nx (-4072953/1000000000) (4072953/1000000000) pt66.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24 : (-2690727259/5000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (-5251529603/10000000000) := sin_encl2 _ (3791/1024) (iadd (-2690727259/5000000000) (-5251529603/10000000000) (imul_py (-5316570067/10000000000) (-2658207027/5000000000) pt66.2 hd24.1 (by norm_num)) (imul_nx (-64884451/10000000000) (64884451/10000000000) pt66.1 hd24.2 (by norm_num)) (by norm_num))
  have hr24 : (-1673657513/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (-409283911/2500000000) := imul_px (-1673657513/10000000000) (-409283911/2500000000) hp24 hc24 (by norm_num)
  have hi24 : (-211665467/2000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (-510016279/5000000000) := imul_px (-211665467/2000000000) (-510016279/5000000000) hp24 hs24 (by norm_num)
  have hS24 : (-7291886283/2500000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (-7087793193/2500000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (26889729439/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (2774647059/1000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (3190853/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (6311/32768) := rpow_mid 25 (by norm_num) rp420 rp421 h1 h2
  have hx25 : (3923711/1048576) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (3939585/1048576) := imul_nn (3923711/1048576) (3939585/1048576) hT hL25 (by norm_num)
  have hd25 := dtrig _ (7679/2048) (7937/1048576) (by norm_num) hx25
  have hc25 : (-1650323271/2000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (-408245767/500000000) := cos_encl2 _ (7679/2048) (isub (-1650323271/2000000000) (-408245767/500000000) (imul_py (-4104191711/5000000000) (-8208148273/10000000000) pt69.1 hd25.1 (by norm_num)) (imul_nx (-43232933/10000000000) (43232933/10000000000) pt69.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25 : (-5773737693/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (-2824655211/5000000000) := sin_encl2 _ (7679/2048) (iadd (-5773737693/10000000000) (-2824655211/5000000000) (imul_py (-5711605869/10000000000) (-2855721123/5000000000) pt69.2 hd25.1 (by norm_num)) (imul_nx (-3883239/625000000) (3883239/625000000) pt69.1 hd25.2 (by norm_num)) (by norm_num))
  have hr25 : (-794615949/5000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (-1552882469/10000000000) := imul_px (-794615949/5000000000) (-1552882469/10000000000) hp25 hc25 (by norm_num)
  have hi25 : (-11120013/100000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (-537220213/5000000000) := imul_px (-11120013/100000000) (-537220213/5000000000) hp25 hs25 (by norm_num)
  have hS25 : (-3075677703/1000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (-29904055241/10000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (25777728139/10000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (6668007541/2500000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (3126971/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (791757/4194304) := rpow_mid 26 (by norm_num) rp422 rp423 h1 h2
  have hx26 : (62055/16384) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (62313/16384) := imul_nn (62055/16384) (62313/16384) hT hL26 (by norm_num)
  have hd26 := dtrig _ (7773/2048) (129/16384) (by norm_num) hx26
  have hc26 : (-319422621/400000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-7889542489/10000000000) := cos_encl2 _ (7773/2048) (isub (-319422621/400000000) (-7889542489/10000000000) (imul_py (-7937677027/10000000000) (-7937430987/10000000000) pt72.1 hd26.1 (by norm_num)) (imul_nx (-23944249/5000000000) (23944249/5000000000) pt72.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26 : (-3072353993/5000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (-6019524299/10000000000) := sin_encl2 _ (7773/2048) (iadd (-3072353993/5000000000) (-6019524299/10000000000) (imul_py (-3041105203/5000000000) (-6082021879/10000000000) pt72.2 hd26.1 (by norm_num)) (imul_nx (-3124879/500000000) (3124879/500000000) pt72.1 hd26.2 (by norm_num)) (by norm_num))
  have hr26 : (-753715921/5000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-735234337/5000000000) := imul_px (-753715921/5000000000) (-735234337/5000000000) hp26 hc26 (by norm_num)
  have hi26 : (-57996697/500000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (-1121930951/10000000000) := imul_px (-57996697/500000000) (-1121930951/10000000000) hp26 hs26 (by norm_num)
  have hS26 : (-4033026109/1250000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (-6274904783/2000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (24617794199/10000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (25550099213/10000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (3066709/16777216) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (3106451/16777216) := rpow_mid 27 (by norm_num) rp424 rp425 h1 h2
  have hx27 : (1004381/262144) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (1008547/262144) := imul_nn (1004381/262144) (1008547/262144) hT hL27 (by norm_num)
  have hd27 := dtrig _ (7863/2048) (2083/262144) (by norm_num) hx27
  have hc27 : (-7713868601/10000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-761151961/1000000000) := cos_encl2 _ (7863/2048) (isub (-7713868601/10000000000) (-761151961/1000000000) (imul_py (-3831407531/5000000000) (-7662573149/10000000000) pt75.1 hd27.1 (by norm_num)) (imul_nx (-51053539/10000000000) (51053539/10000000000) pt75.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27 : (-6485938671/10000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (-1272791631/2000000000) := sin_encl2 _ (7863/2048) (iadd (-6485938671/10000000000) (-1272791631/2000000000) (imul_py (-803131229/1250000000) (-3212423497/5000000000) pt75.2 hd27.1 (by norm_num)) (imul_nx (-60888839/10000000000) (60888839/10000000000) pt75.1 hd27.2 (by norm_num)) (by norm_num))
  have hr27 : (-142829149/1000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-278262087/2000000000) := imul_px (-142829149/1000000000) (-278262087/2000000000) hp27 hc27 (by norm_num)
  have hi27 : (-48037173/400000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (-1163268551/10000000000) := imul_px (-48037173/400000000) (-1163268551/10000000000) hp27 hs27 (by norm_num)
  have hS27 : (-16846250181/5000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (-655316687/200000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (11708432437/5000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (12193415331/5000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (1504869/8388608) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (3049175/16777216) := rpow_mid 28 (by norm_num) rp426 rp427 h1 h2
  have hx28 : (4061541/1048576) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (4078235/1048576) := imul_nn (4061541/1048576) (4078235/1048576) hT hL28 (by norm_num)
  have hd28 := dtrig _ (7949/2048) (8347/1048576) (by norm_num) hx28
  have hc28 : (-7439998423/10000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-366622113/500000000) := cos_encl2 _ (7949/2048) (isub (-7439998423/10000000000) (-366622113/500000000) (imul_py (-3693168677/5000000000) (-7386103329/10000000000) pt78.1 hd28.1 (by norm_num)) (imul_nx (-53661069/10000000000) (53661069/10000000000) pt78.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28 : (-1699966823/2500000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (-6682058499/10000000000) := sin_encl2 _ (7949/2048) (iadd (-1699966823/2500000000) (-6682058499/10000000000) (imul_py (-3370534843/5000000000) (-1348171221/2000000000) pt78.2 hd28.1 (by norm_num)) (imul_nx (-29398803/5000000000) (29398803/5000000000) pt78.1 hd28.2 (by norm_num)) (by norm_num))
  have hr28 : (-67609123/500000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-657699409/5000000000) := imul_px (-67609123/500000000) (-657699409/5000000000) hp28 hc28 (by norm_num)
  have hi28 : (-154480229/1250000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (-1198723637/10000000000) := imul_px (-154480229/1250000000) (-1198723637/10000000000) hp28 hs28 (by norm_num)
  have hS28 : (-17522341411/5000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (-2130077073/625000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (11090511521/5000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (927524281/400000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (2955769/16777216) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (1497455/8388608) := rpow_mid 29 (by norm_num) rp428 rp429 h1 h2
  have hx29 : (4104609/1048576) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (4121183/1048576) := imul_nn (4104609/1048576) (4121183/1048576) hT hL29 (by norm_num)
  have hd29 := dtrig _ (8033/2048) (8287/1048576) (by norm_num) hx29
  have hc29 : (-3579668877/5000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-7047867607/10000000000) := cos_encl2 _ (8033/2048) (isub (-3579668877/5000000000) (-7047867607/10000000000) (imul_py (-1775928401/2500000000) (-7103491757/10000000000) pt81.1 hd29.1 (by norm_num)) (imul_nx (-1112483/200000000) (1112483/200000000) pt81.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29 : (-7094411953/10000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (-1745477361/2500000000) := sin_encl2 _ (8033/2048) (iadd (-7094411953/10000000000) (-1745477361/2500000000) (imul_py (-35191353/50000000) (-7038050797/10000000000) pt81.2 hd29.1 (by norm_num)) (imul_nx (-56141353/10000000000) (56141353/10000000000) pt81.1 hd29.2 (by norm_num)) (by norm_num))
  have hr29 : (-1278017297/10000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-1241676127/10000000000) := imul_px (-1278017297/10000000000) (-1241676127/10000000000) hp29 hc29 (by norm_num)
  have hi29 : (-1266427357/10000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (-615027889/5000000000) := imul_px (-1266427357/10000000000) (-615027889/5000000000) hp29 hs29 (by norm_num)
  have hS29 : (-36322700119/10000000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (-7064581859/2000000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (4182919137/2000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (21958051247/10000000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (1452275/8388608) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (1471701/8388608) := rpow_mid 30 (by norm_num) rp430 rp431 h1 h2
  have hx30 : (1036489/262144) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (1040695/262144) := imul_nn (1036489/262144) (1040695/262144) hT hL30 (by norm_num)
  have hd30 := dtrig _ (4057/1024) (2103/262144) (by norm_num) hx30
  have hc30 : (-3439267057/5000000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-422560621/625000000) := cos_encl2 _ (4057/1024) (isub (-3439267057/5000000000) (-422560621/625000000) (imul_py (-6819861753/10000000000) (-6819642297/10000000000) pt84.1 hd30.1 (by norm_num)) (imul_nx (-58672361/10000000000) (58672361/10000000000) pt84.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30 : (-3684180837/5000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-7258704261/10000000000) := sin_encl2 _ (4057/1024) (iadd (-3684180837/5000000000) (-7258704261/10000000000) (imul_py (-91420633/125000000) (-1462683059/2000000000) pt84.2 hd30.1 (by norm_num)) (imul_nx (-27355517/5000000000) (27355517/5000000000) pt84.1 hd30.2 (by norm_num)) (by norm_num))
  have hr30 : (-301693247/2500000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-234098139/2000000000) := imul_px (-301693247/2500000000) (-234098139/2000000000) hp30 hc30 (by norm_num)
  have hi30 : (-646354273/5000000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-628330393/5000000000) := imul_px (-646354273/5000000000) (-628330393/5000000000) hp30 hs30 (by norm_num)
  have hS30 : (-37529473107/10000000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-3649339999/1000000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (19621887139/10000000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (20701390461/10000000000) := SI_step 29 hI29 hi30 (by norm_num)
  have hL31 := logb31
  have hp31 : (2855855/16777216) ≤ (((31:ℕ)):ℝ)^(-σ) ∧ (((31:ℕ)):ℝ)^(-σ) ≤ (2894427/16777216) := rpow_mid 31 (by norm_num) rp432 rp433 h1 h2
  have hx31 : (4185803/1048576) ≤ t * Real.log (((31:ℕ)):ℝ) ∧ t * Real.log (((31:ℕ)):ℝ) ≤ (4202805/1048576) := imul_nn (4185803/1048576) (4202805/1048576) hT hL31 (by norm_num)
  have hd31 := dtrig _ (4) (8501/1048576) (by norm_num) hx31
  have hc31 : (-6597791591/10000000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ≤ (-6474866017/10000000000) := cos_encl2 _ (4) (isub (-6597791591/10000000000) (-6474866017/10000000000) (imul_py (-6536436209/10000000000) (-6536221399/10000000000) pt87.1 hd31.1 (by norm_num)) (imul_nx (-30677691/5000000000) (30677691/5000000000) pt87.2 hd31.2 (by norm_num)) (by norm_num))
  have hs31 : (-3810508527/5000000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ≤ (-7514784143/10000000000) := sin_encl2 _ (4) (iadd (-3810508527/5000000000) (-7514784143/10000000000) (imul_py (-3784012477/5000000000) (-7567776243/10000000000) pt87.2 hd31.1 (by norm_num)) (imul_nx (-529921/100000000) (529921/100000000) pt87.1 hd31.2 (by norm_num)) (by norm_num))
  have hr31 : (-569129769/5000000000) ≤ rr 31 σ t ∧ rr 31 σ t ≤ (-220433217/2000000000) := imul_px (-569129769/5000000000) (-220433217/2000000000) hp31 hc31 (by norm_num)
  have hi31 : (-657393859/5000000000) ≤ ii 31 σ t ∧ ii 31 σ t ≤ (-63959163/500000000) := imul_px (-657393859/5000000000) (-63959163/500000000) hp31 hs31 (by norm_num)
  have hS31 : (-7733546529/2000000000) ≤ SR 31 σ t ∧ SR 31 σ t ≤ (-1503822643/400000000) := SR_step 30 hS30 hr31 (by norm_num)
  have hI31 : (18307099421/10000000000) ≤ SI 31 σ t ∧ SI 31 σ t ≤ (19422207201/10000000000) := SI_step 30 hI30 hi31 (by norm_num)
  have hL32 := logb32
  have hp32 : (702371/4194304) ≤ (((32:ℕ)):ℝ)^(-σ) ∧ (((32:ℕ)):ℝ)^(-σ) ≤ (1423891/8388608) := rpow_mid 32 (by norm_num) rp434 rp435 h1 h2
  have hx32 : (2112313/524288) ≤ t * Real.log (((32:ℕ)):ℝ) ∧ t * Real.log (((32:ℕ)):ℝ) ≤ (2120903/524288) := imul_nn (2112313/524288) (2120903/524288) hT hL32 (by norm_num)
  have hd32 := dtrig _ (2067/512) (4295/524288) (by norm_num) hx32
  have hc32 : (-6315097507/10000000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ≤ (-3093502189/5000000000) := cos_encl2 _ (2067/512) (isub (-6315097507/10000000000) (-3093502189/5000000000) (imul_py (-3125577911/5000000000) (-6250946063/10000000000) pt90.1 hd32.1 (by norm_num)) (imul_nx (-12788337/2000000000) (12788337/2000000000) pt90.2 hd32.2 (by norm_num)) (by norm_num))
  have hs32 : (-7856531819/10000000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ≤ (-484615637/625000000) := sin_encl2 _ (2067/512) (iadd (-7856531819/10000000000) (-484615637/625000000) (imul_py (-195133049/250000000) (-7805060051/10000000000) pt90.2 hd32.1 (by norm_num)) (imul_nx (-51209859/10000000000) (51209859/10000000000) pt90.1 hd32.2 (by norm_num)) (by norm_num))
  have hr32 : (-66995699/625000000) ≤ rr 32 σ t ∧ rr 32 σ t ≤ (-1036065209/10000000000) := imul_px (-66995699/625000000) (-1036065209/10000000000) hp32 hc32 (by norm_num)
  have hi32 : (-1333575839/10000000000) ≤ ii 32 σ t ∧ ii 32 σ t ≤ (-1298446539/10000000000) := imul_px (-1333575839/10000000000) (-1298446539/10000000000) hp32 hs32 (by norm_num)
  have hS32 : (-39739663829/10000000000) ≤ SR 32 σ t ∧ SR 32 σ t ≤ (-9657907821/2500000000) := SR_step 31 hS31 hr32 (by norm_num)
  have hI32 : (8486761791/5000000000) ≤ SI 32 σ t ∧ SI 32 σ t ≤ (9061880331/5000000000) := SI_step 31 hI31 hi32 (by norm_num)
  have hL33 := logb33
  have hp33 : (2765259/16777216) ≤ (((33:ℕ)):ℝ)^(-σ) ∧ (((33:ℕ)):ℝ)^(-σ) ≤ (2803291/16777216) := rpow_mid 33 (by norm_num) rp436 rp437 h1 h2
  have hx33 : (4261861/1048576) ≤ t * Real.log (((33:ℕ)):ℝ) ∧ t * Real.log (((33:ℕ)):ℝ) ≤ (4279323/1048576) := imul_nn (4261861/1048576) (4279323/1048576) hT hL33 (by norm_num)
  have hd33 := dtrig _ (8341/2048) (8731/1048576) (by norm_num) hx33
  have hc33 : (-1508957963/2500000000) ≤ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ≤ (-5902015151/10000000000) := cos_encl2 _ (8341/2048) (isub (-1508957963/2500000000) (-5902015151/10000000000) (imul_py (-2984513481/5000000000) (-5968820041/10000000000) pt93.1 hd33.1 (by norm_num)) (imul_nx (-6680489/1000000000) (6680489/1000000000) pt93.2 hd33.2 (by norm_num)) (by norm_num))
  have hs33 : (-8072837651/10000000000) ≤ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ≤ (-7973156953/10000000000) := sin_encl2 _ (8341/2048) (iadd (-8072837651/10000000000) (-7973156953/10000000000) (imul_py (-4011568183/5000000000) (-4011429119/5000000000) pt93.2 hd33.1 (by norm_num)) (imul_nx (-9940257/2000000000) (9940257/2000000000) pt93.1 hd33.2 (by norm_num)) (by norm_num))
  have hr33 : (-10085221/100000000) ≤ rr 33 σ t ∧ rr 33 σ t ≤ (-243195899/2500000000) := imul_px (-10085221/100000000) (-243195899/2500000000) hp33 hc33 (by norm_num)
  have hi33 : (-1348883697/10000000000) ≤ ii 33 σ t ∧ ii 33 σ t ≤ (-1314153911/10000000000) := imul_px (-1348883697/10000000000) (-1314153911/10000000000) hp33 hs33 (by norm_num)
  have hS33 : (-40748185929/10000000000) ≤ SR 33 σ t ∧ SR 33 σ t ≤ (-247527593/62500000) := SR_step 32 hS32 hr33 (by norm_num)
  have hI33 : (3124927977/2000000000) ≤ SI 33 σ t ∧ SI 33 σ t ≤ (16809606751/10000000000) := SI_step 32 hI32 hi33 (by norm_num)
  have e1 := imul_nx (19183388457/10000000000) (19896575161/10000000000) hM hS33 (by norm_num)
  have e2 := imul_nn (9081821933/5000000000) (3832024/1953125) hT hI33 (by norm_num)
  have e3 := icmul (-332812293/100000000) (-8025464667/2500000000) (((33:ℕ)):ℝ) (by positivity) hr33 (by norm_num)
  have hPR : (4065803023/10000000000) ≤ PRe 33 σ t ∧ PRe 33 σ t ≤ (7414679373/10000000000) := iadd (4065803023/10000000000) (7414679373/10000000000) (iadd (37347032323/10000000000) (39516538041/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-9512154653/2000000000) (-23020066149/5000000000) hT hS33 (by norm_num)
  have f2 := imul_py (-8207815797/10000000000) (-473011559/625000000) hM hI33 (by norm_num)
  have f3 := icmul (-44513162001/10000000000) (-43367079063/10000000000) (((33:ℕ)):ℝ) (by positivity) hi33 (by norm_num)
  have hPI : (1687245371/5000000000) ≤ PIm 33 σ t ∧ PIm 33 σ t ≤ (13361691/20000000) := isub (1687245371/5000000000) (13361691/20000000) (isub (-39992588321/10000000000) (-37832316501/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (4065803023/10000000000)^2 ≤ PRe 33 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1687245371/5000000000)^2 ≤ PIm 33 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 33 σ t (131/256) (33/64) (747/640) (2803291/16777216) (4065803023/10000000000) (1687245371/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp33.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx6 (σ t : ℝ) (h1 : (65/128) ≤ σ) (h2 : σ ≤ (131/256)) (h3 : (747/640) ≤ t) (h4 : t ≤ (75/64)) : ZC σ t := by
  refine ⟨40, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (747/640) ≤ t ∧ t ≤ (75/64) := ⟨h3, h4⟩
  have hM : (-63/128) ≤ σ - 1 ∧ σ - 1 ≤ (-125/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2941827/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11799217/16777216) := rpow_mid 2 (by norm_num) rp298 rp299 h1 h2
  have hx2 : (212025/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (212935/262144) := imul_nn (212025/262144) (212935/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (415/512) (455/262144) (by norm_num) hx2
  have hc2 : (6878434069/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3451800129/5000000000) := cos_encl2 _ (415/512) (isub (6878434069/10000000000) (3451800129/5000000000) (imul_nn (6891011973/10000000000) (3445511177/5000000000) pt244.1 hd2.1 (by norm_num)) (imul_px (-786119/625000000) (786119/625000000) pt244.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3617334889/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1451720403/2000000000) := sin_encl2 _ (415/512) (iadd (3617334889/5000000000) (1451720403/2000000000) (imul_nn (3623315219/5000000000) (1449328271/2000000000) pt244.2 hd2.1 (by norm_num)) (imul_px (-598033/500000000) (598033/500000000) pt244.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (192977553/400000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4855220171/10000000000) := imul_nn (192977553/400000000) (4855220171/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (126857441/250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1020977739/2000000000) := imul_nn (126857441/250000000) (1020977739/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (592977553/400000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14855220171/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (126857441/250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1020977739/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4781211/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (300111/524288) := rpow_mid 3 (by norm_num) rp300 rp301 h1 h2
  have hx3 : (1344169/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1349975/1048576) := imul_nn (1344169/1048576) (1349975/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2631/2048) (2903/1048576) (by norm_num) hx3
  have hc3 : (2795830731/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2848960733/10000000000) := cos_encl2 _ (2631/2048) (isub (2795830731/10000000000) (2848960733/10000000000) (imul_nn (2822390323/10000000000) (2822401141/10000000000) pt245.1 hd3.1 (by norm_num)) (imul_px (-3319949/1250000000) (3319949/1250000000) pt245.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (2396396831/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9601251821/10000000000) := sin_encl2 _ (2631/2048) (iadd (2396396831/2500000000) (9601251821/10000000000) (imul_nn (9593401189/10000000000) (2398359489/2500000000) pt245.2 hd3.1 (by norm_num)) (imul_px (-1562773/2000000000) (1562773/2000000000) pt245.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1593525009/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (815395789/5000000000) := imul_nn (1593525009/10000000000) (815395789/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (2134159/3906250) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (686989137/1250000000) := imul_nn (2134159/3906250) (686989137/1250000000) hp3 hs3 (by norm_num)
  have hS3 : (8208981917/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16486011749/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (263443617/250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10600801791/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2063357/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8298249/16777216) := rpow_mid 4 (by norm_num) rp302 rp303 h1 h2
  have hx4 : (1696201/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1703479/1048576) := imul_nn (1696201/1048576) (1703479/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (415/256) (3639/1048576) (by norm_num) hx4
  have hc4 : (-268711253/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-468098837/10000000000) := cos_encl2 _ (415/256) (isub (-268711253/5000000000) (-468098837/10000000000) (imul_py (-251381093/5000000000) (-502759157/10000000000) pt246.1 hd4.1 (by norm_num)) (imul_px (-216627/62500000) (216627/62500000) pt246.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (2496387143/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (998909831/1000000000) := sin_encl2 _ (415/256) (iadd (2496387143/2500000000) (998909831/1000000000) (imul_nn (9987293369/10000000000) (9987353513/10000000000) pt246.2 hd4.1 (by norm_num)) (imul_nx (-1744797/10000000000) (1744797/10000000000) pt246.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-53163359/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-230277779/10000000000) := imul_px (-53163359/2000000000) (-230277779/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4912317167/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4940749709/10000000000) := imul_nn (4912317167/10000000000) (4940749709/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (16152147039/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1625573397/1000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (15450061847/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (31083103/20000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1840703/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1852313/4194304) := rpow_mid 5 (by norm_num) rp304 rp305 h1 h2
  have hx5 : (984883/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (988877/524288) := imul_nn (984883/524288) (988877/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3855/2048) (1997/524288) (by norm_num) hx5
  have hc5 : (-3101389781/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-3028854837/10000000000) := cos_encl2 _ (3855/2048) (isub (-3101389781/10000000000) (-3028854837/10000000000) (imul_py (-3065133427/10000000000) (-3065111191/10000000000) pt247.1 hd5.1 (by norm_num)) (imul_px (-18128177/5000000000) (18128177/5000000000) pt247.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (190138391/200000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9530338637/10000000000) := sin_encl2 _ (3855/2048) (iadd (190138391/200000000) (9530338637/10000000000) (imul_nn (1189824321/1250000000) (9518663619/10000000000) pt247.2 hd5.1 (by norm_num)) (imul_nx (-5837509/5000000000) (5837509/5000000000) pt247.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-171206731/1250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1329236551/10000000000) := imul_px (-171206731/1250000000) (-1329236551/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (4172185739/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (841768749/2000000000) := imul_nn (4172185739/10000000000) (841768749/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (14782493191/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (14926497419/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (9811123793/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (3950079049/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6706951/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6754063/16777216) := rpow_mid 6 (by norm_num) rp306 rp307 h1 h2
  have hx6 : (2192907/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2202101/1048576) := imul_nn (2192907/1048576) (2202101/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1073/512) (4597/1048576) (by norm_num) hx6
  have hc6 : (-5049261731/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-994667433/2000000000) := cos_encl2 _ (1073/512) (isub (-5049261731/10000000000) (-994667433/2000000000) (imul_py (-626415441/1250000000) (-626409421/1250000000) pt248.1 hd6.1 (by norm_num)) (imul_px (-37938203/10000000000) (37938203/10000000000) pt248.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (8631653509/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4337838183/5000000000) := sin_encl2 _ (1073/512) (iadd (8631653509/10000000000) (4337838183/5000000000) (imul_nn (2163405839/2500000000) (8653706519/10000000000) pt248.2 hd6.1 (by norm_num)) (imul_nx (-21969847/10000000000) (21969847/10000000000) pt248.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-2032699099/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1988168279/10000000000) := imul_px (-2032699099/10000000000) (-1988168279/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (862659173/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (27940781/80000000) := imul_nn (862659173/2500000000) (27940781/80000000) hp6 hs6 (by norm_num)
  have hS6 : (3187448523/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (646916457/500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (11536442139/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (2324299287/1000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6198223/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3122761/8388608) := rpow_mid 7 (by norm_num) rp308 rp309 h1 h2
  have hx7 : (2381569/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2391295/1048576) := imul_nn (2381569/1048576) (2391295/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4661/2048) (4863/1048576) (by norm_num) hx7
  have hc7 : (-1629071531/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-6445578593/10000000000) := cos_encl2 _ (4661/2048) (isub (-1629071531/2500000000) (-6445578593/10000000000) (imul_py (-810120901/1250000000) (-6480897509/10000000000) pt249.1 hd7.1 (by norm_num)) (imul_px (-8829729/2500000000) (8829729/2500000000) pt249.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (1896360387/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (7645637249/10000000000) := sin_encl2 _ (4661/2048) (iadd (1896360387/2500000000) (7645637249/10000000000) (imul_nn (475968653/625000000) (7615580349/10000000000) pt249.2 hd7.1 (by norm_num)) (imul_nx (-300569/100000000) (300569/100000000) pt249.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-2425766489/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-2381273119/10000000000) := imul_px (-2425766489/10000000000) (-2381273119/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (700596843/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2846181133/10000000000) := imul_nn (700596843/2500000000) (2846181133/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (10324027603/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (10557056021/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (517505433/200000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (26089174003/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5788841/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5836059/16777216) := rpow_mid 8 (by norm_num) rp310 rp311 h1 h2
  have hx8 : (636249/262144) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (638887/262144) := imul_nn (636249/262144) (638887/262144) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4981/2048) (1319/262144) (by norm_num) hx8
  have hc8 : (-3809945127/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1888559999/2500000000) := cos_encl2 _ (4981/2048) (isub (-3809945127/5000000000) (-1888559999/2500000000) (imul_py (-3793556573/5000000000) (-474188569/625000000) pt250.1 hd8.1 (by norm_num)) (imul_px (-8194277/2500000000) (8194277/2500000000) pt250.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3238006183/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (102381957/156250000) := sin_encl2 _ (4981/2048) (iadd (3238006183/5000000000) (102381957/156250000) (imul_nn (814273447/1250000000) (3257135019/5000000000) pt250.2 hd8.1 (by norm_num)) (imul_nx (-3817521/1000000000) (3817521/1000000000) pt250.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-331328281/1250000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-651632163/2500000000) := imul_px (-331328281/1250000000) (-651632163/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (2234495037/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (113965443/500000000) := imul_nn (2234495037/10000000000) (113965443/500000000) hp8 hs8 (by norm_num)
  have hS8 : (1534680271/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (7950527369/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (28109766687/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (28368482863/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1362561/4194304) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5497229/16777216) := rpow_mid 9 (by norm_num) rp312 rp313 h1 h2
  have hx9 : (2689149/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2700163/1048576) := imul_nn (2689149/1048576) (2700163/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5263/2048) (5507/1048576) (by norm_num) hx9
  have hc9 : (-8437872551/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4190459287/5000000000) := cos_encl2 _ (5263/2048) (isub (-8437872551/10000000000) (-4190459287/5000000000) (imul_py (-8409453551/10000000000) (-4204668787/5000000000) pt251.1 hd9.1 (by norm_num)) (imul_px (-28419/10000000) (28419/10000000) pt251.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (1073392081/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (5455365991/10000000000) := sin_encl2 _ (5263/2048) (iadd (1073392081/2000000000) (5455365991/10000000000) (imul_nn (1352781471/2500000000) (10568751/19531250) pt251.2 hd9.1 (by norm_num)) (imul_nx (-44165479/10000000000) (44165479/10000000000) pt251.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-1382378271/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1361312007/5000000000) := imul_px (-1382378271/5000000000) (-1361312007/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (217938749/1250000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (223438413/1250000000) := imul_nn (217938749/1250000000) (223438413/1250000000) hp9 hs9 (by norm_num)
  have hS9 : (4908644813/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1045580671/2000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (29853276679/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (30155990167/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5164175/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2605419/8388608) := rpow_mid 10 (by norm_num) rp314 rp315 h1 h2
  have hx10 : (2817943/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2829417/1048576) := imul_nn (2817943/1048576) (2829417/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5515/2048) (5737/1048576) (by norm_num) hx10
  have hc10 : (-9033759399/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8986154621/10000000000) := cos_encl2 _ (5515/2048) (isub (-9033759399/10000000000) (-8986154621/10000000000) (imul_py (-4505012219/5000000000) (-4504944791/5000000000) pt252.1 hd10.1 (by norm_num)) (imul_px (-23734961/10000000000) (23734961/10000000000) pt252.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (428877927/1000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (175497441/400000000) := sin_encl2 _ (5515/2048) (iadd (428877927/1000000000) (175497441/400000000) (imul_nn (2169037591/5000000000) (4338140113/10000000000) pt252.2 hd10.1 (by norm_num)) (imul_nx (-6161989/1250000000) (6161989/1250000000) pt252.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2805796669/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-1383008809/5000000000) := imul_px (-2805796669/10000000000) (-1383008809/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (1320124071/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (272538881/2000000000) := imul_nn (1320124071/10000000000) (272538881/2000000000) hp10 hs10 (by norm_num)
  have hS10 : (131428009/625000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2461885737/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (124693603/40000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (7879671143/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4918351/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4964641/16777216) := rpow_mid 11 (by norm_num) rp316 rp317 h1 h2
  have hx11 : (1467149/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1473267/524288) := imul_nn (1467149/524288) (1473267/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5743/2048) (3059/524288) (by norm_num) hx11
  have hc11 : (-4727760653/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-9416732433/10000000000) := cos_encl2 _ (5743/2048) (isub (-4727760653/5000000000) (-9416732433/10000000000) (imul_py (-4718103589/5000000000) (-9436046561/10000000000) pt253.1 hd11.1 (by norm_num)) (imul_px (-1207133/625000000) (1207133/625000000) pt253.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (3255173459/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (3365342407/10000000000) := sin_encl2 _ (5743/2048) (iadd (3255173459/10000000000) (3365342407/10000000000) (imul_nn (2586117/7812500) (1655143053/5000000000) pt253.2 hd11.1 (by norm_num)) (imul_nx (-55056301/10000000000) (55056301/10000000000) pt253.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2798036859/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1380288463/5000000000) := imul_px (-2798036859/10000000000) (-1380288463/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (954275467/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (995857531/10000000000) := imul_nn (954275467/10000000000) (995857531/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (-139037743/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (-298691189/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (32127676217/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (32514542103/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4704163/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1187513/4194304) := rpow_mid 12 (by norm_num) rp318 rp319 h1 h2
  have hx12 : (3041239/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (3053609/1048576) := imul_nn (3041239/1048576) (3053609/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (93/32) (6185/1048576) (by norm_num) hx12
  have hc12 : (-243452471/250000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-971042199/1000000000) := cos_encl2 _ (93/32) (isub (-243452471/250000000) (-971042199/1000000000) (imul_py (-4862172499/5000000000) (-1215521979/1250000000) pt254.1 hd12.1 (by norm_num)) (imul_px (-6876921/5000000000) (6876921/5000000000) pt254.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (284295337/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (2389120887/10000000000) := sin_encl2 _ (93/32) (iadd (284295337/1250000000) (2389120887/10000000000) (imul_nn (2331721509/10000000000) (1165881037/5000000000) pt254.2 hd12.1 (by norm_num)) (imul_nx (-57358813/10000000000) (57358813/10000000000) pt254.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2757100813/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2722704877/10000000000) := imul_px (-2757100813/10000000000) (-2722704877/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (25508339/400000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (676420239/10000000000) := imul_nn (25508339/400000000) (676420239/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-431536191/1250000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-1510698033/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (8191346173/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (16595481171/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (282211/1048576) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2280425/8388608) := rpow_mid 13 (by norm_num) rp320 rp321 h1 h2
  have hx13 : (1569601/524288) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1576127/524288) := imul_nn (1569601/524288) (1576127/524288) hT hL13 (by norm_num)
  have hd13 := dtrig _ (3) (3263/524288) (by norm_num) hx13
  have hc13 : (-9908707823/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9890950377/10000000000) := cos_encl2 _ (3) (isub (-9908707823/10000000000) (-9890950377/10000000000) (imul_py (-9899924967/10000000000) (-9899733233/10000000000) pt255.1 hd13.1 (by norm_num)) (imul_px (-1097857/1250000000) (1097857/1250000000) pt255.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (1349558797/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (1472814033/10000000000) := sin_encl2 _ (3) (iadd (1349558797/10000000000) (1472814033/10000000000) (imul_nn (1411172749/10000000000) (1411200081/10000000000) pt255.2 hd13.1 (by norm_num)) (imul_nx (-481359/78125000) (481359/78125000) pt255.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-134683043/500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1331012247/5000000000) := imul_px (-134683043/500000000) (-1331012247/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (181608361/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (10009533/250000000) := imul_nn (181608361/5000000000) (10009533/250000000) hp13 hs13 (by norm_num)
  have hS13 : (-1536487597/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-71042757/125000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (16564300707/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (16795671831/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1086837/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4392401/16777216) := rpow_mid 14 (by norm_num) rp322 rp323 h1 h2
  have hx14 : (1614915/524288) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1621437/524288) := imul_nn (1614915/524288) (1621437/524288) hT hL14 (by norm_num)
  have hd14 := dtrig _ (6321/2048) (3261/524288) (by norm_num) hx14
  have hc14 : (-1997643301/2000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-4990582117/5000000000) := cos_encl2 _ (6321/2048) (isub (-1997643301/2000000000) (-4990582117/5000000000) (imul_py (-499239347/500000000) (-9984593799/10000000000) pt256.1 hd14.1 (by norm_num)) (imul_px (-685913/2000000000) (685913/2000000000) pt256.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (24463713/500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (613492959/10000000000) := sin_encl2 _ (6321/2048) (iadd (24463713/500000000) (613492959/10000000000) (imul_nn (137844569/2500000000) (551388943/10000000000) pt256.2 hd14.1 (by norm_num)) (imul_nx (-3881501/625000000) (3881501/625000000) pt256.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-1307495003/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-323292571/1250000000) := imul_px (-1307495003/5000000000) (-323292571/1250000000) hp14 hc14 (by norm_num)
  have hi14 : (126781789/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (160617059/10000000000) := imul_nn (126781789/10000000000) (160617059/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-4380470197/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-1033720141/1250000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (33255383203/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (33751960721/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4196543/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (530147/2097152) := rpow_mid 15 (by norm_num) rp324 rp325 h1 h2
  have hx15 : (3314011/1048576) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (3327653/1048576) := imul_nn (3314011/1048576) (3327653/1048576) hT hL15 (by norm_num)
  have hd15 := dtrig _ (3243/1024) (6821/1048576) (by norm_num) hx15
  have hc15 : (-4999213279/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-9994910917/10000000000) := cos_encl2 _ (3243/1024) (isub (-4999213279/5000000000) (-9994910917/10000000000) (imul_py (-2499193623/2500000000) (-9996562983/10000000000) pt257.1 hd15.1 (by norm_num)) (imul_nx (-826033/5000000000) (826033/5000000000) pt257.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (-159498587/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-188933511/10000000000) := sin_encl2 _ (3243/1024) (iadd (-159498587/5000000000) (-188933511/10000000000) (imul_py (-25396803/1000000000) (-50792531/2000000000) pt257.2 hd15.1 (by norm_num)) (imul_nx (-8128643/1250000000) (8128643/1250000000) pt257.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-2527540133/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-1250030799/5000000000) := imul_px (-2527540133/10000000000) (-1250030799/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (-16128101/2000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-47258591/10000000000) := imul_px (-16128101/2000000000) (-47258591/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (-11288480527/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-5384911363/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (16587371349/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (3370470213/1000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4060213/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (4104431/16777216) := rpow_mid 16 (by norm_num) rp326 rp327 h1 h2
  have hx16 : (3393329/1048576) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3407055/1048576) := imul_nn (3393329/1048576) (3407055/1048576) hT hL16 (by norm_num)
  have hd16 := dtrig _ (6641/2048) (6863/1048576) (by norm_num) hx16
  have hc16 : (-1244444899/1250000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-4971068349/5000000000) := cos_encl2 _ (6641/2048) (isub (-1244444899/1250000000) (-4971068349/5000000000) (imul_py (-4974477247/5000000000) (-2487185349/2500000000) pt258.1 hd16.1 (by norm_num)) (imul_nx (-3302349/5000000000) (3302349/5000000000) pt258.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-537113659/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-235993139/2500000000) := sin_encl2 _ (6641/2048) (iadd (-537113659/5000000000) (-235993139/2500000000) (imul_py (-201822149/2000000000) (-1009089129/10000000000) pt258.2 hd16.1 (by norm_num)) (imul_nx (-65116573/10000000000) (65116573/10000000000) pt258.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-2435559379/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-2406072179/10000000000) := imul_px (-2435559379/10000000000) (-2406072179/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (-262802357/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-28556061/1250000000) := imul_px (-262802357/10000000000) (-28556061/1250000000) hp16 hs16 (by norm_num)
  have hS16 : (-6862019953/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-2635178981/2000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (32911940341/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (16738126821/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (984047/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1989999/8388608) := rpow_mid 17 (by norm_num) rp328 rp329 h1 h2
  have hx17 : (3467411/1048576) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (3481453/1048576) := imul_nn (3467411/1048576) (3481453/1048576) hT hL17 (by norm_num)
  have hd17 := dtrig _ (3393/1024) (7021/1048576) (by norm_num) hx17
  have hc17 : (-4932047633/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-9840969751/10000000000) := cos_encl2 _ (3393/1024) (isub (-4932047633/5000000000) (-9840969751/10000000000) (imul_py (-492632147/500000000) (-9852422077/10000000000) pt259.1 hd17.1 (by norm_num)) (imul_nx (-5726163/5000000000) (5726163/5000000000) pt259.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-888179403/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-822189423/5000000000) := sin_encl2 _ (3393/1024) (iadd (-888179403/5000000000) (-822189423/5000000000) (imul_py (-1710387997/10000000000) (-342069931/2000000000) pt259.2 hd17.1 (by norm_num)) (imul_nx (-65970809/10000000000) (65970809/10000000000) pt259.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-585005871/2500000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-2308839979/10000000000) := imul_px (-585005871/2500000000) (-2308839979/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (-421399147/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-192898043/5000000000) := imul_px (-421399147/10000000000) (-192898043/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (-1606406339/1000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-3871183721/2500000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (16245270597/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (8272614389/2500000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (1911363/8388608) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (483267/2097152) := rpow_mid 18 (by norm_num) rp330 rp331 h1 h2
  have hx18 : (3537463/1048576) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (3551689/1048576) := imul_nn (3537463/1048576) (3551689/1048576) hT hL18 (by norm_num)
  have hd18 := dtrig _ (6923/2048) (7113/1048576) (by norm_num) hx18
  have hc18 : (-9732320203/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9700008607/10000000000) := cos_encl2 _ (6923/2048) (isub (-9732320203/10000000000) (-9700008607/10000000000) (imul_py (-9716276181/10000000000) (-9716052629/10000000000) pt260.1 hd18.1 (by norm_num)) (imul_nx (-8022011/5000000000) (8022011/5000000000) pt260.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-1215534619/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-2299194383/10000000000) := sin_encl2 _ (6923/2048) (iadd (-1215534619/5000000000) (-2299194383/10000000000) (imul_py (-118257951/500000000) (-2365104601/10000000000) pt260.2 hd18.1 (by norm_num)) (imul_nx (-32955109/5000000000) (32955109/5000000000) pt260.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-560678147/2500000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1105084273/5000000000) := imul_px (-560678147/2500000000) (-1105084273/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (-70026847/1250000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-130969139/2500000000) := imul_px (-70026847/1250000000) (-130969139/2500000000) hp18 hs18 (by norm_num)
  have hS18 : (-9153387989/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-1769490343/1000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (15965163209/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (32566581/10000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3718411/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3761431/16777216) := rpow_mid 19 (by norm_num) rp332 rp333 h1 h2
  have hx19 : (1801827/524288) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (1809309/524288) := imul_nn (1801827/524288) (1809309/524288) hT hL19 (by norm_num)
  have hd19 := dtrig _ (7053/2048) (3741/524288) (by norm_num) hx19
  have hc19 : (-1913583361/2000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9525193403/10000000000) := cos_encl2 _ (7053/2048) (isub (-1913583361/2000000000) (-9525193403/10000000000) (imul_py (-9546676619/10000000000) (-9546433589/10000000000) pt261.1 hd19.1 (by norm_num)) (imul_nx (-10620093/5000000000) (10620093/5000000000) pt261.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-3044856671/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-581708469/2000000000) := sin_encl2 _ (7053/2048) (iadd (-3044856671/10000000000) (-581708469/2000000000) (imul_py (-1488368699/5000000000) (-1488330809/5000000000) pt261.2 hd19.1 (by norm_num)) (imul_nx (-68119273/10000000000) (68119273/10000000000) pt261.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-2145115071/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-2111112113/10000000000) := imul_px (-2145115071/10000000000) (-2111112113/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-341326543/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-322316761/5000000000) := imul_px (-341326543/5000000000) (-322316761/5000000000) hp19 hs19 (by norm_num)
  have hS19 : (-20451891049/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-19806015543/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (7811918333/2500000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (15960973739/5000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3622081/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3664721/16777216) := rpow_mid 20 (by norm_num) rp334 rp335 h1 h2
  have hx20 : (916511/262144) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (920289/262144) := imul_nn (916511/262144) (920289/262144) hT hL20 (by norm_num)
  have hd20 := dtrig _ (7175/2048) (1889/262144) (by norm_num) hx20
  have hc20 : (-1172253793/1250000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-1865354381/2000000000) := cos_encl2 _ (7175/2048) (isub (-1172253793/1250000000) (-1865354381/2000000000) (imul_py (-1870504507/2000000000) (-4676139857/5000000000) pt262.1 hd20.1 (by norm_num)) (imul_nx (-25507809/10000000000) (25507809/10000000000) pt262.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-721442691/2000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-3472333683/10000000000) := sin_encl2 _ (7175/2048) (iadd (-721442691/2000000000) (-3472333683/10000000000) (imul_py (-1769909761/5000000000) (-13827061/39062500) pt262.2 hd20.1 (by norm_num)) (imul_nx (-67393933/10000000000) (67393933/10000000000) pt262.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-204848437/1000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-100679169/500000000) := imul_px (-204848437/1000000000) (-100679169/500000000) hp20 hc20 (by norm_num)
  have hi20 : (-787939483/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-749652019/10000000000) := imul_px (-787939483/10000000000) (-749652019/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-22500375419/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-21819598923/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (30459733849/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (31172295459/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3532769/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1787519/8388608) := rpow_mid 21 (by norm_num) rp336 rp337 h1 h2
  have hx21 : (1862949/524288) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1870555/524288) := imul_nn (1862949/524288) (1870555/524288) hT hL21 (by norm_num)
  have hd21 := dtrig _ (1823/512) (3803/524288) (by norm_num) hx21
  have hc21 : (-1145582113/1250000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-2276350033/2500000000) := cos_encl2 _ (1823/512) (isub (-1145582113/1250000000) (-2276350033/2500000000) (imul_py (-9135148681/10000000000) (-1826981671/2000000000) pt263.1 hd21.1 (by norm_num)) (imul_nx (-29508223/10000000000) (29508223/10000000000) pt263.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-4134316557/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-250105203/625000000) := sin_encl2 _ (1823/512) (iadd (-4134316557/10000000000) (-250105203/625000000) (imul_py (-2034026707/5000000000) (-4067946391/10000000000) pt263.2 hd21.1 (by norm_num)) (imul_nx (-66263143/10000000000) (66263143/10000000000) pt263.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-390577277/2000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-958659509/5000000000) := imul_px (-390577277/2000000000) (-958659509/5000000000) hp21 hc21 (by norm_num)
  have hi21 : (-220244211/2500000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-168526441/2000000000) := imul_px (-220244211/2500000000) (-168526441/2000000000) hp21 hs21 (by norm_num)
  have hS21 : (-6113315451/2500000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-23736917941/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (5915751401/2000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (15164831627/5000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3449663/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (1745787/8388608) := rpow_mid 22 (by norm_num) rp338 rp339 h1 h2
  have hx22 : (3783079/1048576) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (3798617/1048576) := imul_nn (3783079/1048576) (3798617/1048576) hT hL22 (by norm_num)
  have hd22 := dtrig _ (1851/512) (7769/1048576) (by norm_num) hx22
  have hc22 : (-446646303/500000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-1773018313/2000000000) := cos_encl2 _ (1851/512) (isub (-446646303/500000000) (-1773018313/2000000000) (imul_py (-4449565471/5000000000) (-8898886683/10000000000) pt264.1 hd22.1 (by norm_num)) (imul_nx (-16897559/5000000000) (16897559/5000000000) pt264.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-4627235699/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-2247620737/5000000000) := sin_encl2 _ (1851/512) (iadd (-4627235699/10000000000) (-2247620737/5000000000) (imul_py (-912260237/2000000000) (-1140293997/2500000000) pt264.2 hd22.1 (by norm_num)) (imul_nx (-32967257/5000000000) (32967257/5000000000) pt264.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-232383403/1250000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-364560823/2000000000) := imul_px (-232383403/1250000000) (-364560823/2000000000) hp22 hc22 (by norm_num)
  have hi22 : (-48149633/500000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-92429329/1000000000) := imul_px (-48149633/500000000) (-92429329/1000000000) hp22 hs22 (by norm_num)
  have hS22 : (-6578082257/2500000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-3194965257/1250000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (5723152869/2000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (7351342491/2500000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (210755/1048576) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (3413641/16777216) := rpow_mid 23 (by norm_num) rp340 rp341 h1 h2
  have hx23 : (119917/32768) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (120403/32768) := imul_nn (119917/32768) (120403/32768) hT hL23 (by norm_num)
  have hd23 := dtrig _ (3755/1024) (243/32768) (by norm_num) hx23
  have hc23 : (-8688430657/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-215345097/250000000) := cos_encl2 _ (3755/1024) (isub (-8688430657/10000000000) (-215345097/250000000) (imul_py (-865123621/1000000000) (-8650998327/10000000000) pt265.1 hd23.1 (by norm_num)) (imul_nx (-37194447/10000000000) (37194447/10000000000) pt265.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-5079742501/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-990258681/2000000000) := sin_encl2 _ (3755/1024) (iadd (-5079742501/10000000000) (-990258681/2000000000) (imul_py (-501558691/1000000000) (-1253862249/2500000000) pt265.2 hd23.1 (by norm_num)) (imul_nx (-64155591/10000000000) (64155591/10000000000) pt265.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-883912537/5000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-1731302487/10000000000) := imul_px (-883912537/5000000000) (-1731302487/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-258392353/2500000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-497584267/5000000000) := imul_px (-258392353/2500000000) (-497584267/5000000000) hp23 hs23 (by norm_num)
  have hS23 : (-14040077051/5000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-27291024543/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (27582194933/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (2841020143/1000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3299435/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (208791/1048576) := rpow_mid 24 (by norm_num) rp342 rp343 h1 h2
  have hx24 : (3889495/1048576) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (3905193/1048576) := imul_nn (3889495/1048576) (3905193/1048576) hT hL24 (by norm_num)
  have hd24 := dtrig _ (1903/512) (7849/1048576) (by norm_num) hx24
  have hc24 : (-1686306641/2000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (-4174928083/5000000000) := cos_encl2 _ (1903/512) (isub (-1686306641/2000000000) (-4174928083/5000000000) (imul_py (-8390812223/10000000000) (-2097644287/2500000000) pt266.1 hd24.1 (by norm_num)) (imul_nx (-20360491/5000000000) (20360491/5000000000) pt266.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24 : (-687858763/1250000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (-672137587/1250000000) := sin_encl2 _ (1903/512) (iadd (-687858763/1250000000) (-672137587/1250000000) (imul_py (-1360015401/2500000000) (-1359977299/2500000000) pt266.2 hd24.1 (by norm_num)) (imul_nx (-125617/20000000) (125617/20000000) pt266.1 hd24.2 (by norm_num)) (by norm_num))
  have hr24 : (-209859401/1250000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (-3284193/20000000) := imul_px (-209859401/1250000000) (-3284193/20000000) hp24 hc24 (by norm_num)
  have hi24 : (-109572387/1000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (-1057469501/10000000000) := imul_px (-109572387/1000000000) (-1057469501/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (-2975902931/1000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (-28933121043/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (26486471063/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (27352731929/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (3231227/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (3272117/16777216) := rpow_mid 25 (by norm_num) rp344 rp345 h1 h2
  have hx25 : (3939533/1048576) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (3955507/1048576) := imul_nn (3939533/1048576) (3955507/1048576) hT hL25 (by norm_num)
  have hd25 := dtrig _ (3855/1024) (7987/1048576) (by norm_num) hx25
  have hc25 : (-8165438077/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (-8076309171/10000000000) := cos_encl2 _ (3855/1024) (isub (-8165438077/10000000000) (-8076309171/10000000000) (imul_py (-8120991417/10000000000) (-8120755831/10000000000) pt267.1 hd25.1 (by norm_num)) (imul_nx (-2222333/500000000) (2222333/500000000) pt267.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25 : (-1474263093/2500000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (-5773167963/10000000000) := sin_encl2 _ (3855/1024) (iadd (-1474263093/2500000000) (-5773167963/10000000000) (imul_py (-2917597403/5000000000) (-5835025529/10000000000) pt267.2 hd25.1 (by norm_num)) (imul_nx (-30928783/5000000000) (30928783/5000000000) pt267.1 hd25.2 (by norm_num)) (by norm_num))
  have hr25 : (-796266459/5000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (-1555465951/10000000000) := imul_px (-796266459/5000000000) (-1555465951/10000000000) hp25 hc25 (by norm_num)
  have hi25 : (-575061003/5000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (-22237797/200000000) := imul_px (-575061003/5000000000) (-22237797/200000000) hp25 hs25 (by norm_num)
  have hS25 : (-7837890557/2500000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (-15244293497/5000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (25336349057/10000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (26240842079/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (3167023/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (400949/2097152) := rpow_mid 26 (by norm_num) rp346 rp347 h1 h2
  have hx26 : (1993767/524288) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (2001881/524288) := imul_nn (1993767/524288) (2001881/524288) hT hL26 (by norm_num)
  have hd26 := dtrig _ (1951/512) (4057/524288) (by norm_num) hx26
  have hc26 : (-1578539131/2000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-7796482499/10000000000) := cos_encl2 _ (1951/512) (isub (-1578539131/2000000000) (-7796482499/10000000000) (imul_py (-784470651/1000000000) (-1961117911/2500000000) pt268.1 hd26.1 (by norm_num)) (imul_nx (-9597829/2000000000) (9597829/2000000000) pt268.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26 : (-3131181333/5000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (-3070385267/5000000000) := sin_encl2 _ (1951/512) (iadd (-3131181333/5000000000) (-3070385267/5000000000) (imul_py (-6201659437/10000000000) (-6201473763/10000000000) pt268.2 hd26.1 (by norm_num)) (imul_nx (-60703229/10000000000) (60703229/10000000000) pt268.1 hd26.2 (by norm_num)) (by norm_num))
  have hr26 : (-754491909/5000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-735868197/5000000000) := imul_px (-754491909/5000000000) (-735868197/5000000000) hp26 hc26 (by norm_num)
  have hi26 : (-598642361/5000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (-1159188837/10000000000) := imul_px (-598642361/5000000000) (-1159188837/10000000000) hp26 hs26 (by norm_num)
  have hS26 : (-16430273023/5000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (-7990080847/2500000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (4827812867/2000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (12540826621/5000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (1553223/8388608) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (196669/1048576) := rpow_mid 27 (by norm_num) rp348 rp349 h1 h2
  have hx27 : (4033531/1048576) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (4049925/1048576) := imul_nn (4033531/1048576) (4049925/1048576) hT hL27 (by norm_num)
  have hd27 := dtrig _ (3947/1024) (8197/1048576) (by norm_num) hx27
  have hc27 : (-3807907021/5000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-7513328353/10000000000) := cos_encl2 _ (3947/1024) (isub (-3807907021/5000000000) (-7513328353/10000000000) (imul_py (-7564686767/10000000000) (-1891113907/2500000000) pt269.1 hd27.1 (by norm_num)) (imul_nx (-2045091/400000000) (2045091/400000000) pt269.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27 : (-3299717213/5000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (-6480964213/10000000000) := sin_encl2 _ (3947/1024) (iadd (-3299717213/5000000000) (-6480964213/10000000000) (imul_py (-6540299239/10000000000) (-32700497/50000000) pt269.2 hd27.1 (by norm_num)) (imul_nx (-59135187/10000000000) (59135187/10000000000) pt269.1 hd27.2 (by norm_num)) (by norm_num))
  have hr27 : (-1428408177/10000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-347789359/2500000000) := imul_px (-1428408177/10000000000) (-347789359/2500000000) hp27 hc27 (by norm_num)
  have hi27 : (-77361117/625000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (-1200006327/10000000000) := imul_px (-77361117/625000000) (-1200006327/10000000000) hp27 hs27 (by norm_num)
  have hS27 : (-34288954223/10000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (-4168935103/1250000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (22901286463/10000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (4776329383/2000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (1524585/8388608) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (772281/4194304) := rpow_mid 28 (by norm_num) rp350 rp351 h1 h2
  have hx28 : (4077931/1048576) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (4094613/1048576) := imul_nn (4077931/1048576) (4094613/1048576) hT hL28 (by norm_num)
  have hd28 := dtrig _ (7981/2048) (8341/1048576) (by norm_num) hx28
  have hc28 : (-7334644757/10000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-7225346497/10000000000) := cos_encl2 _ (7981/2048) (isub (-7334644757/10000000000) (-7225346497/10000000000) (imul_py (-7280110791/10000000000) (-7279880463/10000000000) pt270.1 hd28.1 (by norm_num)) (imul_nx (-27266983/5000000000) (27266983/5000000000) pt270.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28 : (-3456781997/5000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (-6797526393/10000000000) := sin_encl2 _ (7981/2048) (iadd (-3456781997/5000000000) (-6797526393/10000000000) (imul_py (-6855653643/10000000000) (-856929593/1250000000) pt270.2 hd28.1 (by norm_num)) (imul_nx (-57910351/10000000000) (57910351/10000000000) pt270.1 hd28.2 (by norm_num)) (by norm_num))
  have hr28 : (-675249909/5000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-1313168393/10000000000) := imul_px (-675249909/5000000000) (-1313168393/10000000000) hp28 hc28 (by norm_num)
  have hi28 : (-1272967843/10000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (-1235414359/10000000000) := imul_px (-1272967843/10000000000) (-1235414359/10000000000) hp28 hs28 (by norm_num)
  have hS28 : (-35639454041/10000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (-34664649217/10000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (1081415931/500000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (5661558139/2500000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (2994905/16777216) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (758641/4194304) := rpow_mid 29 (by norm_num) rp352 rp353 h1 h2
  have hx29 : (2060413/524288) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (2068867/524288) := imul_nn (2060413/524288) (2068867/524288) hT hL29 (by norm_num)
  have hd29 := dtrig _ (8065/2048) (4227/524288) (by norm_num) hx29
  have hc29 : (-352525549/500000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-1733754419/2500000000) := cos_encl2 _ (8065/2048) (isub (-352525549/500000000) (-1733754419/2500000000) (imul_py (-3496438983/5000000000) (-699265069/1000000000) pt271.1 hd29.1 (by norm_num)) (imul_nx (-28816507/5000000000) (28816507/5000000000) pt271.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29 : (-7204781581/10000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (-1772947753/2500000000) := sin_encl2 _ (8065/2048) (iadd (-7204781581/10000000000) (-1772947753/2500000000) (imul_py (-3574201231/5000000000) (-7148170131/10000000000) pt271.2 hd29.1 (by norm_num)) (imul_nx (-56379119/10000000000) (56379119/10000000000) pt271.1 hd29.2 (by norm_num)) (by norm_num))
  have hr29 : (-637627447/5000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-1237971729/10000000000) := imul_px (-637627447/5000000000) (-1237971729/10000000000) hp29 hc29 (by norm_num)
  have hi29 : (-1303158451/10000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (-1265957377/10000000000) := imul_px (-1303158451/10000000000) (-1265957377/10000000000) hp29 hs29 (by norm_num)
  have hS29 : (-7382941787/2000000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (-17951310473/5000000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (20325160169/10000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (21380275179/10000000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (2943397/16777216) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (2982769/16777216) := rpow_mid 30 (by norm_num) rp354 rp355 h1 h2
  have hx30 : (4162673/1048576) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (4179855/1048576) := imul_nn (4162673/1048576) (4179855/1048576) hT hL30 (by norm_num)
  have hd30 := dtrig _ (8147/2048) (8591/1048576) (by norm_num) hx30
  have hc30 : (-1690486997/2500000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-1660024083/2500000000) := cos_encl2 _ (8147/2048) (isub (-1690486997/2500000000) (-1660024083/2500000000) (imul_py (-1340226923/2000000000) (-1340181941/2000000000) pt272.1 hd30.1 (by norm_num)) (imul_nx (-60813373/10000000000) (60813373/10000000000) pt272.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30 : (-7477489309/10000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-7367435177/10000000000) := sin_encl2 _ (8147/2048) (iadd (-7477489309/10000000000) (-7367435177/10000000000) (imul_py (-1484517361/2000000000) (-7422337681/10000000000) pt272.2 hd30.1 (by norm_num)) (imul_nx (-6862813/1250000000) (6862813/1250000000) pt272.1 hd30.2 (by norm_num)) (by norm_num))
  have hr30 : (-1202185681/10000000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-1164939381/10000000000) := imul_px (-1202185681/10000000000) (-1164939381/10000000000) hp30 hc30 (by norm_num)
  have hi30 : (-265879909/2000000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-323135951/2500000000) := imul_px (-265879909/2000000000) (-323135951/2500000000) hp30 hs30 (by norm_num)
  have hS30 : (-4764611827/1250000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-37067560327/10000000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (1187235039/625000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (160701851/80000000) := SI_step 29 hI29 hi30 (by norm_num)
  have hL31 := logb31
  have hp31 : (1447211/8388608) ≤ (((31:ℕ)):ℝ)^(-σ) ∧ (((31:ℕ)):ℝ)^(-σ) ≤ (1466757/8388608) := rpow_mid 31 (by norm_num) rp356 rp357 h1 h2
  have hx31 : (1050679/262144) ≤ t * Real.log (((31:ℕ)):ℝ) ∧ t * Real.log (((31:ℕ)):ℝ) ≤ (1054921/262144) := imul_nn (1050679/262144) (1054921/262144) hT hL31 (by norm_num)
  have hd31 := dtrig _ (8225/2048) (2121/262144) (by norm_num) hx31
  have hc31 : (-1295144821/2000000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ≤ (-6351360437/10000000000) := cos_encl2 _ (8225/2048) (isub (-1295144821/2000000000) (-6351360437/10000000000) (imul_py (-6413647237/10000000000) (-1282687461/2000000000) pt273.1 hd31.1 (by norm_num)) (imul_nx (-15519217/2500000000) (15519217/2500000000) pt273.2 hd31.2 (by norm_num)) (by norm_num))
  have hs31 : (-308970161/400000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ≤ (-1190659/1562500) := sin_encl2 _ (8225/2048) (iadd (-308970161/400000000) (-1190659/1562500) (imul_py (-7672361379/10000000000) (-3836055123/5000000000) pt273.2 hd31.1 (by norm_num)) (imul_nx (-25946323/5000000000) (25946323/5000000000) pt273.1 hd31.2 (by norm_num)) (by norm_num))
  have hr31 : (-141535903/1250000000) ≤ rr 31 σ t ∧ rr 31 σ t ≤ (-1095743023/10000000000) := imul_px (-141535903/1250000000) (-1095743023/10000000000) hp31 hc31 (by norm_num)
  have hi31 : (-337648501/2500000000) ≤ ii 31 σ t ∧ ii 31 σ t ≤ (-1314647523/10000000000) := imul_px (-337648501/2500000000) (-1314647523/10000000000) hp31 hs31 (by norm_num)
  have hS31 : (-490614773/125000000) ≤ SR 31 σ t ∧ SR 31 σ t ≤ (-763266067/200000000) := SR_step 30 hS30 hr31 (by norm_num)
  have hI31 : (882258331/500000000) ≤ SI 31 σ t ∧ SI 31 σ t ≤ (4693270963/2500000000) := SI_step 30 hI30 hi31 (by norm_num)
  have hL32 := logb32
  have hp32 : (2847777/16777216) ≤ (((32:ℕ)):ℝ)^(-σ) ∧ (((32:ℕ)):ℝ)^(-σ) ≤ (1443299/8388608) := rpow_mid 32 (by norm_num) rp358 rp359 h1 h2
  have hx32 : (4241527/1048576) ≤ t * Real.log (((32:ℕ)):ℝ) ∧ t * Real.log (((32:ℕ)):ℝ) ≤ (4258697/1048576) := imul_nn (4241527/1048576) (4258697/1048576) hT hL32 (by norm_num)
  have hd32 := dtrig _ (8301/2048) (8585/1048576) (by norm_num) hx32
  have hc32 : (-6189301229/10000000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ≤ (-6059654331/10000000000) := cos_encl2 _ (8301/2048) (isub (-6189301229/10000000000) (-6059654331/10000000000) (imul_py (-95696569/156250000) (-765546893/1250000000) pt274.1 hd32.1 (by norm_num)) (imul_nx (-64720813/10000000000) (64720813/10000000000) pt274.2 hd32.2 (by norm_num)) (by norm_num))
  have hs32 : (-3977587359/5000000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ≤ (-785462229/1000000000) := sin_encl2 _ (8301/2048) (iadd (-3977587359/5000000000) (-785462229/1000000000) (imul_py (-7905030977/10000000000) (-7904766031/10000000000) pt274.2 hd32.1 (by norm_num)) (imul_nx (-50143741/10000000000) (50143741/10000000000) pt274.1 hd32.2 (by norm_num)) (by norm_num))
  have hr32 : (-1064898047/10000000000) ≤ rr 32 σ t ∧ rr 32 σ t ≤ (-257142547/2500000000) := imul_px (-1064898047/10000000000) (-257142547/2500000000) hp32 hc32 (by norm_num)
  have hi32 : (-136872479/1000000000) ≤ ii 32 σ t ∧ ii 32 σ t ≤ (-333312343/2500000000) := imul_px (-136872479/1000000000) (-333312343/2500000000) hp32 hs32 (by norm_num)
  have hS32 : (-40314079887/10000000000) ≤ SR 32 σ t ∧ SR 32 σ t ≤ (-19595936769/5000000000) := SR_step 31 hS31 hr32 (by norm_num)
  have hI32 : (1627644183/1000000000) ≤ SI 32 σ t ∧ SI 32 σ t ≤ (217997931/125000000) := SI_step 31 hI31 hi32 (by norm_num)
  have hL33 := logb33
  have hp33 : (1401643/8388608) ≤ (((33:ℕ)):ℝ)^(-σ) ∧ (((33:ℕ)):ℝ)^(-σ) ≤ (1420921/8388608) := rpow_mid 33 (by norm_num) rp360 rp361 h1 h2
  have hx33 : (2139661/524288) ≤ t * Real.log (((33:ℕ)):ℝ) ∧ t * Real.log (((33:ℕ)):ℝ) ≤ (2148339/524288) := imul_nn (2139661/524288) (2148339/524288) hT hL33 (by norm_num)
  have hd33 := dtrig _ (8375/2048) (4339/524288) (by norm_num) hx33
  have hc33 : (-5902224217/10000000000) ≤ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ≤ (-288380191/500000000) := cos_encl2 _ (8375/2048) (isub (-5902224217/10000000000) (-288380191/500000000) (imul_py (-1458753483/2500000000) (-1166962821/2000000000) pt275.1 hd33.1 (by norm_num)) (imul_nx (-13442057/2000000000) (13442057/2000000000) pt275.2 hd33.2 (by norm_num)) (by norm_num))
  have hs33 : (-816941187/1000000000) ≤ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ≤ (-8072552769/10000000000) := sin_encl2 _ (8375/2048) (iadd (-816941187/1000000000) (-8072552769/10000000000) (imul_py (-4060560689/5000000000) (-8120843261/10000000000) pt275.2 hd33.1 (by norm_num)) (imul_nx (-12072623/2500000000) (12072623/2500000000) pt275.1 hd33.2 (by norm_num)) (by norm_num))
  have hr33 : (-999759953/10000000000) ≤ rr 33 σ t ∧ rr 33 σ t ≤ (-963702383/10000000000) := imul_px (-999759953/10000000000) (-963702383/10000000000) hp33 hc33 (by norm_num)
  have hi33 : (-1383792029/10000000000) ≤ ii 33 σ t ∧ ii 33 σ t ≤ (-1348833689/10000000000) := imul_px (-1383792029/10000000000) (-1348833689/10000000000) hp33 hs33 (by norm_num)
  have hS33 : (-258211499/62500000) ≤ SR 33 σ t ∧ SR 33 σ t ≤ (-40155575921/10000000000) := SR_step 32 hS32 hr33 (by norm_num)
  have hI33 : (14892649801/10000000000) ≤ SI 33 σ t ∧ SI 33 σ t ≤ (16091000791/10000000000) := SI_step 32 hI32 hi33 (by norm_num)
  have hL34 := logb34
  have hp34 : (690197/4194304) ≤ (((34:ℕ)):ℝ)^(-σ) ∧ (((34:ℕ)):ℝ)^(-σ) ≤ (2799085/16777216) := rpow_mid 34 (by norm_num) rp362 rp363 h1 h2
  have hx34 : (539439/131072) ≤ t * Real.log (((34:ℕ)):ℝ) ∧ t * Real.log (((34:ℕ)):ℝ) ≤ (541649/131072) := imul_nn (539439/131072) (541649/131072) hT hL34 (by norm_num)
  have hd34 := dtrig _ (4223/1024) (1105/131072) (by norm_num) hx34
  have hc34 : (-56201503/100000000) ≤ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ≤ (-273984767/500000000) := cos_encl2 _ (4223/1024) (isub (-56201503/100000000) (-273984767/500000000) (imul_py (-1110004287/2000000000) (-1109964841/2000000000) pt276.1 hd34.1 (by norm_num)) (imul_nx (-14025773/2000000000) (14025773/2000000000) pt276.2 hd34.2 (by norm_num)) (by norm_num))
  have hs34 : (-4182639261/5000000000) ≤ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ≤ (-516962763/625000000) := sin_encl2 _ (4223/1024) (iadd (-4182639261/5000000000) (-516962763/625000000) (imul_py (-8318489171/10000000000) (-8318193559/10000000000) pt276.2 hd34.1 (by norm_num)) (imul_nx (-46789351/10000000000) (46789351/10000000000) pt276.1 hd34.2 (by norm_num)) (by norm_num))
  have hr34 : (-468828631/5000000000) ≤ rr 34 σ t ∧ rr 34 σ t ≤ (-7044653/78125000) := imul_px (-468828631/5000000000) (-7044653/78125000) hp34 hc34 (by norm_num)
  have hi34 : (-697825123/5000000000) ≤ ii 34 σ t ∧ ii 34 σ t ≤ (-1361107437/10000000000) := imul_px (-697825123/5000000000) (-1361107437/10000000000) hp34 hs34 (by norm_num)
  have hS34 : (-21125748551/5000000000) ≤ SR 34 σ t ∧ SR 34 σ t ≤ (-8211458301/2000000000) := SR_step 33 hS33 hr34 (by norm_num)
  have hI34 : (2699399911/2000000000) ≤ SI 34 σ t ∧ SI 34 σ t ≤ (7364946677/5000000000) := SI_step 33 hI33 hi34 (by norm_num)
  have hL35 := logb35
  have hp35 : (1360069/8388608) ≤ (((35:ℕ)):ℝ)^(-σ) ∧ (((35:ℕ)):ℝ)^(-σ) ≤ (344773/2097152) := rpow_mid 35 (by norm_num) rp364 rp365 h1 h2
  have hx35 : (543917/131072) ≤ t * Real.log (((35:ℕ)):ℝ) ∧ t * Real.log (((35:ℕ)):ℝ) ≤ (546131/131072) := imul_nn (543917/131072) (546131/131072) hT hL35 (by norm_num)
  have hd35 := dtrig _ (2129/512) (1107/131072) (by norm_num) hx35
  have hc35 : (-5334328427/10000000000) ≤ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ≤ (-5190507559/10000000000) := cos_encl2 _ (2129/512) (isub (-5334328427/10000000000) (-5190507559/10000000000) (imul_py (-2631255919/5000000000) (-1315581037/2500000000) pt277.1 hd35.1 (by norm_num)) (imul_nx (-71816589/10000000000) (71816589/10000000000) pt277.2 hd35.2 (by norm_num)) (by norm_num))
  have hs35 : (-8547737473/10000000000) ≤ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ≤ (-8458542587/10000000000) := sin_encl2 _ (2129/512) (iadd (-8547737473/10000000000) (-8458542587/10000000000) (imul_py (-8503291667/10000000000) (-8502988393/10000000000) pt277.2 hd35.1 (by norm_num)) (imul_nx (-22222903/5000000000) (22222903/5000000000) pt277.1 hd35.2 (by norm_num)) (by norm_num))
  have hr35 : (-35078667/400000000) ≤ rr 35 σ t ∧ rr 35 σ t ≤ (-841551831/10000000000) := imul_px (-35078667/400000000) (-841551831/10000000000) hp35 hc35 (by norm_num)
  have hi35 : (-702626489/5000000000) ≤ ii 35 σ t ∧ ii 35 σ t ≤ (-685703847/5000000000) := imul_px (-702626489/5000000000) (-685703847/5000000000) hp35 hs35 (by norm_num)
  have hS35 : (-43128463777/10000000000) ≤ SR 35 σ t ∧ SR 35 σ t ≤ (-5237355417/1250000000) := SR_step 34 hS34 hr35 (by norm_num)
  have hI35 : (12091746577/10000000000) ≤ SI 35 σ t ∧ SI 35 σ t ≤ (667924283/500000000) := SI_step 34 hI34 hi35 (by norm_num)
  have hL36 := logb36
  have hp36 : (2681207/16777216) ≤ (((36:ℕ)):ℝ)^(-σ) ∧ (((36:ℕ)):ℝ)^(-σ) ≤ (84969/524288) := rpow_mid 36 (by norm_num) rp366 rp367 h1 h2
  have hx36 : (4385563/1048576) ≤ t * Real.log (((36:ℕ)):ℝ) ∧ t * Real.log (((36:ℕ)):ℝ) ≤ (4403429/1048576) := imul_nn (4385563/1048576) (4403429/1048576) hT hL36 (by norm_num)
  have hd36 := dtrig _ (8583/2048) (8933/1048576) (by norm_num) hx36
  have hc36 : (-5055430387/10000000000) ≤ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ≤ (-122687807/250000000) := cos_encl2 _ (8583/2048) (isub (-5055430387/10000000000) (-122687807/250000000) (imul_py (-124539043/250000000) (-4981380947/10000000000) pt278.1 hd36.1 (by norm_num)) (imul_nx (-73868667/10000000000) (73868667/10000000000) pt278.2 hd36.2 (by norm_num)) (by norm_num))
  have hs36 : (-8713312031/10000000000) ≤ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ≤ (-862811981/1000000000) := sin_encl2 _ (8583/2048) (iadd (-8713312031/10000000000) (-862811981/1000000000) (imul_py (-4335436623/5000000000) (-1734111719/2000000000) pt278.2 hd36.1 (by norm_num)) (imul_nx (-8487757/2000000000) (8487757/2000000000) pt278.1 hd36.2 (by norm_num)) (by norm_num))
  have hr36 : (-204827721/2500000000) ≤ rr 36 σ t ∧ rr 36 σ t ≤ (-78428127/1000000000) := imul_px (-204827721/2500000000) (-78428127/1000000000) hp36 hc36 (by norm_num)
  have hi36 : (-353031831/2500000000) ≤ ii 36 σ t ∧ ii 36 σ t ≤ (-689440227/5000000000) := imul_px (-353031831/2500000000) (-689440227/5000000000) hp36 hs36 (by norm_num)
  have hS36 : (-43947774661/10000000000) ≤ SR 36 σ t ∧ SR 36 σ t ≤ (-21341562303/5000000000) := SR_step 35 hS35 hr36 (by norm_num)
  have hI36 : (10679619253/10000000000) ≤ SI 36 σ t ∧ SI 36 σ t ≤ (5989802603/5000000000) := SI_step 35 hI35 hi36 (by norm_num)
  have hL37 := logb37
  have hp37 : (2643877/16777216) ≤ (((37:ℕ)):ℝ)^(-σ) ∧ (((37:ℕ)):ℝ)^(-σ) ≤ (2681439/16777216) := rpow_mid 37 (by norm_num) rp368 rp369 h1 h2
  have hx37 : (4419347/1048576) ≤ t * Real.log (((37:ℕ)):ℝ) ∧ t * Real.log (((37:ℕ)):ℝ) ≤ (4437229/1048576) := imul_nn (4419347/1048576) (4437229/1048576) hT hL37 (by norm_num)
  have hd37 := dtrig _ (8649/2048) (8941/1048576) (by norm_num) hx37
  have hc37 : (-4774856141/10000000000) ≤ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ≤ (-578019393/1250000000) := cos_encl2 _ (8649/2048) (isub (-4774856141/10000000000) (-578019393/1250000000) (imul_py (-2349795533/5000000000) (-4699420219/10000000000) pt279.1 hd37.1 (by norm_num)) (imul_nx (-3010603/400000000) (3010603/400000000) pt279.2 hd37.2 (by norm_num)) (by norm_num))
  have hs37 : (-8866954369/10000000000) ≤ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ≤ (-2196622129/2500000000) := sin_encl2 _ (8649/2048) (iadd (-8866954369/10000000000) (-2196622129/2500000000) (imul_py (-4413440943/5000000000) (-8826560999/10000000000) pt279.2 hd37.1 (by norm_num)) (imul_nx (-40072483/10000000000) (40072483/10000000000) pt279.1 hd37.2 (by norm_num)) (by norm_num))
  have hr37 : (-190786801/2500000000) ≤ rr 37 σ t ∧ rr 37 σ t ≤ (-2846517/39062500) := imul_px (-190786801/2500000000) (-2846517/39062500) hp37 hc37 (by norm_num)
  have hi37 : (-88573237/625000000) ≤ ii 37 σ t ∧ ii 37 σ t ≤ (-276927887/2000000000) := imul_px (-88573237/625000000) (-276927887/2000000000) hp37 hs37 (by norm_num)
  have hS37 : (-8942184373/2000000000) ≤ SR 37 σ t ∧ SR 37 σ t ≤ (-21705916479/5000000000) := SR_step 36 hS36 hr37 (by norm_num)
  have hI37 : (9262447461/10000000000) ≤ SI 37 σ t ∧ SI 37 σ t ≤ (10594965771/10000000000) := SI_step 36 hI36 hi37 (by norm_num)
  have hL38 := logb38
  have hp38 : (1304021/8388608) ≤ (((38:ℕ)):ℝ)^(-σ) ∧ (((38:ℕ)):ℝ)^(-σ) ≤ (1322685/8388608) := rpow_mid 38 (by norm_num) rp370 rp371 h1 h2
  have hx38 : (2225993/524288) ≤ t * Real.log (((38:ℕ)):ℝ) ∧ t * Real.log (((38:ℕ)):ℝ) ≤ (2235063/524288) := imul_nn (2225993/524288) (2235063/524288) hT hL38 (by norm_num)
  have hd38 := dtrig _ (8713/2048) (4535/524288) (by norm_num) hx38
  have hc38 : (-4499085207/10000000000) ≤ Real.cos (t * Real.log (((38:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((38:ℕ)):ℝ)) ≤ (-2171876057/5000000000) := cos_encl2 _ (8713/2048) (isub (-4499085207/10000000000) (-2171876057/5000000000) (imul_py (-884300273/2000000000) (-1105333989/2500000000) pt280.1 hd38.1 (by norm_num)) (imul_nx (-38791921/5000000000) (38791921/5000000000) pt280.2 hd38.2 (by norm_num)) (by norm_num))
  have hs38 : (-2251913943/2500000000) ≤ Real.sin (t * Real.log (((38:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((38:ℕ)):ℝ)) ≤ (-8930829791/10000000000) := sin_encl2 _ (8713/2048) (iadd (-2251913943/2500000000) (-8930829791/10000000000) (imul_py (-4484705277/5000000000) (-8969075009/10000000000) pt280.2 hd38.1 (by norm_num)) (imul_nx (-19122609/5000000000) (19122609/5000000000) pt280.1 hd38.2 (by norm_num)) (by norm_num))
  have hr38 : (-141879857/2000000000) ≤ rr 38 σ t ∧ rr 38 σ t ≤ (-675242421/10000000000) := imul_px (-141879857/2000000000) (-675242421/10000000000) hp38 hc38 (by norm_num)
  have hi38 : (-1420294187/10000000000) ≤ ii 38 σ t ∧ ii 38 σ t ≤ (-277662029/2000000000) := imul_px (-1420294187/10000000000) (-277662029/2000000000) hp38 hs38 (by norm_num)
  have hS38 : (-908406423/200000000) ≤ SR 38 σ t ∧ SR 38 σ t ≤ (-44087075379/10000000000) := SR_step 37 hS37 hr38 (by norm_num)
  have hI38 : (3921076637/5000000000) ≤ SI 38 σ t ∧ SI 38 σ t ≤ (4603327813/5000000000) := SI_step 37 hI37 hi38 (by norm_num)
  have hL39 := logb39
  have hp39 : (2573605/16777216) ≤ (((39:ℕ)):ℝ)^(-σ) ∧ (((39:ℕ)):ℝ)^(-σ) ≤ (2610705/16777216) := rpow_mid 39 (by norm_num) rp372 rp373 h1 h2
  have hx39 : (4483777/1048576) ≤ t * Real.log (((39:ℕ)):ℝ) ∧ t * Real.log (((39:ℕ)):ℝ) ≤ (4501823/1048576) := imul_nn (4483777/1048576) (4501823/1048576) hT hL39 (by norm_num)
  have hd39 := dtrig _ (8775/2048) (9023/1048576) (by norm_num) hx39
  have hc39 : (-169051203/400000000) ≤ Real.cos (t * Real.log (((39:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((39:ℕ)):ℝ)) ≤ (-4069530339/10000000000) := cos_encl2 _ (8775/2048) (isub (-169051203/400000000) (-4069530339/10000000000) (imul_py (-4147981993/10000000000) (-4147828421/10000000000) pt281.1 hd39.1 (by norm_num)) (imul_nx (-39149041/5000000000) (39149041/5000000000) pt281.2 hd39.2 (by norm_num)) (by norm_num))
  have hs39 : (-228370693/250000000) ≤ Real.sin (t * Real.log (((39:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((39:ℕ)):ℝ)) ≤ (-9063104043/10000000000) := sin_encl2 _ (8775/2048) (iadd (-228370693/250000000) (-9063104043/10000000000) (imul_py (-9099134321/10000000000) (-4549398721/5000000000) pt281.2 hd39.1 (by norm_num)) (imul_nx (-35693399/10000000000) (35693399/10000000000) pt281.1 hd39.2 (by norm_num)) (by norm_num))
  have hr39 : (-164413013/2500000000) ≤ rr 39 σ t ∧ rr 39 σ t ≤ (-312130559/5000000000) := imul_px (-164413013/2500000000) (-312130559/5000000000) hp39 hc39 (by norm_num)
  have hi39 : (-1421471859/10000000000) ≤ ii 39 σ t ∧ ii 39 σ t ≤ (-1390269391/10000000000) := imul_px (-1421471859/10000000000) (-1390269391/10000000000) hp39 hs39 (by norm_num)
  have hS39 : (-23038986601/5000000000) ≤ SR 39 σ t ∧ SR 39 σ t ≤ (-44711336497/10000000000) := SR_step 38 hS38 hr39 (by norm_num)
  have hI39 : (1284136283/2000000000) ≤ SI 39 σ t ∧ SI 39 σ t ≤ (1563277247/2000000000) := SI_step 38 hI38 hi39 (by norm_num)
  have hL40 := logb40
  have hp40 : (2540477/16777216) ≤ (((40:ℕ)):ℝ)^(-σ) ∧ (((40:ℕ)):ℝ)^(-σ) ≤ (2577355/16777216) := rpow_mid 40 (by norm_num) rp438 rp439 h1 h2
  have hx40 : (4514763/1048576) ≤ t * Real.log (((40:ℕ)):ℝ) ∧ t * Real.log (((40:ℕ)):ℝ) ≤ (4533301/1048576) := imul_nn (4514763/1048576) (4533301/1048576) hT hL40 (by norm_num)
  have hd40 := dtrig _ (2209/512) (9269/1048576) (by norm_num) hx40
  have hc40 : (-791330433/2000000000) ≤ Real.cos (t * Real.log (((40:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((40:ℕ)):ℝ)) ≤ (-3793522653/10000000000) := cos_encl2 _ (2209/512) (isub (-791330433/2000000000) (-3793522653/10000000000) (imul_py (-387516311/1000000000) (-968752927/2500000000) pt282.1 hd40.1 (by norm_num)) (imul_nx (-16297811/2000000000) (16297811/2000000000) pt282.2 hd40.2 (by norm_num)) (by norm_num))
  have hs40 : (-9252883391/10000000000) ≤ Real.sin (t * Real.log (((40:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((40:ℕ)):ℝ)) ≤ (-1148001673/1250000000) := sin_encl2 _ (2209/512) (iadd (-9252883391/10000000000) (-1148001673/1250000000) (imul_py (-9218628471/10000000000) (-576141769/625000000) pt282.2 hd40.1 (by norm_num)) (imul_nx (-856373/250000000) (856373/250000000) pt282.1 hd40.2 (by norm_num)) (by norm_num))
  have hr40 : (-303915061/5000000000) ≤ rr 40 σ t ∧ rr 40 σ t ≤ (-574431243/10000000000) := imul_px (-303915061/5000000000) (-574431243/10000000000) hp40 hc40 (by norm_num)
  have hi40 : (-1421449499/10000000000) ≤ ii 40 σ t ∧ ii 40 σ t ≤ (-1390682147/10000000000) := imul_px (-1421449499/10000000000) (-1390682147/10000000000) hp40 hs40 (by norm_num)
  have hS40 : (-11671450831/2500000000) ≤ SR 40 σ t ∧ SR 40 σ t ≤ (-2264288387/500000000) := SR_step 39 hS39 hr40 (by norm_num)
  have hI40 : (1249807979/2500000000) ≤ SI 40 σ t ∧ SI 40 σ t ≤ (803213011/1250000000) := SI_step 39 hI39 hi40 (by norm_num)
  have e1 := imul_nx (22112191279/10000000000) (2872271103/1250000000) hM hS40 (by norm_num)
  have e2 := imul_nn (5835041001/10000000000) (7530121979/10000000000) hT hI40 (by norm_num)
  have e3 := icmul (-303915061/125000000) (-574431243/250000000) (((40:ℕ)):ℝ) (by positivity) hr40 (by norm_num)
  have hPR : (18170137/50000000) ≤ PRe 40 σ t ∧ PRe 40 σ t ≤ (7531041083/10000000000) := iadd (18170137/50000000) (7531041083/10000000000) (iadd (698680807/250000000) (30508290803/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-54709925771/10000000000) (-26428491017/5000000000) hT hS40 (by norm_num)
  have f2 := imul_py (-3162651231/10000000000) (-305128901/1250000000) hM hI40 (by norm_num)
  have f3 := icmul (-1421449499/250000000) (-1390682147/250000000) (((40:ℕ)):ℝ) (by positivity) hi40 (by norm_num)
  have hPI : (3358391317/10000000000) ≤ PIm 40 σ t ∧ PIm 40 σ t ≤ (7163649157/10000000000) := isub (3358391317/10000000000) (7163649157/10000000000) (isub (-52268894563/10000000000) (-49694330803/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (18170137/50000000)^2 ≤ PRe 40 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3358391317/10000000000)^2 ≤ PIm 40 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 40 σ t (65/128) (131/256) (75/64) (2577355/16777216) (18170137/50000000) (3358391317/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp40.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx7 (σ t : ℝ) (h1 : (131/256) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (747/640) ≤ t) (h4 : t ≤ (75/64)) : ZC σ t := by
  refine ⟨35, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (747/640) ≤ t ∧ t ≤ (75/64) := ⟨h3, h4⟩
  have hM : (-125/256) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11767313/16777216) := rpow_mid 2 (by norm_num) rp374 rp375 h1 h2
  have hx2 : (212025/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (212935/262144) := imul_nn (212025/262144) (212935/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (415/512) (455/262144) (by norm_num) hx2
  have hc2 : (6878434069/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3451800129/5000000000) := cos_encl2 _ (415/512) (isub (6878434069/10000000000) (3451800129/5000000000) (imul_nn (6891011973/10000000000) (3445511177/5000000000) pt244.1 hd2.1 (by norm_num)) (imul_px (-786119/625000000) (786119/625000000) pt244.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3617334889/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1451720403/2000000000) := sin_encl2 _ (415/512) (iadd (3617334889/5000000000) (1451720403/2000000000) (imul_nn (3623315219/5000000000) (1449328271/2000000000) pt244.2 hd2.1 (by norm_num)) (imul_px (-598033/500000000) (598033/500000000) pt244.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (481139387/1000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4842092101/10000000000) := imul_nn (481139387/1000000000) (4842092101/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (1265144271/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1018217109/2000000000) := imul_nn (1265144271/2500000000) (1018217109/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (1481139387/1000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14842092101/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1265144271/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1018217109/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9562427/16777216) := rpow_mid 3 (by norm_num) rp376 rp377 h1 h2
  have hx3 : (1344169/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1349975/1048576) := imul_nn (1344169/1048576) (1349975/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2631/2048) (2903/1048576) (by norm_num) hx3
  have hc3 : (2795830731/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2848960733/10000000000) := cos_encl2 _ (2631/2048) (isub (2795830731/10000000000) (2848960733/10000000000) (imul_nn (2822390323/10000000000) (2822401141/10000000000) pt245.1 hd3.1 (by norm_num)) (imul_px (-3319949/1250000000) (3319949/1250000000) pt245.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (2396396831/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9601251821/10000000000) := sin_encl2 _ (2631/2048) (iadd (2396396831/2500000000) (9601251821/10000000000) (imul_nn (9593401189/10000000000) (2398359489/2500000000) pt245.2 hd3.1 (by norm_num)) (imul_px (-1562773/2000000000) (1562773/2000000000) pt245.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (396675271/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1623808089/10000000000) := imul_nn (396675271/2500000000) (1623808089/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1360012753/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2736189057/5000000000) := imul_nn (1360012753/2500000000) (2736189057/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (8199047477/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1646590019/1000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (82036157/78125000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10563463659/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8253433/16777216) := rpow_mid 4 (by norm_num) rp378 rp379 h1 h2
  have hx4 : (1696201/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1703479/1048576) := imul_nn (1696201/1048576) (1703479/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (415/256) (3639/1048576) (by norm_num) hx4
  have hc4 : (-268711253/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-468098837/10000000000) := cos_encl2 _ (415/256) (isub (-268711253/5000000000) (-468098837/10000000000) (imul_py (-251381093/5000000000) (-502759157/10000000000) pt246.1 hd4.1 (by norm_num)) (imul_px (-216627/62500000) (216627/62500000) pt246.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (2496387143/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (998909831/1000000000) := sin_encl2 _ (415/256) (iadd (2496387143/2500000000) (998909831/1000000000) (imul_nn (9987293369/10000000000) (9987353513/10000000000) pt246.2 hd4.1 (by norm_num)) (imul_nx (-1744797/10000000000) (1744797/10000000000) pt246.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-264381209/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-114517077/5000000000) := imul_px (-264381209/10000000000) (-114517077/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (4885787983/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1228516603/2500000000) := imul_nn (4885787983/10000000000) (1228516603/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (3226742749/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4059216509/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (15386416079/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (15477530071/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7362817/16777216) := rpow_mid 5 (by norm_num) rp380 rp381 h1 h2
  have hx5 : (984883/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (988877/524288) := imul_nn (984883/524288) (988877/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3855/2048) (1997/524288) (by norm_num) hx5
  have hc5 : (-3101389781/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-3028854837/10000000000) := cos_encl2 _ (3855/2048) (isub (-3101389781/10000000000) (-3028854837/10000000000) (imul_py (-3065133427/10000000000) (-3065111191/10000000000) pt247.1 hd5.1 (by norm_num)) (imul_px (-18128177/5000000000) (18128177/5000000000) pt247.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (190138391/200000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9530338637/10000000000) := sin_encl2 _ (3855/2048) (iadd (190138391/200000000) (9530338637/10000000000) (imul_nn (1189824321/1250000000) (9518663619/10000000000) pt247.2 hd5.1 (by norm_num)) (imul_nx (-5837509/5000000000) (5837509/5000000000) pt247.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-680535001/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1320905999/10000000000) := imul_px (-680535001/5000000000) (-1320905999/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (4146037939/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4182466229/10000000000) := imul_nn (4146037939/10000000000) (4182466229/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (14772643743/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (14915960037/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (9766227009/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (196599963/100000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1676739/4194304) := rpow_mid 6 (by norm_num) rp382 rp383 h1 h2
  have hx6 : (2192907/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2202101/1048576) := imul_nn (2192907/1048576) (2202101/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1073/512) (4597/1048576) (by norm_num) hx6
  have hc6 : (-5049261731/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-994667433/2000000000) := cos_encl2 _ (1073/512) (isub (-5049261731/10000000000) (-994667433/2000000000) (imul_py (-626415441/1250000000) (-626409421/1250000000) pt248.1 hd6.1 (by norm_num)) (imul_px (-37938203/10000000000) (37938203/10000000000) pt248.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (8631653509/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4337838183/5000000000) := sin_encl2 _ (1073/512) (iadd (8631653509/10000000000) (4337838183/5000000000) (imul_nn (2163405839/2500000000) (8653706519/10000000000) pt248.2 hd6.1 (by norm_num)) (imul_nx (-21969847/10000000000) (21969847/10000000000) pt248.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1009260901/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-197430169/1000000000) := imul_px (-1009260901/5000000000) (-197430169/1000000000) hp6 hc6 (by norm_num)
  have hi6 : (856642509/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (693647619/2000000000) := imul_nn (856642509/2500000000) (693647619/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (12754121941/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (12941658347/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (11479512027/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (4625646879/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1549557/4194304) := rpow_mid 7 (by norm_num) rp384 rp385 h1 h2
  have hx7 : (2381569/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2391295/1048576) := imul_nn (2381569/1048576) (2391295/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4661/2048) (4863/1048576) (by norm_num) hx7
  have hc7 : (-1629071531/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-6445578593/10000000000) := cos_encl2 _ (4661/2048) (isub (-1629071531/2500000000) (-6445578593/10000000000) (imul_py (-810120901/1250000000) (-6480897509/10000000000) pt249.1 hd7.1 (by norm_num)) (imul_px (-8829729/2500000000) (8829729/2500000000) pt249.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (1896360387/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (7645637249/10000000000) := sin_encl2 _ (4661/2048) (iadd (1896360387/2500000000) (7645637249/10000000000) (imul_nn (475968653/625000000) (7615580349/10000000000) pt249.2 hd7.1 (by norm_num)) (imul_nx (-300569/100000000) (300569/100000000) pt249.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-150462341/625000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-2363241329/10000000000) := imul_px (-150462341/625000000) (-2363241329/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1390583383/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (112985141/400000000) := imul_nn (1390583383/5000000000) (112985141/400000000) hp7 hs7 (by norm_num)
  have hS7 : (2069344897/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (5289208509/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1287009541/500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (648821573/250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2894423/8388608) := rpow_mid 8 (by norm_num) rp386 rp387 h1 h2
  have hx8 : (636249/262144) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (638887/262144) := imul_nn (636249/262144) (638887/262144) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4981/2048) (1319/262144) (by norm_num) hx8
  have hc8 : (-3809945127/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1888559999/2500000000) := cos_encl2 _ (4981/2048) (isub (-3809945127/5000000000) (-1888559999/2500000000) (imul_py (-3793556573/5000000000) (-474188569/625000000) pt250.1 hd8.1 (by norm_num)) (imul_px (-8194277/2500000000) (8194277/2500000000) pt250.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3238006183/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (102381957/156250000) := sin_encl2 _ (4981/2048) (iadd (3238006183/5000000000) (102381957/156250000) (imul_nn (814273447/1250000000) (3257135019/5000000000) pt250.2 hd8.1 (by norm_num)) (imul_nx (-3817521/1000000000) (3817521/1000000000) pt250.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-82161969/312500000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2585442161/10000000000) := imul_px (-82161969/312500000) (-2585442161/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (554104563/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2260869531/10000000000) := imul_nn (554104563/2500000000) (2260869531/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (7717541477/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (7992974857/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1747288067/625000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (28213732451/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5450249/16777216) := rpow_mid 9 (by norm_num) rp388 rp389 h1 h2
  have hx9 : (2689149/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2700163/1048576) := imul_nn (2689149/1048576) (2700163/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5263/2048) (5507/1048576) (by norm_num) hx9
  have hc9 : (-8437872551/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4190459287/5000000000) := cos_encl2 _ (5263/2048) (isub (-8437872551/10000000000) (-4190459287/5000000000) (imul_py (-8409453551/10000000000) (-4204668787/5000000000) pt251.1 hd9.1 (by norm_num)) (imul_px (-28419/10000000) (28419/10000000) pt251.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (1073392081/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (5455365991/10000000000) := sin_encl2 _ (5263/2048) (iadd (1073392081/2000000000) (5455365991/10000000000) (imul_nn (1352781471/2500000000) (10568751/19531250) pt251.2 hd9.1 (by norm_num)) (imul_nx (-44165479/10000000000) (44165479/10000000000) pt251.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-274112859/1000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1349677931/5000000000) := imul_px (-274112859/1000000000) (-1349677931/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (1728609567/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (354446209/2000000000) := imul_nn (1728609567/10000000000) (354446209/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (4976412887/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1058723799/2000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (29685218639/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (3748245437/1250000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1291045/4194304) := rpow_mid 10 (by norm_num) rp390 rp391 h1 h2
  have hx10 : (2817943/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2829417/1048576) := imul_nn (2817943/1048576) (2829417/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5515/2048) (5737/1048576) (by norm_num) hx10
  have hc10 : (-9033759399/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8986154621/10000000000) := cos_encl2 _ (5515/2048) (isub (-9033759399/10000000000) (-8986154621/10000000000) (imul_py (-4505012219/5000000000) (-4504944791/5000000000) pt252.1 hd10.1 (by norm_num)) (imul_px (-23734961/10000000000) (23734961/10000000000) pt252.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (428877927/1000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (175497441/400000000) := sin_encl2 _ (5515/2048) (iadd (428877927/1000000000) (175497441/400000000) (imul_nn (2169037591/5000000000) (4338140113/10000000000) pt252.2 hd10.1 (by norm_num)) (imul_nx (-6161989/1250000000) (6161989/1250000000) pt252.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2780673481/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2741250173/10000000000) := imul_px (-2780673481/10000000000) (-2741250173/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (130830343/1000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (675246399/5000000000) := imul_nn (130830343/1000000000) (675246399/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (1097869703/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1276184411/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (30993522069/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (15668228147/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (1229589/4194304) := rpow_mid 11 (by norm_num) rp392 rp393 h1 h2
  have hx11 : (1467149/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1473267/524288) := imul_nn (1467149/524288) (1473267/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5743/2048) (3059/524288) (by norm_num) hx11
  have hc11 : (-4727760653/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-9416732433/10000000000) := cos_encl2 _ (5743/2048) (isub (-4727760653/5000000000) (-9416732433/10000000000) (imul_py (-4718103589/5000000000) (-9436046561/10000000000) pt253.1 hd11.1 (by norm_num)) (imul_px (-1207133/625000000) (1207133/625000000) pt253.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (3255173459/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (3365342407/10000000000) := sin_encl2 _ (5743/2048) (iadd (3255173459/10000000000) (3365342407/10000000000) (imul_nn (2586117/7812500) (1655143053/5000000000) pt253.2 hd11.1 (by norm_num)) (imul_nx (-55056301/10000000000) (55056301/10000000000) pt253.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-1385975479/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2734839947/10000000000) := imul_px (-1385975479/5000000000) (-2734839947/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (189075743/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (986573221/10000000000) := imul_nn (189075743/2000000000) (986573221/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (-18006611/312500000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (-1459769/80000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1996181299/625000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (6464605903/2000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (588021/2097152) := rpow_mid 12 (by norm_num) rp394 rp395 h1 h2
  have hx12 : (3041239/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (3053609/1048576) := imul_nn (3041239/1048576) (3053609/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (93/32) (6185/1048576) (by norm_num) hx12
  have hc12 : (-243452471/250000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-971042199/1000000000) := cos_encl2 _ (93/32) (isub (-243452471/250000000) (-971042199/1000000000) (imul_py (-4862172499/5000000000) (-1215521979/1250000000) pt254.1 hd12.1 (by norm_num)) (imul_px (-6876921/5000000000) (6876921/5000000000) pt254.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (284295337/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (2389120887/10000000000) := sin_encl2 _ (93/32) (iadd (284295337/1250000000) (2389120887/10000000000) (imul_nn (2331721509/10000000000) (1165881037/5000000000) pt254.2 hd12.1 (by norm_num)) (imul_nx (-57358813/10000000000) (57358813/10000000000) pt254.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-682617023/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2696404251/10000000000) := imul_px (-682617023/2500000000) (-2696404251/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (78943547/1250000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (669886233/10000000000) := imul_nn (78943547/1250000000) (669886233/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-826669911/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-179929711/625000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (814261229/250000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (8248228937/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4515381/16777216) := rpow_mid 13 (by norm_num) rp396 rp397 h1 h2
  have hx13 : (1569601/524288) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1576127/524288) := imul_nn (1569601/524288) (1576127/524288) hT hL13 (by norm_num)
  have hd13 := dtrig _ (3) (3263/524288) (by norm_num) hx13
  have hc13 : (-9908707823/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9890950377/10000000000) := cos_encl2 _ (3) (isub (-9908707823/10000000000) (-9890950377/10000000000) (imul_py (-9899924967/10000000000) (-9899733233/10000000000) pt255.1 hd13.1 (by norm_num)) (imul_px (-1097857/1250000000) (1097857/1250000000) pt255.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (1349558797/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (1472814033/10000000000) := sin_encl2 _ (3) (iadd (1349558797/10000000000) (1472814033/10000000000) (imul_nn (1411172749/10000000000) (1411200081/10000000000) pt255.2 hd13.1 (by norm_num)) (imul_nx (-481359/78125000) (481359/78125000) pt255.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2666806641/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-527097211/2000000000) := imul_px (-2666806641/10000000000) (-527097211/2000000000) hp13 hc13 (by norm_num)
  have hi13 : (89898929/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (396389753/10000000000) := imul_nn (89898929/2500000000) (396389753/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1194697257/2000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-5514361431/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (8232511219/2500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (33389305501/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4347353/16777216) := rpow_mid 14 (by norm_num) rp398 rp399 h1 h2
  have hx14 : (1614915/524288) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1621437/524288) := imul_nn (1614915/524288) (1621437/524288) hT hL14 (by norm_num)
  have hd14 := dtrig _ (6321/2048) (3261/524288) (by norm_num) hx14
  have hc14 : (-1997643301/2000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-4990582117/5000000000) := cos_encl2 _ (6321/2048) (isub (-1997643301/2000000000) (-4990582117/5000000000) (imul_py (-499239347/500000000) (-9984593799/10000000000) pt256.1 hd14.1 (by norm_num)) (imul_px (-685913/2000000000) (685913/2000000000) pt256.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (24463713/500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (613492959/10000000000) := sin_encl2 _ (6321/2048) (iadd (24463713/500000000) (613492959/10000000000) (imul_nn (137844569/2500000000) (551388943/10000000000) pt256.2 hd14.1 (by norm_num)) (imul_nx (-3881501/625000000) (3881501/625000000) pt256.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-517634189/2000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-2559815893/10000000000) := imul_px (-517634189/2000000000) (-2559815893/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (31370389/2500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (39742447/2500000000) := imul_nn (31370389/2500000000) (39742447/2500000000) hp14 hs14 (by norm_num)
  have hS14 : (-856165723/1000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-2018544331/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (1032985201/312500000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (33548275289/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1049137/4194304) := rpow_mid 15 (by norm_num) rp400 rp401 h1 h2
  have hx15 : (3314011/1048576) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (3327653/1048576) := imul_nn (3314011/1048576) (3327653/1048576) hT hL15 (by norm_num)
  have hd15 := dtrig _ (3243/1024) (6821/1048576) (by norm_num) hx15
  have hc15 : (-4999213279/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-9994910917/10000000000) := cos_encl2 _ (3243/1024) (isub (-4999213279/5000000000) (-9994910917/10000000000) (imul_py (-2499193623/2500000000) (-9996562983/10000000000) pt257.1 hd15.1 (by norm_num)) (imul_nx (-826033/5000000000) (826033/5000000000) pt257.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (-159498587/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-188933511/10000000000) := sin_encl2 _ (3243/1024) (iadd (-159498587/5000000000) (-188933511/10000000000) (imul_py (-25396803/1000000000) (-50792531/2000000000) pt257.2 hd15.1 (by norm_num)) (imul_nx (-8128643/1250000000) (8128643/1250000000) pt257.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-1250471979/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-2473754773/10000000000) := imul_px (-1250471979/5000000000) (-2473754773/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-79791961/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-23380657/5000000000) := imul_px (-79791961/10000000000) (-23380657/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (-2765650297/2500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-10547932097/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (32975734471/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (1340060559/400000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2030109/8388608) := rpow_mid 16 (by norm_num) rp402 rp403 h1 h2
  have hx16 : (3393329/1048576) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3407055/1048576) := imul_nn (3393329/1048576) (3407055/1048576) hT hL16 (by norm_num)
  have hd16 := dtrig _ (6641/2048) (6863/1048576) (by norm_num) hx16
  have hc16 : (-1244444899/1250000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-4971068349/5000000000) := cos_encl2 _ (6641/2048) (isub (-1244444899/1250000000) (-4971068349/5000000000) (imul_py (-4974477247/5000000000) (-2487185349/2500000000) pt258.1 hd16.1 (by norm_num)) (imul_nx (-3302349/5000000000) (3302349/5000000000) pt258.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-537113659/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-235993139/2500000000) := sin_encl2 _ (6641/2048) (iadd (-537113659/5000000000) (-235993139/2500000000) (imul_py (-201822149/2000000000) (-1009089129/10000000000) pt258.2 hd16.1 (by norm_num)) (imul_nx (-65116573/10000000000) (65116573/10000000000) pt258.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-602330873/2500000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-1190077167/5000000000) := imul_px (-602330873/2500000000) (-1190077167/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (-129985723/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-56496919/2500000000) := imul_px (-129985723/5000000000) (-56496919/2500000000) hp16 hs16 (by norm_num)
  have hS16 : (-336798117/250000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-12928086431/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (1308630521/400000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (33275526299/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3892865/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3936193/16777216) := rpow_mid 17 (by norm_num) rp404 rp405 h1 h2
  have hx17 : (3467411/1048576) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (3481453/1048576) := imul_nn (3467411/1048576) (3481453/1048576) hT hL17 (by norm_num)
  have hd17 := dtrig _ (3393/1024) (7021/1048576) (by norm_num) hx17
  have hc17 : (-4932047633/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-9840969751/10000000000) := cos_encl2 _ (3393/1024) (isub (-4932047633/5000000000) (-9840969751/10000000000) (imul_py (-492632147/500000000) (-9852422077/10000000000) pt259.1 hd17.1 (by norm_num)) (imul_nx (-5726163/5000000000) (5726163/5000000000) pt259.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-888179403/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-822189423/5000000000) := sin_encl2 _ (3393/1024) (iadd (-888179403/5000000000) (-822189423/5000000000) (imul_py (-1710387997/10000000000) (-342069931/2000000000) pt259.2 hd17.1 (by norm_num)) (imul_nx (-65970809/10000000000) (65970809/10000000000) pt259.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-1157134257/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-456685623/2000000000) := imul_px (-1157134257/5000000000) (-456685623/2000000000) hp17 hc17 (by norm_num)
  have hi17 : (-416761107/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-190774943/5000000000) := imul_px (-416761107/10000000000) (-190774943/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (-7893096597/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-7605757273/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (16149500959/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (32893976413/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (118119/524288) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3822731/16777216) := rpow_mid 18 (by norm_num) rp406 rp407 h1 h2
  have hx18 : (3537463/1048576) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (3551689/1048576) := imul_nn (3537463/1048576) (3551689/1048576) hT hL18 (by norm_num)
  have hd18 := dtrig _ (6923/2048) (7113/1048576) (by norm_num) hx18
  have hc18 : (-9732320203/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9700008607/10000000000) := cos_encl2 _ (6923/2048) (isub (-9732320203/10000000000) (-9700008607/10000000000) (imul_py (-9716276181/10000000000) (-9716052629/10000000000) pt260.1 hd18.1 (by norm_num)) (imul_nx (-8022011/5000000000) (8022011/5000000000) pt260.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-1215534619/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-2299194383/10000000000) := sin_encl2 _ (6923/2048) (iadd (-1215534619/5000000000) (-2299194383/10000000000) (imul_py (-118257951/500000000) (-2365104601/10000000000) pt260.2 hd18.1 (by norm_num)) (imul_nx (-32955109/5000000000) (32955109/5000000000) pt260.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-2217533717/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-546338709/2500000000) := imul_px (-2217533717/10000000000) (-546338709/2500000000) hp18 hc18 (by norm_num)
  have hi18 : (-553925261/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-517994959/10000000000) := imul_px (-553925261/10000000000) (-517994959/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (-18003726911/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-8698434691/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (31745076657/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (16187990727/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (229743/1048576) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (232401/1048576) := rpow_mid 19 (by norm_num) rp408 rp409 h1 h2
  have hx19 : (1801827/524288) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (1809309/524288) := imul_nn (1801827/524288) (1809309/524288) hT hL19 (by norm_num)
  have hd19 := dtrig _ (7053/2048) (3741/524288) (by norm_num) hx19
  have hc19 : (-1913583361/2000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9525193403/10000000000) := cos_encl2 _ (7053/2048) (isub (-1913583361/2000000000) (-9525193403/10000000000) (imul_py (-9546676619/10000000000) (-9546433589/10000000000) pt261.1 hd19.1 (by norm_num)) (imul_nx (-10620093/5000000000) (10620093/5000000000) pt261.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-3044856671/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-581708469/2000000000) := sin_encl2 _ (7053/2048) (iadd (-3044856671/10000000000) (-581708469/2000000000) (imul_py (-1488368699/5000000000) (-1488330809/5000000000) pt261.2 hd19.1 (by norm_num)) (imul_nx (-68119273/10000000000) (68119273/10000000000) pt261.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-530145987/2500000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-104348493/500000000) := imul_px (-530145987/2500000000) (-104348493/500000000) hp19 hc19 (by norm_num)
  have hi19 : (-674846397/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-637261623/10000000000) := imul_px (-674846397/10000000000) (-637261623/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-20124310859/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-9741919621/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (1553511513/500000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (31738719831/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (1789971/8388608) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1811043/8388608) := rpow_mid 20 (by norm_num) rp410 rp411 h1 h2
  have hx20 : (916511/262144) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (920289/262144) := imul_nn (916511/262144) (920289/262144) hT hL20 (by norm_num)
  have hd20 := dtrig _ (7175/2048) (1889/262144) (by norm_num) hx20
  have hc20 : (-1172253793/1250000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-1865354381/2000000000) := cos_encl2 _ (7175/2048) (isub (-1172253793/1250000000) (-1865354381/2000000000) (imul_py (-1870504507/2000000000) (-4676139857/5000000000) pt262.1 hd20.1 (by norm_num)) (imul_nx (-25507809/10000000000) (25507809/10000000000) pt262.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-721442691/2000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-3472333683/10000000000) := sin_encl2 _ (7175/2048) (iadd (-721442691/2000000000) (-3472333683/10000000000) (imul_py (-1769909761/5000000000) (-13827061/39062500) pt262.2 hd20.1 (by norm_num)) (imul_nx (-67393933/10000000000) (67393933/10000000000) pt262.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-1012326253/5000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-248769689/1250000000) := imul_px (-1012326253/5000000000) (-248769689/1250000000) hp20 hc20 (by norm_num)
  have hi20 : (-389386337/5000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-185232657/2500000000) := imul_px (-389386337/5000000000) (-185232657/2500000000) hp20 hs20 (by norm_num)
  have hS20 : (-4429792673/2000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-10736998377/5000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (15145728793/5000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (30997789203/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3491003/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1766387/8388608) := rpow_mid 21 (by norm_num) rp412 rp413 h1 h2
  have hx21 : (1862949/524288) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1870555/524288) := imul_nn (1862949/524288) (1870555/524288) hT hL21 (by norm_num)
  have hd21 := dtrig _ (1823/512) (3803/524288) (by norm_num) hx21
  have hc21 : (-1145582113/1250000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-2276350033/2500000000) := cos_encl2 _ (1823/512) (isub (-1145582113/1250000000) (-2276350033/2500000000) (imul_py (-9135148681/10000000000) (-1826981671/2000000000) pt263.1 hd21.1 (by norm_num)) (imul_nx (-29508223/10000000000) (29508223/10000000000) pt263.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-4134316557/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-250105203/625000000) := sin_encl2 _ (1823/512) (iadd (-4134316557/10000000000) (-250105203/625000000) (imul_py (-2034026707/5000000000) (-4067946391/10000000000) pt263.2 hd21.1 (by norm_num)) (imul_nx (-66263143/10000000000) (66263143/10000000000) pt263.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-241224927/1250000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-947325801/5000000000) := imul_px (-241224927/1250000000) (-947325801/5000000000) hp21 hc21 (by norm_num)
  have hi21 : (-21764049/250000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-33306809/400000000) := imul_px (-21764049/250000000) (-33306809/400000000) hp21 hs21 (by norm_num)
  have hS21 : (-24078762781/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-5842162089/2500000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (14710447813/5000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (15082559489/5000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3408261/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (862417/4194304) := rpow_mid 22 (by norm_num) rp414 rp415 h1 h2
  have hx22 : (3783079/1048576) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (3798617/1048576) := imul_nn (3783079/1048576) (3798617/1048576) hT hL22 (by norm_num)
  have hd22 := dtrig _ (1851/512) (7769/1048576) (by norm_num) hx22
  have hc22 : (-446646303/500000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-1773018313/2000000000) := cos_encl2 _ (1851/512) (isub (-446646303/500000000) (-1773018313/2000000000) (imul_py (-4449565471/5000000000) (-8898886683/10000000000) pt264.1 hd22.1 (by norm_num)) (imul_nx (-16897559/5000000000) (16897559/5000000000) pt264.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-4627235699/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-2247620737/5000000000) := sin_encl2 _ (1851/512) (iadd (-4627235699/10000000000) (-2247620737/5000000000) (imul_py (-912260237/2000000000) (-1140293997/2500000000) pt264.2 hd22.1 (by norm_num)) (imul_nx (-32967257/5000000000) (32967257/5000000000) pt264.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-1836754631/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-1800927271/10000000000) := imul_px (-1836754631/10000000000) (-1800927271/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-951434787/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-114150019/1250000000) := imul_px (-951434787/10000000000) (-114150019/1250000000) hp22 hs22 (by norm_num)
  have hS22 : (-6478879353/2500000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-25169575627/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (28469460839/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (14625959413/5000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3331031/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (3372085/16777216) := rpow_mid 23 (by norm_num) rp416 rp417 h1 h2
  have hx23 : (119917/32768) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (120403/32768) := imul_nn (119917/32768) (120403/32768) hT hL23 (by norm_num)
  have hd23 := dtrig _ (3755/1024) (243/32768) (by norm_num) hx23
  have hc23 : (-8688430657/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-215345097/250000000) := cos_encl2 _ (3755/1024) (isub (-8688430657/10000000000) (-215345097/250000000) (imul_py (-865123621/1000000000) (-8650998327/10000000000) pt265.1 hd23.1 (by norm_num)) (imul_nx (-37194447/10000000000) (37194447/10000000000) pt265.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-5079742501/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-990258681/2000000000) := sin_encl2 _ (3755/1024) (iadd (-5079742501/10000000000) (-990258681/2000000000) (imul_py (-501558691/1000000000) (-1253862249/2500000000) pt265.2 hd23.1 (by norm_num)) (imul_nx (-64155591/10000000000) (64155591/10000000000) pt265.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-349260887/2000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-1710226997/10000000000) := imul_px (-349260887/2000000000) (-1710226997/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-510493621/5000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-19661083/200000000) := imul_px (-510493621/5000000000) (-19661083/200000000) hp23 hs23 (by norm_num)
  have hS23 : (-27661821847/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-104999229/39062500) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (27448473597/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (7067216169/2500000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (407341/2097152) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (206215/1048576) := rpow_mid 24 (by norm_num) rp418 rp419 h1 h2
  have hx24 : (3889495/1048576) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (3905193/1048576) := imul_nn (3889495/1048576) (3905193/1048576) hT hL24 (by norm_num)
  have hd24 := dtrig _ (1903/512) (7849/1048576) (by norm_num) hx24
  have hc24 : (-1686306641/2000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (-4174928083/5000000000) := cos_encl2 _ (1903/512) (isub (-1686306641/2000000000) (-4174928083/5000000000) (imul_py (-8390812223/10000000000) (-2097644287/2500000000) pt266.1 hd24.1 (by norm_num)) (imul_nx (-20360491/5000000000) (20360491/5000000000) pt266.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24 : (-687858763/1250000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (-672137587/1250000000) := sin_encl2 _ (1903/512) (iadd (-687858763/1250000000) (-672137587/1250000000) (imul_py (-1360015401/2500000000) (-1359977299/2500000000) pt266.2 hd24.1 (by norm_num)) (imul_nx (-125617/20000000) (125617/20000000) pt266.1 hd24.2 (by norm_num)) (by norm_num))
  have hr24 : (-331632351/2000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (-50682407/312500000) := imul_px (-331632351/2000000000) (-50682407/312500000) hp24 hc24 (by norm_num)
  have hi24 : (-1082205161/10000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (-10444229/100000000) := imul_px (-1082205161/10000000000) (-10444229/100000000) hp24 hs24 (by norm_num)
  have hS24 : (-14659991801/5000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (-890676239/312500000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (6591567109/2500000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (1701527611/625000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (3190853/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (6311/32768) := rpow_mid 25 (by norm_num) rp420 rp421 h1 h2
  have hx25 : (3939533/1048576) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (3955507/1048576) := imul_nn (3939533/1048576) (3955507/1048576) hT hL25 (by norm_num)
  have hd25 := dtrig _ (3855/1024) (7987/1048576) (by norm_num) hx25
  have hc25 : (-8165438077/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (-8076309171/10000000000) := cos_encl2 _ (3855/1024) (isub (-8165438077/10000000000) (-8076309171/10000000000) (imul_py (-8120991417/10000000000) (-8120755831/10000000000) pt267.1 hd25.1 (by norm_num)) (imul_nx (-2222333/500000000) (2222333/500000000) pt267.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25 : (-1474263093/2500000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (-5773167963/10000000000) := sin_encl2 _ (3855/1024) (iadd (-1474263093/2500000000) (-5773167963/10000000000) (imul_py (-2917597403/5000000000) (-5835025529/10000000000) pt267.2 hd25.1 (by norm_num)) (imul_nx (-30928783/5000000000) (30928783/5000000000) pt267.1 hd25.2 (by norm_num)) (by norm_num))
  have hr25 : (-1572634269/10000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (-384007623/2500000000) := imul_px (-1572634269/10000000000) (-384007623/2500000000) hp25 hc25 (by norm_num)
  have hi25 : (-283937817/2500000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (-1097996849/10000000000) := imul_px (-283937817/2500000000) (-1097996849/10000000000) hp25 hs25 (by norm_num)
  have hS25 : (-30892617871/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (-1501883507/500000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (1576907323/625000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (26126444927/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (3126971/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (791757/4194304) := rpow_mid 26 (by norm_num) rp422 rp423 h1 h2
  have hx26 : (1993767/524288) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (2001881/524288) := imul_nn (1993767/524288) (2001881/524288) hT hL26 (by norm_num)
  have hd26 := dtrig _ (1951/512) (4057/524288) (by norm_num) hx26
  have hc26 : (-1578539131/2000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-7796482499/10000000000) := cos_encl2 _ (1951/512) (isub (-1578539131/2000000000) (-7796482499/10000000000) (imul_py (-784470651/1000000000) (-1961117911/2500000000) pt268.1 hd26.1 (by norm_num)) (imul_nx (-9597829/2000000000) (9597829/2000000000) pt268.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26 : (-3131181333/5000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (-3070385267/5000000000) := sin_encl2 _ (1951/512) (iadd (-3131181333/5000000000) (-3070385267/5000000000) (imul_py (-6201659437/10000000000) (-6201473763/10000000000) pt268.2 hd26.1 (by norm_num)) (imul_nx (-60703229/10000000000) (60703229/10000000000) pt268.1 hd26.2 (by norm_num)) (by norm_num))
  have hr26 : (-372475209/2500000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-1453123967/10000000000) := imul_px (-372475209/2500000000) (-1453123967/10000000000) hp26 hc26 (by norm_num)
  have hi26 : (-295535891/2500000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (-1144529067/10000000000) := imul_px (-295535891/2500000000) (-1144529067/10000000000) hp26 hs26 (by norm_num)
  have hS26 : (-32382518707/10000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (-31490794107/10000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (6012093401/2500000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (1249095793/500000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (3066709/16777216) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (3106451/16777216) := rpow_mid 27 (by norm_num) rp424 rp425 h1 h2
  have hx27 : (4033531/1048576) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (4049925/1048576) := imul_nn (4033531/1048576) (4049925/1048576) hT hL27 (by norm_num)
  have hd27 := dtrig _ (3947/1024) (8197/1048576) (by norm_num) hx27
  have hc27 : (-3807907021/5000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-7513328353/10000000000) := cos_encl2 _ (3947/1024) (isub (-3807907021/5000000000) (-7513328353/10000000000) (imul_py (-7564686767/10000000000) (-1891113907/2500000000) pt269.1 hd27.1 (by norm_num)) (imul_nx (-2045091/400000000) (2045091/400000000) pt269.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27 : (-3299717213/5000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (-6480964213/10000000000) := sin_encl2 _ (3947/1024) (iadd (-3299717213/5000000000) (-6480964213/10000000000) (imul_py (-6540299239/10000000000) (-32700497/50000000) pt269.2 hd27.1 (by norm_num)) (imul_nx (-59135187/10000000000) (59135187/10000000000) pt269.1 hd27.2 (by norm_num)) (by norm_num))
  have hr27 : (-282027163/2000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-274672409/2000000000) := imul_px (-282027163/2000000000) (-274672409/2000000000) hp27 hc27 (by norm_num)
  have hi27 : (-48877763/400000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (-11846561/100000000) := imul_px (-48877763/400000000) (-11846561/100000000) hp27 hs27 (by norm_num)
  have hS27 : (-16896327261/5000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (-4108019519/1250000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (22826429529/10000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (297465747/125000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (1504869/8388608) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (3049175/16777216) := rpow_mid 28 (by norm_num) rp426 rp427 h1 h2
  have hx28 : (4077931/1048576) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (4094613/1048576) := imul_nn (4077931/1048576) (4094613/1048576) hT hL28 (by norm_num)
  have hd28 := dtrig _ (7981/2048) (8341/1048576) (by norm_num) hx28
  have hc28 : (-7334644757/10000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-7225346497/10000000000) := cos_encl2 _ (7981/2048) (isub (-7334644757/10000000000) (-7225346497/10000000000) (imul_py (-7280110791/10000000000) (-7279880463/10000000000) pt270.1 hd28.1 (by norm_num)) (imul_nx (-27266983/5000000000) (27266983/5000000000) pt270.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28 : (-3456781997/5000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (-6797526393/10000000000) := sin_encl2 _ (7981/2048) (iadd (-3456781997/5000000000) (-6797526393/10000000000) (imul_py (-6855653643/10000000000) (-856929593/1250000000) pt270.2 hd28.1 (by norm_num)) (imul_nx (-57910351/10000000000) (57910351/10000000000) pt270.1 hd28.2 (by norm_num)) (by norm_num))
  have hr28 : (-1333034959/10000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-648093221/5000000000) := imul_px (-1333034959/10000000000) (-648093221/5000000000) hp28 hc28 (by norm_num)
  have hi28 : (-628252819/5000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (-609718963/5000000000) := imul_px (-628252819/5000000000) (-609718963/5000000000) hp28 hs28 (by norm_num)
  have hS28 : (-35125689481/10000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (-17080171297/5000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (21569923891/10000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (11288910917/5000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (2955769/16777216) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (1497455/8388608) := rpow_mid 29 (by norm_num) rp428 rp429 h1 h2
  have hx29 : (2060413/524288) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (2068867/524288) := imul_nn (2060413/524288) (2068867/524288) hT hL29 (by norm_num)
  have hd29 := dtrig _ (8065/2048) (4227/524288) (by norm_num) hx29
  have hc29 : (-352525549/500000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-1733754419/2500000000) := cos_encl2 _ (8065/2048) (isub (-352525549/500000000) (-1733754419/2500000000) (imul_py (-3496438983/5000000000) (-699265069/1000000000) pt271.1 hd29.1 (by norm_num)) (imul_nx (-28816507/5000000000) (28816507/5000000000) pt271.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29 : (-7204781581/10000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (-1772947753/2500000000) := sin_encl2 _ (8065/2048) (iadd (-7204781581/10000000000) (-1772947753/2500000000) (imul_py (-3574201231/5000000000) (-7148170131/10000000000) pt271.2 hd29.1 (by norm_num)) (imul_nx (-56379119/10000000000) (56379119/10000000000) pt271.1 hd29.2 (by norm_num)) (by norm_num))
  have hr29 : (-125859057/1000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-1221794501/10000000000) := imul_px (-125859057/1000000000) (-1221794501/10000000000) hp29 hc29 (by norm_num)
  have hi29 : (-1286129499/10000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (-249882889/2000000000) := imul_px (-1286129499/10000000000) (-249882889/2000000000) hp29 hs29 (by norm_num)
  have hS29 : (-36384280051/10000000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (-7076427419/2000000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (2535474299/1250000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (21328407389/10000000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (1452275/8388608) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (1471701/8388608) := rpow_mid 30 (by norm_num) rp430 rp431 h1 h2
  have hx30 : (4162673/1048576) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (4179855/1048576) := imul_nn (4162673/1048576) (4179855/1048576) hT hL30 (by norm_num)
  have hd30 := dtrig _ (8147/2048) (8591/1048576) (by norm_num) hx30
  have hc30 : (-1690486997/2500000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-1660024083/2500000000) := cos_encl2 _ (8147/2048) (isub (-1690486997/2500000000) (-1660024083/2500000000) (imul_py (-1340226923/2000000000) (-1340181941/2000000000) pt272.1 hd30.1 (by norm_num)) (imul_nx (-60813373/10000000000) (60813373/10000000000) pt272.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30 : (-7477489309/10000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-7367435177/10000000000) := sin_encl2 _ (8147/2048) (iadd (-7477489309/10000000000) (-7367435177/10000000000) (imul_py (-1484517361/2000000000) (-7422337681/10000000000) pt272.2 hd30.1 (by norm_num)) (imul_nx (-6862813/1250000000) (6862813/1250000000) pt272.1 hd30.2 (by norm_num)) (by norm_num))
  have hr30 : (-1186319067/10000000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-287391123/2500000000) := imul_px (-1186319067/10000000000) (-287391123/2500000000) hp30 hc30 (by norm_num)
  have hi30 : (-262370789/2000000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-1275484791/10000000000) := imul_px (-262370789/2000000000) (-1275484791/10000000000) hp30 hs30 (by norm_num)
  have hS30 : (-18785299559/5000000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-36531701587/10000000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (18971940447/10000000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (10026461299/5000000000) := SI_step 29 hI29 hi30 (by norm_num)
  have hL31 := logb31
  have hp31 : (2855855/16777216) ≤ (((31:ℕ)):ℝ)^(-σ) ∧ (((31:ℕ)):ℝ)^(-σ) ≤ (2894427/16777216) := rpow_mid 31 (by norm_num) rp432 rp433 h1 h2
  have hx31 : (1050679/262144) ≤ t * Real.log (((31:ℕ)):ℝ) ∧ t * Real.log (((31:ℕ)):ℝ) ≤ (1054921/262144) := imul_nn (1050679/262144) (1054921/262144) hT hL31 (by norm_num)
  have hd31 := dtrig _ (8225/2048) (2121/262144) (by norm_num) hx31
  have hc31 : (-1295144821/2000000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ≤ (-6351360437/10000000000) := cos_encl2 _ (8225/2048) (isub (-1295144821/2000000000) (-6351360437/10000000000) (imul_py (-6413647237/10000000000) (-1282687461/2000000000) pt273.1 hd31.1 (by norm_num)) (imul_nx (-15519217/2500000000) (15519217/2500000000) pt273.2 hd31.2 (by norm_num)) (by norm_num))
  have hs31 : (-308970161/400000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ≤ (-1190659/1562500) := sin_encl2 _ (8225/2048) (iadd (-308970161/400000000) (-1190659/1562500) (imul_py (-7672361379/10000000000) (-3836055123/5000000000) pt273.2 hd31.1 (by norm_num)) (imul_nx (-25946323/5000000000) (25946323/5000000000) pt273.1 hd31.2 (by norm_num)) (by norm_num))
  have hr31 : (-1117200297/10000000000) ≤ rr 31 σ t ∧ rr 31 σ t ≤ (-1081142691/10000000000) := imul_px (-1117200297/10000000000) (-1081142691/10000000000) hp31 hc31 (by norm_num)
  have hi31 : (-666299147/5000000000) ≤ ii 31 σ t ∧ ii 31 σ t ≤ (-648565189/5000000000) := imul_px (-666299147/5000000000) (-648565189/5000000000) hp31 hs31 (by norm_num)
  have hS31 : (-7737559883/2000000000) ≤ SR 31 σ t ∧ SR 31 σ t ≤ (-18806422139/5000000000) := SR_step 30 hS30 hr31 (by norm_num)
  have hI31 : (17639342153/10000000000) ≤ SI 31 σ t ∧ SI 31 σ t ≤ (937789611/500000000) := SI_step 30 hI30 hi31 (by norm_num)
  have hL32 := logb32
  have hp32 : (702371/4194304) ≤ (((32:ℕ)):ℝ)^(-σ) ∧ (((32:ℕ)):ℝ)^(-σ) ≤ (1423891/8388608) := rpow_mid 32 (by norm_num) rp434 rp435 h1 h2
  have hx32 : (4241527/1048576) ≤ t * Real.log (((32:ℕ)):ℝ) ∧ t * Real.log (((32:ℕ)):ℝ) ≤ (4258697/1048576) := imul_nn (4241527/1048576) (4258697/1048576) hT hL32 (by norm_num)
  have hd32 := dtrig _ (8301/2048) (8585/1048576) (by norm_num) hx32
  have hc32 : (-6189301229/10000000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ≤ (-6059654331/10000000000) := cos_encl2 _ (8301/2048) (isub (-6189301229/10000000000) (-6059654331/10000000000) (imul_py (-95696569/156250000) (-765546893/1250000000) pt274.1 hd32.1 (by norm_num)) (imul_nx (-64720813/10000000000) (64720813/10000000000) pt274.2 hd32.2 (by norm_num)) (by norm_num))
  have hs32 : (-3977587359/5000000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ≤ (-785462229/1000000000) := sin_encl2 _ (8301/2048) (iadd (-3977587359/5000000000) (-785462229/1000000000) (imul_py (-7905030977/10000000000) (-7904766031/10000000000) pt274.2 hd32.1 (by norm_num)) (imul_nx (-50143741/10000000000) (50143741/10000000000) pt274.1 hd32.2 (by norm_num)) (by norm_num))
  have hr32 : (-525289197/5000000000) ≤ rr 32 σ t ∧ rr 32 σ t ≤ (-1014739387/10000000000) := imul_px (-525289197/5000000000) (-1014739387/10000000000) hp32 hc32 (by norm_num)
  have hi32 : (-1350319587/10000000000) ≤ ii 32 σ t ∧ ii 32 σ t ≤ (-1315321663/10000000000) := imul_px (-1350319587/10000000000) (-1315321663/10000000000) hp32 hs32 (by norm_num)
  have hS32 : (-39738377809/10000000000) ≤ SR 32 σ t ∧ SR 32 σ t ≤ (-7725516733/2000000000) := SR_step 31 hS31 hr32 (by norm_num)
  have hI32 : (8144511283/5000000000) ≤ SI 32 σ t ∧ SI 32 σ t ≤ (17440470557/10000000000) := SI_step 31 hI31 hi32 (by norm_num)
  have hL33 := logb33
  have hp33 : (2765259/16777216) ≤ (((33:ℕ)):ℝ)^(-σ) ∧ (((33:ℕ)):ℝ)^(-σ) ≤ (2803291/16777216) := rpow_mid 33 (by norm_num) rp436 rp437 h1 h2
  have hx33 : (2139661/524288) ≤ t * Real.log (((33:ℕ)):ℝ) ∧ t * Real.log (((33:ℕ)):ℝ) ≤ (2148339/524288) := imul_nn (2139661/524288) (2148339/524288) hT hL33 (by norm_num)
  have hd33 := dtrig _ (8375/2048) (4339/524288) (by norm_num) hx33
  have hc33 : (-5902224217/10000000000) ≤ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ≤ (-288380191/500000000) := cos_encl2 _ (8375/2048) (isub (-5902224217/10000000000) (-288380191/500000000) (imul_py (-1458753483/2500000000) (-1166962821/2000000000) pt275.1 hd33.1 (by norm_num)) (imul_nx (-13442057/2000000000) (13442057/2000000000) pt275.2 hd33.2 (by norm_num)) (by norm_num))
  have hs33 : (-816941187/1000000000) ≤ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ≤ (-8072552769/10000000000) := sin_encl2 _ (8375/2048) (iadd (-816941187/1000000000) (-8072552769/10000000000) (imul_py (-4060560689/5000000000) (-8120843261/10000000000) pt275.2 hd33.1 (by norm_num)) (imul_nx (-12072623/2500000000) (12072623/2500000000) pt275.1 hd33.2 (by norm_num)) (by norm_num))
  have hr33 : (-61637357/625000000) ≤ rr 33 σ t ∧ rr 33 σ t ≤ (-475314807/5000000000) := imul_px (-61637357/625000000) (-475314807/5000000000) hp33 hc33 (by norm_num)
  have hi33 : (-682510101/5000000000) ≤ ii 33 σ t ∧ ii 33 σ t ≤ (-332634139/2500000000) := imul_px (-682510101/5000000000) (-332634139/2500000000) hp33 hs33 (by norm_num)
  have hS33 : (-40724575521/10000000000) ≤ SR 33 σ t ∧ SR 33 σ t ≤ (-39578213279/10000000000) := SR_step 32 hS32 hr33 (by norm_num)
  have hI33 : (3731000591/2500000000) ≤ SI 33 σ t ∧ SI 33 σ t ≤ (16109934001/10000000000) := SI_step 32 hI32 hi33 (by norm_num)
  have hL34 := logb34
  have hp34 : (2723019/16777216) ≤ (((34:ℕ)):ℝ)^(-σ) ∧ (((34:ℕ)):ℝ)^(-σ) ≤ (2760793/16777216) := rpow_mid 34 (by norm_num) rp440 rp441 h1 h2
  have hx34 : (539439/131072) ≤ t * Real.log (((34:ℕ)):ℝ) ∧ t * Real.log (((34:ℕ)):ℝ) ≤ (541649/131072) := imul_nn (539439/131072) (541649/131072) hT hL34 (by norm_num)
  have hd34 := dtrig _ (4223/1024) (1105/131072) (by norm_num) hx34
  have hc34 : (-56201503/100000000) ≤ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ≤ (-273984767/500000000) := cos_encl2 _ (4223/1024) (isub (-56201503/100000000) (-273984767/500000000) (imul_py (-1110004287/2000000000) (-1109964841/2000000000) pt276.1 hd34.1 (by norm_num)) (imul_nx (-14025773/2000000000) (14025773/2000000000) pt276.2 hd34.2 (by norm_num)) (by norm_num))
  have hs34 : (-4182639261/5000000000) ≤ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ≤ (-516962763/625000000) := sin_encl2 _ (4223/1024) (iadd (-4182639261/5000000000) (-516962763/625000000) (imul_py (-8318489171/10000000000) (-8318193559/10000000000) pt276.2 hd34.1 (by norm_num)) (imul_nx (-46789351/10000000000) (46789351/10000000000) pt276.1 hd34.2 (by norm_num)) (by norm_num))
  have hr34 : (-924829937/10000000000) ≤ rr 34 σ t ∧ rr 34 σ t ≤ (-889379651/10000000000) := imul_px (-924829937/10000000000) (-889379651/10000000000) hp34 hc34 (by norm_num)
  have hi34 : (-1376557493/10000000000) ≤ ii 34 σ t ∧ ii 34 σ t ≤ (-1342486787/10000000000) := imul_px (-1376557493/10000000000) (-1342486787/10000000000) hp34 hs34 (by norm_num)
  have hS34 : (-20824702729/5000000000) ≤ SR 34 σ t ∧ SR 34 σ t ≤ (-4046759293/1000000000) := SR_step 33 hS33 hr34 (by norm_num)
  have hI34 : (13547444871/10000000000) ≤ SI 34 σ t ∧ SI 34 σ t ≤ (7383723607/5000000000) := SI_step 33 hI33 hi34 (by norm_num)
  have hL35 := logb35
  have hp35 : (1341311/8388608) ≤ (((35:ℕ)):ℝ)^(-σ) ∧ (((35:ℕ)):ℝ)^(-σ) ≤ (2720143/16777216) := rpow_mid 35 (by norm_num) rp442 rp443 h1 h2
  have hx35 : (543917/131072) ≤ t * Real.log (((35:ℕ)):ℝ) ∧ t * Real.log (((35:ℕ)):ℝ) ≤ (546131/131072) := imul_nn (543917/131072) (546131/131072) hT hL35 (by norm_num)
  have hd35 := dtrig _ (2129/512) (1107/131072) (by norm_num) hx35
  have hc35 : (-5334328427/10000000000) ≤ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ≤ (-5190507559/10000000000) := cos_encl2 _ (2129/512) (isub (-5334328427/10000000000) (-5190507559/10000000000) (imul_py (-2631255919/5000000000) (-1315581037/2500000000) pt277.1 hd35.1 (by norm_num)) (imul_nx (-71816589/10000000000) (71816589/10000000000) pt277.2 hd35.2 (by norm_num)) (by norm_num))
  have hs35 : (-8547737473/10000000000) ≤ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ≤ (-8458542587/10000000000) := sin_encl2 _ (2129/512) (iadd (-8547737473/10000000000) (-8458542587/10000000000) (imul_py (-8503291667/10000000000) (-8502988393/10000000000) pt277.2 hd35.1 (by norm_num)) (imul_nx (-22222903/5000000000) (22222903/5000000000) pt277.1 hd35.2 (by norm_num)) (by norm_num))
  have hr35 : (-86487151/1000000000) ≤ rr 35 σ t ∧ rr 35 σ t ≤ (-103743149/1250000000) := imul_px (-86487151/1000000000) (-103743149/1250000000) hp35 hc35 (by norm_num)
  have hi35 : (-86616979/625000000) ≤ ii 35 σ t ∧ ii 35 σ t ≤ (-1352493311/10000000000) := imul_px (-86616979/625000000) (-1352493311/10000000000) hp35 hs35 (by norm_num)
  have hS35 : (-5314284621/1250000000) ≤ SR 35 σ t ∧ SR 35 σ t ≤ (-20648769061/5000000000) := SR_step 34 hS34 hr35 (by norm_num)
  have hI35 : (12161573207/10000000000) ≤ SI 35 σ t ∧ SI 35 σ t ≤ (13414953903/10000000000) := SI_step 34 hI34 hi35 (by norm_num)
  have e1 := imul_nx (20003495027/10000000000) (20758924301/10000000000) hM hS35 (by norm_num)
  have e2 := imul_nn (14194836227/10000000000) (7860324553/5000000000) hT hI35 (by norm_num)
  have e3 := icmul (-605410057/200000000) (-726202043/250000000) (((35:ℕ)):ℝ) (by positivity) hr35 (by norm_num)
  have hPR : (981957101/2500000000) ≤ PRe 35 σ t ∧ PRe 35 σ t ≤ (7431491687/10000000000) := iadd (981957101/2500000000) (7431491687/10000000000) (iadd (17099165627/5000000000) (36479573407/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-24910709161/5000000000) (-12050492569/2500000000) hT hS35 (by norm_num)
  have f2 := imul_py (-6550270461/10000000000) (-2945381011/5000000000) hM hI35 (by norm_num)
  have f3 := icmul (-606318853/125000000) (-9467453177/2000000000) (((35:ℕ)):ℝ) (by positivity) hi35 (by norm_num)
  have hPI : (681321917/2000000000) ≤ PIm 35 σ t ∧ PIm 35 σ t ≤ (274152337/400000000) := isub (681321917/2000000000) (274152337/400000000) (isub (-439306563/100000000) (-8330339963/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (981957101/2500000000)^2 ≤ PRe 35 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (681321917/2000000000)^2 ≤ PIm 35 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 35 σ t (131/256) (33/64) (75/64) (2720143/16777216) (981957101/2500000000) (681321917/2000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp35.2 hdR hdI (by norm_num)

theorem cover (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (93/80) ≤ t) (h4 : t ≤ (75/64)) : ZC σ t := by
  rcases le_total σ (65/128) with g1 | g1
  · 
    rcases le_total t (747/640) with g2 | g2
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
    rcases le_total t (747/640) with g5 | g5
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

theorem zeta_ne_zero_rect (s : ℂ) : (1/2) ≤ s.re → s.re ≤ (33/64) → (93/80) ≤ |s.im| → |s.im| ≤ (75/64) → riemannZeta s ≠ 0 := by
  intro h1 h2 h0 h3
  exact zeta_of_ZC s (by linarith) (by linarith) (cover s.re |s.im| h1 h2 h0 h3)

end RB_T120_c73
end EM

#print axioms EM.RB_T120_c73.zeta_ne_zero_rect
