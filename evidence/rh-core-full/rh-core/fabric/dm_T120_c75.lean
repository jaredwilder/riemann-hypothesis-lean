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

namespace RB_T120_c75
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

theorem pt0 : ((864027893/1250000000) ≤ Real.cos (827/1024) ∧ Real.cos (827/1024) ≤ (1382444629/2000000000)) ∧ ((3613210871/5000000000) ≤ Real.sin (827/1024) ∧ Real.sin (827/1024) ≤ (7226421743/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (11703757/16777216) ≤ (((2:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (133/256) 133 256 (11703757/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (11735495/16777216) :=
  rpow_hi 2 (by norm_num) (33/64) 132 256 (11735495/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((2869210267/10000000000) ≤ Real.cos (2621/2048) ∧ Real.cos (2621/2048) ≤ (717302567/2500000000)) ∧ ((1197442799/1250000000) ≤ Real.sin (2621/2048) ∧ Real.sin (2621/2048) ≤ (9579542393/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (9480699/16777216) ≤ (((3:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (133/256) 133 256 (9480699/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4760739/8388608) :=
  rpow_hi 3 (by norm_num) (33/64) 132 256 (4760739/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((-109839049/2500000000) ≤ Real.cos (3307/2048) ∧ Real.cos (3307/2048) ≤ (-87871239/2000000000)) ∧ ((2497585911/2500000000) ≤ Real.sin (3307/2048) ∧ Real.sin (3307/2048) ≤ (1998068729/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (4082261/8388608) ≤ (((4:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (133/256) 133 256 (4082261/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2052215/4194304) :=
  rpow_hi 4 (by norm_num) (33/64) 132 256 (2052215/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-747669021/2500000000) ≤ Real.cos (3839/2048) ∧ Real.cos (3839/2048) ≤ (-2990676083/10000000000)) ∧ ((2385579811/2500000000) ≤ Real.sin (3839/2048) ∧ Real.sin (3839/2048) ≤ (1908463849/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (7270813/16777216) ≤ (((5:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (133/256) 133 256 (7270813/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (7316673/16777216) :=
  rpow_hi 5 (by norm_num) (33/64) 132 256 (7316673/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((-987014597/2000000000) ≤ Real.cos (2137/1024) ∧ Real.cos (2137/1024) ≤ (-616884123/1250000000)) ∧ ((8697416549/10000000000) ≤ Real.sin (2137/1024) ∧ Real.sin (2137/1024) ≤ (173948331/200000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (6613721/16777216) ≤ (((6:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (133/256) 133 256 (6613721/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3330089/8388608) :=
  rpow_hi 6 (by norm_num) (33/64) 132 256 (3330089/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-3205018481/5000000000) ≤ Real.cos (2321/1024) ∧ Real.cos (2321/1024) ≤ (-6410036961/10000000000)) ∧ ((1918844479/2500000000) ≤ Real.sin (2321/1024) ∧ Real.sin (2321/1024) ≤ (7675377917/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (1526177/4194304) ≤ (((7:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (133/256) 133 256 (1526177/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (6151293/16777216) :=
  rpow_hi 7 (by norm_num) (33/64) 132 256 (6151293/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-376156823/500000000) ≤ Real.cos (4961/2048) ∧ Real.cos (4961/2048) ≤ (-7523136459/10000000000)) ∧ ((6588051139/10000000000) ≤ Real.sin (4961/2048) ∧ Real.sin (4961/2048) ≤ (329402557/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (5695557/16777216) ≤ (((8:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (133/256) 133 256 (5695557/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (5742015/16777216) :=
  rpow_hi 8 (by norm_num) (33/64) 132 256 (5742015/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((-8353526489/10000000000) ≤ Real.cos (2621/1024) ∧ Real.cos (2621/1024) ≤ (-1044190811/1250000000)) ∧ ((5497144277/10000000000) ≤ Real.sin (2621/1024) ∧ Real.sin (2621/1024) ≤ (2748572139/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (1339371/4194304) ≤ (((9:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (133/256) 133 256 (1339371/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2701835/8388608) :=
  rpow_hi 9 (by norm_num) (33/64) 132 256 (2701835/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((-8962904371/10000000000) ≤ Real.cos (5493/2048) ∧ Real.cos (5493/2048) ≤ (-896290437/1000000000)) ∧ ((2217337663/5000000000) ≤ Real.sin (5493/2048) ∧ Real.sin (5493/2048) ≤ (4434675327/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (5072107/16777216) ≤ (((10:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (133/256) 133 256 (5072107/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (5117939/16777216) :=
  rpow_hi 10 (by norm_num) (33/64) 132 256 (5117939/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-4699218419/5000000000) ≤ Real.cos (715/256) ∧ Real.cos (715/256) ≤ (-9398436837/10000000000)) ∧ ((3416048157/10000000000) ≤ Real.sin (715/256) ∧ Real.sin (715/256) ≤ (1708024079/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (2413535/8388608) ≤ (((11:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (133/256) 133 256 (2413535/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2436251/8388608) :=
  rpow_hi 11 (by norm_num) (33/64) 132 256 (2436251/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-9696352577/10000000000) ≤ Real.cos (741/256) ∧ Real.cos (741/256) ≤ (-151505509/156250000)) ∧ ((97822261/400000000) ≤ Real.sin (741/256) ∧ Real.sin (741/256) ≤ (1222778263/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (576715/2097152) ≤ (((12:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (133/256) 133 256 (576715/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4658727/16777216) :=
  rpow_hi 12 (by norm_num) (33/64) 132 256 (4658727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-4940980619/5000000000) ≤ Real.cos (6119/2048) ∧ Real.cos (6119/2048) ≤ (-9881961237/10000000000)) ∧ ((1531940631/10000000000) ≤ Real.sin (6119/2048) ∧ Real.sin (6119/2048) ≤ (191492579/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (4425795/16777216) ≤ (((13:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (133/256) 133 256 (4425795/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2235183/8388608) :=
  rpow_hi 13 (by norm_num) (33/64) 132 256 (2235183/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((-997731237/1000000000) ≤ Real.cos (787/256) ∧ Real.cos (787/256) ≤ (-9977312369/10000000000)) ∧ ((1051921/15625000) ≤ Real.sin (787/256) ∧ Real.sin (787/256) ≤ (673229441/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (2129317/8388608) ≤ (((14:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 14 (by norm_num) (133/256) 133 256 (2129317/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (268923/1048576) :=
  rpow_hi 14 (by norm_num) (33/64) 132 256 (268923/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((-399967721/400000000) ≤ Real.cos (1615/512) ∧ Real.cos (1615/512) ≤ (-156237391/156250000)) ∧ ((-127038797/10000000000) ≤ Real.sin (1615/512) ∧ Real.sin (1615/512) ≤ (-31759699/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (4108691/16777216) ≤ (((15:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 15 (by norm_num) (133/256) 133 256 (4108691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2076195/8388608) :=
  rpow_hi 15 (by norm_num) (33/64) 132 256 (2076195/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((-9961393227/10000000000) ≤ Real.cos (3307/1024) ∧ Real.cos (3307/1024) ≤ (-4980696613/5000000000)) ∧ ((-219465969/2500000000) ≤ Real.sin (3307/1024) ∧ Real.sin (3307/1024) ≤ (-7022911/80000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (3973211/16777216) ≤ (((16:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 16 (by norm_num) (133/256) 133 256 (3973211/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((16:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2008241/8388608) :=
  rpow_hi 16 (by norm_num) (33/64) 132 256 (2008241/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((-987433513/1000000000) ≤ Real.cos (6759/2048) ∧ Real.cos (6759/2048) ≤ (-9874335129/10000000000)) ∧ ((-1580349881/10000000000) ≤ Real.sin (6759/2048) ∧ Real.sin (6759/2048) ≤ (-39508747/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (962505/4194304) ≤ (((17:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 17 (by norm_num) (133/256) 133 256 (962505/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((17:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (1946435/8388608) :=
  rpow_hi 17 (by norm_num) (33/64) 132 256 (1946435/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((-4873851631/5000000000) ≤ Real.cos (6895/2048) ∧ Real.cos (6895/2048) ≤ (-9747703261/10000000000)) ∧ ((-174383/781250) ≤ Real.sin (6895/2048) ∧ Real.sin (6895/2048) ≤ (-2232102399/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (934343/4194304) ≤ (((18:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 18 (by norm_num) (133/256) 133 256 (934343/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((18:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3779813/16777216) :=
  rpow_hi 18 (by norm_num) (33/64) 132 256 (3779813/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((-9587869191/10000000000) ≤ Real.cos (439/128) ∧ Real.cos (439/128) ≤ (-958786919/1000000000)) ∧ ((-2774669/9765625) ≤ Real.sin (439/128) ∧ Real.sin (439/128) ≤ (-568252211/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (3633851/16777216) ≤ (((19:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 19 (by norm_num) (133/256) 133 256 (3633851/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((19:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3675893/16777216) :=
  rpow_hi 19 (by norm_num) (33/64) 132 256 (3675893/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((-9400042923/10000000000) ≤ Real.cos (7147/2048) ∧ Real.cos (7147/2048) ≤ (-4700021461/5000000000)) ∧ ((-42645327/125000000) ≤ Real.sin (7147/2048) ∧ Real.sin (7147/2048) ≤ (-3411626159/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (3538293/16777216) ≤ (((20:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 20 (by norm_num) (133/256) 133 256 (3538293/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((20:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3579947/16777216) :=
  rpow_hi 20 (by norm_num) (33/64) 132 256 (3579947/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((-9191835199/10000000000) ≤ Real.cos (7263/2048) ∧ Real.cos (7263/2048) ≤ (-4595917599/5000000000)) ∧ ((-3938294769/10000000000) ≤ Real.sin (7263/2048) ∧ Real.sin (7263/2048) ≤ (-246143423/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp58 : (862433/4194304) ≤ (((21:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 21 (by norm_num) (133/256) 133 256 (862433/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((21:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (54547/262144) :=
  rpow_hi 21 (by norm_num) (33/64) 132 256 (54547/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt60 : ((-8964989731/10000000000) ≤ Real.cos (3687/1024) ∧ Real.cos (3687/1024) ≤ (-896498973/1000000000)) ∧ ((-4430458117/10000000000) ≤ Real.sin (3687/1024) ∧ Real.sin (3687/1024) ≤ (-1107614529/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp61 : (841839/4194304) ≤ (((22:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 22 (by norm_num) (133/256) 133 256 (841839/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((22:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (1704133/8388608) :=
  rpow_hi 22 (by norm_num) (33/64) 132 256 (1704133/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt63 : ((-4361887967/5000000000) ≤ Real.cos (935/256) ∧ Real.cos (935/256) ≤ (-8723775933/10000000000)) ∧ ((-1222081561/2500000000) ≤ Real.sin (935/256) ∧ Real.sin (935/256) ≤ (-4888326243/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp64 : (3290481/16777216) ≤ (((23:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 23 (by norm_num) (133/256) 133 256 (3290481/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((23:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (832759/4194304) :=
  rpow_hi 23 (by norm_num) (33/64) 132 256 (832759/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt66 : ((-1693919511/2000000000) ≤ Real.cos (3791/1024) ∧ Real.cos (3791/1024) ≤ (-4234798777/5000000000)) ∧ ((-5316570067/10000000000) ≤ Real.sin (3791/1024) ∧ Real.sin (3791/1024) ≤ (-2658285033/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp67 : (804631/4194304) ≤ (((24:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 24 (by norm_num) (133/256) 133 256 (804631/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((24:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3258733/16777216) :=
  rpow_hi 24 (by norm_num) (33/64) 132 256 (3258733/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt69 : ((-4104191711/5000000000) ≤ Real.cos (7679/2048) ∧ Real.cos (7679/2048) ≤ (-8208383421/10000000000)) ∧ ((-5711605869/10000000000) ≤ Real.sin (7679/2048) ∧ Real.sin (7679/2048) ≤ (-1427901467/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp70 : (3150983/16777216) ≤ (((25:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 25 (by norm_num) (133/256) 133 256 (3150983/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (((25:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (1595429/8388608) :=
  rpow_hi 25 (by norm_num) (33/64) 132 256 (1595429/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt72 : ((-7937677027/10000000000) ≤ Real.cos (7773/2048) ∧ Real.cos (7773/2048) ≤ (-3968838513/5000000000)) ∧ ((-3041105203/5000000000) ≤ Real.sin (7773/2048) ∧ Real.sin (7773/2048) ≤ (-1216442081/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp73 : (3087427/16777216) ≤ (((26:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 26 (by norm_num) (133/256) 133 256 (3087427/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((26:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (48859/262144) :=
  rpow_hi 26 (by norm_num) (33/64) 132 256 (48859/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt75 : ((-3831407531/5000000000) ≤ Real.cos (7863/2048) ∧ Real.cos (7863/2048) ≤ (-7662815061/10000000000)) ∧ ((-803131229/1250000000) ≤ Real.sin (7863/2048) ∧ Real.sin (7863/2048) ≤ (-6425049831/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp76 : (378435/2097152) ≤ (((27:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 27 (by norm_num) (133/256) 133 256 (378435/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (((27:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (1533357/8388608) :=
  rpow_hi 27 (by norm_num) (33/64) 132 256 (1533357/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp78 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (67/128) 134 256 (11672111/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp79 : (((2:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (5851881/8388608) :=
  rpow_hi 2 (by norm_num) (133/256) 133 256 (5851881/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (67/128) 134 256 (9440101/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp81 : (((3:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (18517/32768) :=
  rpow_hi 3 (by norm_num) (133/256) 133 256 (18517/32768) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp82 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (67/128) 134 256 (8120429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (((4:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (8164527/16777216) :=
  rpow_hi 4 (by norm_num) (133/256) 133 256 (8164527/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp84 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (67/128) 134 256 (3612623/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp85 : (((5:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (3635409/8388608) :=
  rpow_hi 5 (by norm_num) (133/256) 133 256 (3635409/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (67/128) 134 256 (820949/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp87 : (((6:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (3306863/8388608) :=
  rpow_hi 6 (by norm_num) (133/256) 133 256 (3306863/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp88 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (67/128) 134 256 (378655/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (((7:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (6104713/16777216) :=
  rpow_hi 7 (by norm_num) (133/256) 133 256 (6104713/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp90 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (67/128) 134 256 (5649481/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp91 : (((8:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (2847781/8388608) :=
  rpow_hi 8 (by norm_num) (133/256) 133 256 (2847781/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (67/128) 134 256 (2655849/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp93 : (((9:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (5357489/16777216) :=
  rpow_hi 9 (by norm_num) (133/256) 133 256 (5357489/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp94 : (5026691/16777216) ≤ (((10:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (67/128) 134 256 (5026691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (((10:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (317007/1048576) :=
  rpow_hi 10 (by norm_num) (133/256) 133 256 (317007/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp96 : (4782067/16777216) ≤ (((11:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (67/128) 134 256 (4782067/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp97 : (((11:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (4827075/16777216) :=
  rpow_hi 11 (by norm_num) (133/256) 133 256 (4827075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (4569153/16777216) ≤ (((12:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (67/128) 134 256 (4569153/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp99 : (((12:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (4613725/16777216) :=
  rpow_hi 12 (by norm_num) (133/256) 133 256 (4613725/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp100 : (4381673/16777216) ≤ (((13:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (67/128) 134 256 (4381673/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (((13:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (553225/2097152) :=
  rpow_hi 13 (by norm_num) (133/256) 133 256 (553225/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp102 : (2107479/8388608) ≤ (((14:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (67/128) 134 256 (2107479/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp103 : (((14:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (4258639/16777216) :=
  rpow_hi 14 (by norm_num) (133/256) 133 256 (4258639/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (4065457/16777216) ≤ (((15:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (67/128) 134 256 (4065457/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp105 : (((15:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (513587/2097152) :=
  rpow_hi 15 (by norm_num) (133/256) 133 256 (513587/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp106 : (982603/4194304) ≤ (((16:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (67/128) 134 256 (982603/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp107 : (((16:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (124163/524288) :=
  rpow_hi 16 (by norm_num) (133/256) 133 256 (124163/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp108 : (3807645/16777216) ≤ (((17:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (67/128) 134 256 (3807645/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp109 : (((17:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (3850025/16777216) :=
  rpow_hi 17 (by norm_num) (133/256) 133 256 (3850025/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (923853/4194304) ≤ (((18:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 18 (by norm_num) (67/128) 134 256 (923853/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp111 : (((18:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (3737377/16777216) :=
  rpow_hi 18 (by norm_num) (133/256) 133 256 (3737377/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp112 : (3592295/16777216) ≤ (((19:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 19 (by norm_num) (67/128) 134 256 (3592295/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (((19:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (56779/262144) :=
  rpow_hi 19 (by norm_num) (133/256) 133 256 (56779/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp114 : (3497129/16777216) ≤ (((20:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 20 (by norm_num) (67/128) 134 256 (3497129/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp115 : (((20:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (1769149/8388608) :=
  rpow_hi 20 (by norm_num) (133/256) 133 256 (1769149/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp116 : (852237/4194304) ≤ (((21:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 21 (by norm_num) (67/128) 134 256 (852237/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp117 : (((21:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (3449737/16777216) :=
  rpow_hi 21 (by norm_num) (133/256) 133 256 (3449737/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp118 : (1663471/8388608) ≤ (((22:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 22 (by norm_num) (67/128) 134 256 (1663471/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp119 : (((22:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (3367361/16777216) :=
  rpow_hi 22 (by norm_num) (133/256) 133 256 (3367361/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp120 : (3250425/16777216) ≤ (((23:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 23 (by norm_num) (67/128) 134 256 (3250425/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp121 : (((23:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (1645243/8388608) :=
  rpow_hi 23 (by norm_num) (133/256) 133 256 (1645243/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt122 : ((6891022353/10000000000) ≤ Real.cos (415/512) ∧ Real.cos (415/512) ≤ (3445511177/5000000000)) ∧ ((3623320677/5000000000) ≤ Real.sin (415/512) ∧ Real.sin (415/512) ≤ (1449328271/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt123 : ((141120057/500000000) ≤ Real.cos (2631/2048) ∧ Real.cos (2631/2048) ≤ (2822401141/10000000000)) ∧ ((1918687591/2000000000) ≤ Real.sin (2631/2048) ∧ Real.sin (2631/2048) ≤ (2398359489/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt124 : ((-251381093/5000000000) ≤ Real.cos (415/256) ∧ Real.cos (415/256) ≤ (-100552437/2000000000)) ∧ ((1248419189/1250000000) ≤ Real.sin (415/256) ∧ Real.sin (415/256) ≤ (9987353513/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt125 : ((-3065133427/10000000000) ≤ Real.cos (3855/2048) ∧ Real.cos (3855/2048) ≤ (-1532566713/5000000000)) ∧ ((4759331809/5000000000) ≤ Real.sin (3855/2048) ∧ Real.sin (3855/2048) ≤ (9518663619/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt126 : ((-626415441/1250000000) ≤ Real.cos (1073/512) ∧ Real.cos (1073/512) ≤ (-5011323527/10000000000)) ∧ ((4326853259/5000000000) ≤ Real.sin (1073/512) ∧ Real.sin (1073/512) ≤ (8653706519/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt127 : ((-810120901/1250000000) ≤ Real.cos (4661/2048) ∧ Real.cos (4661/2048) ≤ (-6480967207/10000000000)) ∧ ((1903895087/2500000000) ≤ Real.sin (4661/2048) ∧ Real.sin (4661/2048) ≤ (7615580349/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt128 : ((-3793556573/5000000000) ≤ Real.cos (4981/2048) ∧ Real.cos (4981/2048) ≤ (-1517422629/2000000000)) ∧ ((6514270037/10000000000) ≤ Real.sin (4981/2048) ∧ Real.sin (4981/2048) ≤ (3257135019/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt129 : ((-8409453551/10000000000) ≤ Real.cos (5263/2048) ∧ Real.cos (5263/2048) ≤ (-168189071/200000000)) ∧ ((5411200511/10000000000) ≤ Real.sin (5263/2048) ∧ Real.sin (5263/2048) ≤ (10568751/19531250)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt130 : ((-4505012219/5000000000) ≤ Real.cos (5515/2048) ∧ Real.cos (5515/2048) ≤ (-9010024437/10000000000)) ∧ ((271133757/625000000) ≤ Real.sin (5515/2048) ∧ Real.sin (5515/2048) ≤ (4338140113/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt131 : ((-4718103589/5000000000) ≤ Real.cos (5743/2048) ∧ Real.cos (5743/2048) ≤ (-9436207177/10000000000)) ∧ ((662057221/2000000000) ≤ Real.sin (5743/2048) ∧ Real.sin (5743/2048) ≤ (1655143053/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt132 : ((-4862172499/5000000000) ≤ Real.cos (93/32) ∧ Real.cos (93/32) ≤ (-9724344997/10000000000)) ∧ ((2331762073/10000000000) ≤ Real.sin (93/32) ∧ Real.sin (93/32) ≤ (1165881037/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt133 : ((-9899924967/10000000000) ≤ Real.cos (3) ∧ Real.cos (3) ≤ (-4949962483/5000000000)) ∧ ((17640001/125000000) ≤ Real.sin (3) ∧ Real.sin (3) ≤ (1411200081/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt134 : ((-499239347/500000000) ≤ Real.cos (6321/2048) ∧ Real.cos (6321/2048) ≤ (-9984786939/10000000000)) ∧ ((275694471/5000000000) ≤ Real.sin (6321/2048) ∧ Real.sin (6321/2048) ≤ (551388943/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt135 : ((-2499193623/2500000000) ≤ Real.cos (3243/1024) ∧ Real.cos (3243/1024) ≤ (-9996774491/10000000000)) ∧ ((-25396803/1000000000) ≤ Real.sin (3243/1024) ∧ Real.sin (3243/1024) ≤ (-253968029/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt136 : ((-4974477247/5000000000) ≤ Real.cos (6641/2048) ∧ Real.cos (6641/2048) ≤ (-9948954493/10000000000)) ∧ ((-201822149/2000000000) ≤ Real.sin (6641/2048) ∧ Real.sin (6641/2048) ≤ (-126138843/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt137 : ((-492632147/500000000) ≤ Real.cos (3393/1024) ∧ Real.cos (3393/1024) ≤ (-9852642939/10000000000)) ∧ ((-1710387997/10000000000) ≤ Real.sin (3393/1024) ∧ Real.sin (3393/1024) ≤ (-427596999/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt138 : ((-9716276181/10000000000) ≤ Real.cos (6923/2048) ∧ Real.cos (6923/2048) ≤ (-485813809/500000000)) ∧ ((-118257951/500000000) ≤ Real.sin (6923/2048) ∧ Real.sin (6923/2048) ≤ (-2365159019/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt139 : ((-9546676619/10000000000) ≤ Real.cos (7053/2048) ∧ Real.cos (7053/2048) ≤ (-4773338309/5000000000)) ∧ ((-1488368699/5000000000) ≤ Real.sin (7053/2048) ∧ Real.sin (7053/2048) ≤ (-2976737397/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt140 : ((-1870504507/2000000000) ≤ Real.cos (7175/2048) ∧ Real.cos (7175/2048) ≤ (-4676261267/5000000000)) ∧ ((-1769909761/5000000000) ≤ Real.sin (7175/2048) ∧ Real.sin (7175/2048) ≤ (-3539819521/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt141 : ((-9135148681/10000000000) ≤ Real.cos (1823/512) ∧ Real.cos (1823/512) ≤ (-228378717/250000000)) ∧ ((-2034026707/5000000000) ≤ Real.sin (1823/512) ∧ Real.sin (1823/512) ≤ (-4068053413/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt142 : ((-4449565471/5000000000) ≤ Real.cos (1851/512) ∧ Real.cos (1851/512) ≤ (-8899130941/10000000000)) ∧ ((-912260237/2000000000) ≤ Real.sin (1851/512) ∧ Real.sin (1851/512) ≤ (-71270331/156250000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt143 : ((-865123621/1000000000) ≤ Real.cos (3755/1024) ∧ Real.cos (3755/1024) ≤ (-8651236209/10000000000)) ∧ ((-501558691/1000000000) ≤ Real.sin (3755/1024) ∧ Real.sin (3755/1024) ≤ (-5015586909/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt144 : ((-8390812223/10000000000) ≤ Real.cos (1903/512) ∧ Real.cos (1903/512) ≤ (-4195406111/5000000000)) ∧ ((-1360015401/2500000000) ≤ Real.sin (1903/512) ∧ Real.sin (1903/512) ≤ (-5440061603/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt145 : ((-8120991417/10000000000) ≤ Real.cos (3855/1024) ∧ Real.cos (3855/1024) ≤ (-1015123927/1250000000)) ∧ ((-2917597403/5000000000) ≤ Real.sin (3855/1024) ∧ Real.sin (3855/1024) ≤ (-1167038961/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt146 : ((-784470651/1000000000) ≤ Real.cos (1951/512) ∧ Real.cos (1951/512) ≤ (-7844706509/10000000000)) ∧ ((-6201659437/10000000000) ≤ Real.sin (1951/512) ∧ Real.sin (1951/512) ≤ (-1550414859/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt147 : ((-7564686767/10000000000) ≤ Real.cos (3947/1024) ∧ Real.cos (3947/1024) ≤ (-3782343383/5000000000)) ∧ ((-6540299239/10000000000) ≤ Real.sin (3947/1024) ∧ Real.sin (3947/1024) ≤ (-3270149619/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt148 : ((-7280110791/10000000000) ≤ Real.cos (7981/2048) ∧ Real.cos (7981/2048) ≤ (-728011079/1000000000)) ∧ ((-6855653643/10000000000) ≤ Real.sin (7981/2048) ∧ Real.sin (7981/2048) ≤ (-3427826821/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp149 : (46419/262144) ≤ (((28:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 28 (by norm_num) (133/256) 133 256 (46419/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp150 : (((28:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3009743/16777216) :=
  rpow_hi 28 (by norm_num) (33/64) 132 256 (3009743/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt151 : ((-3496438983/5000000000) ≤ Real.cos (8065/2048) ∧ Real.cos (8065/2048) ≤ (-1398575593/2000000000)) ∧ ((-3574201231/5000000000) ≤ Real.sin (8065/2048) ∧ Real.sin (8065/2048) ≤ (-7148402461/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp152 : (2917145/16777216) ≤ (((29:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 29 (by norm_num) (133/256) 133 256 (2917145/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp153 : (((29:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (1477887/8388608) :=
  rpow_hi 29 (by norm_num) (33/64) 132 256 (1477887/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp154 : (3178815/16777216) ≤ (((24:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 24 (by norm_num) (67/128) 134 256 (3178815/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp155 : (((24:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (3218529/16777216) :=
  rpow_hi 24 (by norm_num) (133/256) 133 256 (3218529/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp156 : (5820275/8388608) ≤ (((2:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (135/256) 135 256 (5820275/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp157 : (((2:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2918029/4194304) :=
  rpow_hi 2 (by norm_num) (67/128) 134 256 (2918029/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp158 : (2349919/4194304) ≤ (((3:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (135/256) 135 256 (2349919/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp159 : (((3:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (4720053/8388608) :=
  rpow_hi 3 (by norm_num) (67/128) 134 256 (4720053/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp160 : (4038287/8388608) ≤ (((4:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (135/256) 135 256 (4038287/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp161 : (((4:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (4060217/8388608) :=
  rpow_hi 4 (by norm_num) (67/128) 134 256 (4060217/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp162 : (1794991/4194304) ≤ (((5:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (135/256) 135 256 (1794991/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp163 : (((5:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (7225251/16777216) :=
  rpow_hi 5 (by norm_num) (67/128) 134 256 (7225251/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp164 : (3260893/8388608) ≤ (((6:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (135/256) 135 256 (3260893/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp165 : (((6:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (6567597/16777216) :=
  rpow_hi 6 (by norm_num) (67/128) 134 256 (6567597/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp166 : (6012603/16777216) ≤ (((7:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (135/256) 135 256 (6012603/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp167 : (((7:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (6058485/16777216) :=
  rpow_hi 7 (by norm_num) (67/128) 134 256 (6058485/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp168 : (5603777/16777216) ≤ (((8:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (135/256) 135 256 (5603777/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp169 : (((8:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2824743/8388608) :=
  rpow_hi 8 (by norm_num) (67/128) 134 256 (2824743/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp170 : (5266303/16777216) ≤ (((9:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (135/256) 135 256 (5266303/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp171 : (((9:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (5311703/16777216) :=
  rpow_hi 9 (by norm_num) (67/128) 134 256 (5311703/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp172 : (4981681/16777216) ≤ (((10:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (135/256) 135 256 (4981681/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp173 : (((10:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (628337/2097152) :=
  rpow_hi 10 (by norm_num) (67/128) 134 256 (628337/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp174 : (1184371/4194304) ≤ (((11:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (135/256) 135 256 (1184371/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp175 : (((11:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (597759/2097152) :=
  rpow_hi 11 (by norm_num) (67/128) 134 256 (597759/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp176 : (4525017/16777216) ≤ (((12:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (135/256) 135 256 (4525017/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp177 : (((12:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2284579/8388608) :=
  rpow_hi 12 (by norm_num) (67/128) 134 256 (2284579/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp178 : (2168995/8388608) ≤ (((13:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (135/256) 135 256 (2168995/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp179 : (((13:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2190839/8388608) :=
  rpow_hi 13 (by norm_num) (67/128) 134 256 (2190839/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp180 : (2085865/8388608) ≤ (((14:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 14 (by norm_num) (135/256) 135 256 (2085865/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp181 : (((14:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (4214963/16777216) :=
  rpow_hi 14 (by norm_num) (67/128) 134 256 (4214963/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp182 : (2011339/8388608) ≤ (((15:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 15 (by norm_num) (135/256) 135 256 (2011339/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp183 : (((15:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2032731/8388608) :=
  rpow_hi 15 (by norm_num) (67/128) 134 256 (2032731/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp184 : (1944037/8388608) ≤ (((16:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 16 (by norm_num) (135/256) 135 256 (1944037/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp185 : (((16:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (3930417/16777216) :=
  rpow_hi 16 (by norm_num) (67/128) 134 256 (3930417/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp186 : (1882869/8388608) ≤ (((17:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 17 (by norm_num) (135/256) 135 256 (1882869/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp187 : (((17:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (1903825/8388608) :=
  rpow_hi 17 (by norm_num) (67/128) 134 256 (1903825/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp188 : (913481/4194304) ≤ (((18:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 18 (by norm_num) (135/256) 135 256 (913481/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp189 : (((18:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (3695417/16777216) :=
  rpow_hi 18 (by norm_num) (67/128) 134 256 (3695417/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp190 : (1775607/8388608) ≤ (((19:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 19 (by norm_num) (135/256) 135 256 (1775607/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp191 : (((19:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (898075/4194304) :=
  rpow_hi 19 (by norm_num) (67/128) 134 256 (898075/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp192 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (17/32) 136 256 (11609075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp193 : (((2:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (11640555/16777216) :=
  rpow_hi 2 (by norm_num) (135/256) 135 256 (11640555/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp194 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (17/32) 136 256 (146241/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp195 : (((3:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (9399681/16777216) :=
  rpow_hi 3 (by norm_num) (135/256) 135 256 (9399681/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp196 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (17/32) 136 256 (2008239/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp197 : (((4:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (8076579/16777216) :=
  rpow_hi 4 (by norm_num) (135/256) 135 256 (8076579/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp198 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (17/32) 136 256 (3567483/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp199 : (((5:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (7179969/16777216) :=
  rpow_hi 5 (by norm_num) (135/256) 135 256 (7179969/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp200 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (17/32) 136 256 (6476299/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp201 : (((6:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (6521791/16777216) :=
  rpow_hi 6 (by norm_num) (135/256) 135 256 (6521791/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp202 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (17/32) 136 256 (5967073/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp203 : (((7:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (93947/262144) :=
  rpow_hi 7 (by norm_num) (135/256) 135 256 (93947/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp204 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (17/32) 136 256 (5558443/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp205 : (((8:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (2801891/8388608) :=
  rpow_hi 8 (by norm_num) (135/256) 135 256 (2801891/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp206 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (17/32) 136 256 (326331/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp207 : (((9:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (1316577/4194304) :=
  rpow_hi 9 (by norm_num) (135/256) 135 256 (1316577/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp208 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (17/32) 136 256 (2468537/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp209 : (((10:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (2490843/8388608) :=
  rpow_hi 10 (by norm_num) (135/256) 135 256 (2490843/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp210 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (17/32) 136 256 (1173329/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp211 : (((11:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (4737489/16777216) :=
  rpow_hi 11 (by norm_num) (135/256) 135 256 (4737489/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp212 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 12 (by norm_num) (17/32) 136 256 (2240653/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp213 : (((12:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (2262511/8388608) :=
  rpow_hi 12 (by norm_num) (135/256) 135 256 (2262511/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp214 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 13 (by norm_num) (17/32) 136 256 (536843/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp215 : (((13:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (4337995/16777216) :=
  rpow_hi 13 (by norm_num) (135/256) 135 256 (4337995/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp216 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 14 (by norm_num) (17/32) 136 256 (4128945/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp217 : (((14:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (4171735/16777216) :=
  rpow_hi 14 (by norm_num) (135/256) 135 256 (4171735/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp218 : (3980349/16777216) ≤ (((15:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 15 (by norm_num) (17/32) 136 256 (3980349/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp219 : (((15:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (4022683/16777216) :=
  rpow_hi 15 (by norm_num) (135/256) 135 256 (4022683/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp220 : (3846191/16777216) ≤ (((16:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 16 (by norm_num) (17/32) 136 256 (3846191/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp221 : (((16:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (3888079/16777216) :=
  rpow_hi 16 (by norm_num) (135/256) 135 256 (3888079/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp222 : (864111/4194304) ≤ (((20:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 20 (by norm_num) (135/256) 135 256 (864111/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp223 : (((20:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (1748567/8388608) :=
  rpow_hi 20 (by norm_num) (67/128) 134 256 (1748567/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp224 : (3368647/16777216) ≤ (((21:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 21 (by norm_num) (135/256) 135 256 (3368647/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp225 : (((21:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (3408953/16777216) :=
  rpow_hi 21 (by norm_num) (67/128) 134 256 (3408953/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp226 : (3724291/16777216) ≤ (((17:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 17 (by norm_num) (17/32) 136 256 (3724291/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp227 : (((17:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (3765743/16777216) :=
  rpow_hi 17 (by norm_num) (135/256) 135 256 (3765743/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (133/256)) (h3 : (93/80) ≤ t) (h4 : t ≤ (747/640)) : ZC σ t := by
  refine ⟨27, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (93/80) ≤ t ∧ t ≤ (747/640) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-123/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11703757/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (844925/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (848771/1048576) := imul_nn (844925/1048576) (848771/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (827/1024) (1923/1048576) (by norm_num) hx2
  have hc2 : (6898958871/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3462737897/5000000000) := cos_encl2 _ (827/1024) (isub (6898958871/10000000000) (3462737897/5000000000) (imul_nn (21600661/31250000) (1382444629/2000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-13252649/10000000000) (13252649/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3606866577/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3619549089/5000000000) := sin_encl2 _ (827/1024) (iadd (3606866577/5000000000) (3619549089/5000000000) (imul_nn (7226409589/10000000000) (7226421743/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-2535287/2000000000) (2535287/2000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (601587729/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2422150569/5000000000) := imul_nn (601587729/1250000000) (2422150569/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (5032287829/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (5063676863/10000000000) := imul_nn (5032287829/10000000000) (5063676863/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1851587729/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7422150569/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (5032287829/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (5063676863/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9480699/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (669587/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (672365/524288) := imul_nn (669587/524288) (672365/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2621/2048) (1389/524288) (by norm_num) hx3
  have hc3 : (568764209/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (144729471/500000000) := cos_encl2 _ (2621/2048) (isub (568764209/2000000000) (144729471/500000000) (imul_nn (2869200197/10000000000) (717302567/2500000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-1586197/625000000) (1586197/625000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9571907353/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9587143813/10000000000) := sin_encl2 _ (2621/2048) (iadd (9571907353/10000000000) (9587143813/10000000000) (imul_nn (9579508773/10000000000) (9579542393/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-380071/500000000) (380071/500000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (321405069/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (13141999/80000000) := imul_nn (321405069/2000000000) (13141999/80000000) hp3 hc3 (by norm_num)
  have hi3 : (1081804901/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1088187443/2000000000) := imul_nn (1081804901/2000000000) (1088187443/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (16419727177/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16487051013/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (5220656167/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (5252307039/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (4082261/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1689703/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1696665/1048576) := imul_nn (1689703/1048576) (1696665/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3307/2048) (3481/1048576) (by norm_num) hx4
  have hc4 : (-472521543/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-203094213/5000000000) := cos_encl2 _ (3307/2048) (isub (-472521543/10000000000) (-203094213/5000000000) (imul_py (-109839049/2500000000) (-439353773/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-33165347/10000000000) (33165347/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (2497207511/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4995901097/5000000000) := sin_encl2 _ (3307/2048) (iadd (2497207511/2500000000) (4995901097/5000000000) (imul_nn (9990288593/10000000000) (1998068729/2000000000) pt6.2 hd4.1 (by norm_num)) (imul_nx (-1458549/10000000000) (1458549/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-231198263/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-19766893/1000000000) := imul_px (-231198263/10000000000) (-19766893/1000000000) hp4 hc4 (by norm_num)
  have hi4 : (4860998549/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (488885077/1000000000) := imul_nn (4860998549/10000000000) (488885077/1000000000) hp4 hs4 (by norm_num)
  have hS4 : (8094264457/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (16289382083/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (15302310883/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (962091553/625000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7270813/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1961369/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1969767/1048576) := imul_nn (1961369/1048576) (1969767/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3839/2048) (4199/1048576) (by norm_num) hx5
  have hc5 : (-94652753/312500000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2952440091/10000000000) := cos_encl2 _ (3839/2048) (isub (-94652753/312500000) (-2952440091/10000000000) (imul_py (-747669021/2500000000) (-2990652103/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-9553003/2500000000) (9553003/2500000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2382566659/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9554295343/10000000000) := sin_encl2 _ (3839/2048) (iadd (2382566659/2500000000) (9554295343/10000000000) (imul_nn (4771121367/5000000000) (1908463849/2000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-5988049/5000000000) (5988049/5000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-1320921407/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1279511439/10000000000) := imul_px (-1320921407/10000000000) (-1279511439/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (4130171927/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4166701721/10000000000) := imul_nn (4130171927/10000000000) (4166701721/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (14867607507/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (3752467661/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1943248281/1000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19560166569/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6613721/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (545917/262144) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (548227/262144) := imul_nn (545917/262144) (548227/262144) hT hL6 (by norm_num)
  have hd6 := dtrig _ (2137/1024) (1155/262144) (by norm_num) hx6
  have hc6 : (-1243348397/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4896704479/10000000000) := cos_encl2 _ (2137/1024) (isub (-1243348397/2500000000) (-4896704479/10000000000) (imul_py (-987014597/2000000000) (-2467512541/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-38320603/10000000000) (38320603/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (8675588319/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (217979009/250000000) := sin_encl2 _ (2137/1024) (iadd (8675588319/10000000000) (217979009/250000000) (imul_nn (8697332129/10000000000) (173948331/200000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-2174381/1000000000) (2174381/1000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-493581393/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-965161241/5000000000) := imul_px (-493581393/2500000000) (-965161241/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (1709995289/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (216331929/625000000) := imul_nn (1709995289/5000000000) (216331929/625000000) hp6 hs6 (by norm_num)
  have hS6 : (2578656387/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (6539774081/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (5713118347/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (23021477433/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1526177/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (1185919/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1190785/524288) := imul_nn (1185919/524288) (1190785/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2321/1024) (2433/524288) (by norm_num) hx7
  have hc7 : (-3222827581/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-6374349741/10000000000) := cos_encl2 _ (2321/1024) (isub (-3222827581/5000000000) (-6374349741/10000000000) (imul_py (-3205018481/5000000000) (-6409967941/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-178091/50000000) (178091/50000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (3822774493/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (3852562101/5000000000) := sin_encl2 _ (2321/1024) (iadd (3822774493/5000000000) (3852562101/5000000000) (imul_nn (7675295271/10000000000) (7675377917/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-5949257/2000000000) (5949257/2000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-94530853/400000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1159713979/5000000000) := imul_px (-94530853/400000000) (-1159713979/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (556395579/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (56501003/200000000) := imul_nn (556395579/2000000000) (56501003/200000000) hp7 hs7 (by norm_num)
  have hS7 : (1053001061/1000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2690030051/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (25634451283/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (25846527583/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5695557/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5742015/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (316847/131072) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (318161/131072) := imul_nn (316847/131072) (318161/131072) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4961/2048) (657/131072) (by norm_num) hx8
  have hc8 : (-7556159147/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7490019261/10000000000) := cos_encl2 _ (4961/2048) (isub (-7556159147/10000000000) (-7490019261/10000000000) (imul_py (-376156823/500000000) (-1880760487/2500000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-33022687/10000000000) (33022687/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (6550258561/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (3312880477/5000000000) := sin_encl2 _ (4961/2048) (iadd (6550258561/10000000000) (3312880477/5000000000) (imul_nn (52703747/80000000) (329402557/500000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-18854907/5000000000) (18854907/5000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-646525311/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-254272411/1000000000) := imul_px (-646525311/2500000000) (-254272411/1000000000) hp8 hc8 (by norm_num)
  have hi8 : (444738519/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (283458969/1250000000) := imul_nn (444738519/2000000000) (283458969/1250000000) hp8 hs8 (by norm_num)
  have hS8 : (3971954683/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (4108698047/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (13929071939/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (5622839867/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1339371/4194304) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2701835/8388608) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (2678349/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2689459/1048576) := imul_nn (2678349/1048576) (2689459/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (2621/1024) (5555/1048576) (by norm_num) hx9
  have hc9 : (-1676529699/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-416214363/500000000) := cos_encl2 _ (2621/1024) (isub (-1676529699/2000000000) (-416214363/500000000) (imul_py (-8353526489/10000000000) (-4176704633/5000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-14561003/5000000000) (14561003/5000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (2726406493/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (5541398429/10000000000) := sin_encl2 _ (2621/1024) (iadd (2726406493/5000000000) (5541398429/10000000000) (imul_nn (5497067137/10000000000) (2748572139/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-44254151/10000000000) (44254151/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-134995777/500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1329101199/5000000000) := imul_px (-134995777/500000000) (-1329101199/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (348250369/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (356958967/2000000000) := imul_nn (348250369/2000000000) (356958967/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (2621996913/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (173724803/312500000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (29599395723/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (2989899417/1000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5072107/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5117939/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (2806733/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2818099/1048576) := imul_nn (2806733/1048576) (2818099/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5493/2048) (5683/1048576) (by norm_num) hx10
  have hc10 : (-8986939119/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-4469368993/5000000000) := cos_encl2 _ (5493/2048) (isub (-8986939119/10000000000) (-4469368993/5000000000) (imul_py (-8962904371/10000000000) (-4481386367/5000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-6008687/2500000000) (6008687/2500000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (4386033663/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (4483251859/10000000000) := sin_encl2 _ (5493/2048) (iadd (4386033663/10000000000) (4483251859/10000000000) (imul_nn (886922039/2000000000) (4434675327/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-12144133/2500000000) (12144133/2500000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-548298433/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-1351184711/5000000000) := imul_px (-548298433/2000000000) (-1351184711/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (1325990679/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1367629143/10000000000) := imul_nn (1325990679/10000000000) (1367629143/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2502501661/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1428412137/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (15462693201/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (31266623313/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2413535/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2436251/8388608) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (730633/262144) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (733687/262144) := imul_nn (730633/262144) (733687/262144) hT hL11 (by norm_num)
  have hd11 := dtrig _ (715/256) (1527/262144) (by norm_num) hx11
  have hc11 : (-1883667093/2000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-234459469/250000000) := cos_encl2 _ (715/256) (isub (-1883667093/2000000000) (-234459469/250000000) (imul_py (-4699218419/5000000000) (-9398277387/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-19898627/10000000000) (19898627/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (13129859/39062500) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (694158891/2000000000) := sin_encl2 _ (715/256) (iadd (13129859/39062500) (694158891/2000000000) (imul_nn (3415990201/10000000000) (1708024079/5000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-54746297/10000000000) (54746297/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2735308313/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1349153839/5000000000) := imul_px (-2735308313/10000000000) (-1349153839/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (483541477/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (201600229/2000000000) := imul_nn (483541477/5000000000) (201600229/2000000000) hp11 hs11 (by norm_num)
  have hS11 : (-58201663/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (39629149/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (7973117339/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (16137312229/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (576715/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4658727/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (3029025/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (3041247/1048576) := imul_nn (3029025/1048576) (3041247/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (741/256) (6111/1048576) (by norm_num) hx12
  have hc12 : (-4855302523/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9681935441/10000000000) := cos_encl2 _ (741/256) (isub (-4855302523/5000000000) (-9681935441/10000000000) (imul_py (-9696352577/10000000000) (-969618791/1000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-14252469/10000000000) (14252469/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (2389005583/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (156379121/625000000) := sin_encl2 _ (741/256) (iadd (2389005583/10000000000) (156379121/625000000) (imul_nn (2445514993/10000000000) (1222778263/5000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-5650941/1000000000) (5650941/1000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2696457977/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-83203873/312500000) := imul_px (-2696457977/10000000000) (-83203873/312500000) hp12 hc12 (by norm_num)
  have hi12 : (164243621/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (694778093/10000000000) := imul_nn (164243621/2500000000) (694778093/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-2929264629/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-125200367/500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (25429253/7812500) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (32969402551/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4425795/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2235183/8388608) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (3126595/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3139261/1048576) := imul_nn (3126595/1048576) (3139261/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (6119/2048) (6333/1048576) (by norm_num) hx13
  have hc13 : (-9891213577/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1974505733/2000000000) := cos_encl2 _ (6119/2048) (isub (-9891213577/10000000000) (-1974505733/2000000000) (imul_py (-4940980619/5000000000) (-2470445251/2500000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-9252339/10000000000) (9252339/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (368057351/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (795811959/5000000000) := sin_encl2 _ (6119/2048) (iadd (368057351/2500000000) (795811959/5000000000) (imul_nn (153191269/1000000000) (191492579/1250000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-29841643/5000000000) (29841643/5000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-527111827/2000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-325544089/1250000000) := imul_px (-527111827/2000000000) (-325544089/1250000000) hp13 hc13 (by norm_num)
  have hi13 : (194185541/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (424095479/10000000000) := imul_nn (194185541/5000000000) (424095479/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1391205941/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1277090013/2500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (16468907461/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (3339349803/1000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2129317/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (268923/1048576) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14 : (1608465/524288) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1615087/524288) := imul_nn (1608465/524288) (1615087/524288) hT hL14 (by norm_num)
  have hd14 := dtrig _ (787/256) (3311/524288) (by norm_num) hx14
  have hc14 : (-998156397/1000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-997286181/1000000000) := cos_encl2 _ (787/256) (isub (-998156397/1000000000) (-997286181/1000000000) (imul_py (-997731237/1000000000) (-997711341/1000000000) pt36.1 hd14.1 (by norm_num)) (imul_px (-10629/25000000) (10629/25000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (610206979/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (736238477/10000000000) := sin_encl2 _ (787/256) (iadd (610206979/10000000000) (736238477/10000000000) (imul_nn (134643203/2000000000) (673229441/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-15752259/2500000000) (15752259/2500000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-2559921387/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-1265727531/5000000000) := imul_px (-2559921387/10000000000) (-1265727531/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (77445751/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (188819371/10000000000) := imul_nn (77445751/5000000000) (188819371/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-8124745151/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-3819907557/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (4136588303/1250000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (33582317401/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4108691/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2076195/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15 : (1650349/524288) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1657171/524288) := imul_nn (1650349/524288) (1657171/524288) hT hL15 (by norm_num)
  have hd15 := dtrig _ (1615/512) (3411/524288) (by norm_num) hx15
  have hc15 : (-625001221/625000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-2499538723/2500000000) := cos_encl2 _ (1615/512) (isub (-625001221/625000000) (-2499538723/2500000000) (imul_py (-399967721/400000000) (-9998981403/10000000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-826511/10000000000) (826511/10000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (-192093209/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-12396339/2000000000) := sin_encl2 _ (1615/512) (iadd (-192093209/10000000000) (-12396339/2000000000) (imul_py (-127038797/10000000000) (-127036107/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_nx (-16263603/2500000000) (16263603/2500000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-495004429/2000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-2448518813/10000000000) := imul_px (-495004429/2000000000) (-2448518813/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-23771701/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-3035827/2000000000) := imul_px (-23771701/5000000000) (-3035827/2000000000) hp15 hs15 (by norm_num)
  have hS15 : (-41405341/39062500) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-10088333927/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (16522581511/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (16783569133/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3973211/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16 : (1689703/524288) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (1696665/524288) := imul_nn (1689703/524288) (1696665/524288) hT hL16 (by norm_num)
  have hd16 := dtrig _ (3307/1024) (3481/524288) (by norm_num) hx16
  have hc16 : (-2491805447/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-4977672551/5000000000) := cos_encl2 _ (3307/1024) (isub (-2491805447/2500000000) (-4977672551/5000000000) (imul_py (-9961393227/10000000000) (-9961173663/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_nx (-5828561/10000000000) (5828561/10000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-944002353/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-12682907/156250000) := sin_encl2 _ (3307/1024) (iadd (-944002353/10000000000) (-12682907/156250000) (imul_py (-219465969/2500000000) (-35113781/400000000) pt42.2 hd16.1 (by norm_num)) (imul_nx (-66138477/10000000000) (66138477/10000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-2386162693/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-294705381/1250000000) := imul_px (-2386162693/10000000000) (-294705381/1250000000) hp16 hc16 (by norm_num)
  have hi16 : (-56498773/2500000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-192229711/10000000000) := imul_px (-56498773/2500000000) (-192229711/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (-12985929989/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-497839079/400000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (3281916793/1000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (6674981711/2000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (962505/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1946435/8388608) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17 : (107925/32768) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (108363/32768) := imul_nn (107925/32768) (108363/32768) hT hL17 (by norm_num)
  have hd17 := dtrig _ (6759/2048) (219/32768) (by norm_num) hx17
  have hc17 : (-9884897161/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-1232944071/1250000000) := cos_encl2 _ (6759/2048) (isub (-9884897161/10000000000) (-1232944071/1250000000) (imul_py (-987433513/1000000000) (-9874114599/10000000000) pt45.1 hd17.1 (by norm_num)) (imul_nx (-10562031/10000000000) (10562031/10000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-329268703/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-1514320951/10000000000) := sin_encl2 _ (6759/2048) (iadd (-329268703/2000000000) (-1514320951/10000000000) (imul_py (-1580349881/10000000000) (-316062917/2000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-32996817/5000000000) (32996817/5000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-2293623663/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-1131739457/5000000000) := imul_px (-2293623663/10000000000) (-1131739457/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (-76401249/2000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-34750497/1000000000) := imul_px (-76401249/2000000000) (-34750497/1000000000) hp17 hs17 (by norm_num)
  have hS17 : (-3819888413/2500000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-14709455889/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (6487432337/2000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (6605480717/2000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (934343/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3779813/16777216) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18 : (3522997/1048576) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (3537483/1048576) := imul_nn (3522997/1048576) (3537483/1048576) hT hL18 (by norm_num)
  have hd18 := dtrig _ (6895/2048) (7243/1048576) (by norm_num) hx18
  have hc18 : (-9763121427/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9732052549/10000000000) := cos_encl2 _ (6895/2048) (isub (-9763121427/10000000000) (-9732052549/10000000000) (imul_py (-4873851631/5000000000) (-4873735357/5000000000) pt48.1 hd18.1 (by norm_num)) (imul_nx (-3083633/2000000000) (3083633/2000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-2299434301/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-2164717247/10000000000) := sin_encl2 _ (6895/2048) (iadd (-2299434301/10000000000) (-2164717247/10000000000) (imul_py (-174383/781250) (-558012287/2500000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-67331901/10000000000) (67331901/10000000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-1099788347/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1083979031/5000000000) := imul_px (-1099788347/5000000000) (-1083979031/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (-518049697/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-241111327/5000000000) := imul_px (-518049697/10000000000) (-241111327/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (-8739565173/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-16877413951/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (7979777997/2500000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (32545180931/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3633851/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3675893/16777216) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19 : (3588921/1048576) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (3603655/1048576) := imul_nn (3588921/1048576) (3603655/1048576) hT hL19 (by norm_num)
  have hd19 := dtrig _ (439/128) (7367/1048576) (by norm_num) hx19
  have hc19 : (-2401957773/2500000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-74747427/78125000) := cos_encl2 _ (439/128) (isub (-2401957773/2500000000) (-74747427/78125000) (imul_py (-9587869191/10000000000) (-9587632557/10000000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-19961901/10000000000) (19961901/10000000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-363577841/1250000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2773829259/10000000000) := sin_encl2 _ (439/128) (iadd (-363577841/1250000000) (-2773829259/10000000000) (imul_py (-2774669/9765625) (-2841190931/10000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-8420209/1250000000) (8420209/1250000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-2105078641/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1036151933/5000000000) := imul_px (-2105078641/10000000000) (-1036151933/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (-637280103/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-300397939/5000000000) := imul_px (-637280103/10000000000) (-300397939/5000000000) hp19 hs19 (by norm_num)
  have hS19 : (-19584208987/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-18949717817/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (6256366377/2000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (31944385053/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3538293/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3579947/16777216) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20 : (1825853/524288) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (1833411/524288) := imul_nn (1825853/524288) (1833411/524288) hT hL20 (by norm_num)
  have hd20 := dtrig _ (7147/2048) (3779/524288) (by norm_num) hx20
  have hc20 : (-9424633483/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-9375208179/10000000000) := cos_encl2 _ (7147/2048) (isub (-9424633483/10000000000) (-9375208179/10000000000) (imul_py (-9400042923/10000000000) (-9399798739/10000000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-153691/62500000) (153691/62500000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-869845113/2500000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-835945811/2500000000) := sin_encl2 _ (7147/2048) (iadd (-869845113/2500000000) (-835945811/2500000000) (imul_py (-42645327/125000000) (-26652637/78125000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-16938573/2500000000) (16938573/2500000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-100552107/500000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-247152399/1250000000) := imul_px (-100552107/500000000) (-247152399/1250000000) hp20 hc20 (by norm_num)
  have hi20 : (-742435313/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-70519953/1000000000) := imul_px (-742435313/10000000000) (-70519953/1000000000) hp20 hs20 (by norm_num)
  have hS20 : (-21595251127/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-20926937009/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (7634849143/2500000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (31239185523/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (862433/4194304) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (54547/262144) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21 : (3711167/1048576) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (3726145/1048576) := imul_nn (3711167/1048576) (3726145/1048576) hT hL21 (by norm_num)
  have hd21 := dtrig _ (7263/2048) (7489/1048576) (by norm_num) hx21
  have hc21 : (-2304990691/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9163473199/10000000000) := cos_encl2 _ (7263/2048) (isub (-2304990691/2500000000) (-9163473199/10000000000) (imul_py (-9191835199/10000000000) (-2297900191/2500000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-5625513/2000000000) (5625513/2000000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-250246467/625000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-193627281/500000000) := sin_encl2 _ (7263/2048) (iadd (-250246467/625000000) (-193627281/500000000) (imul_py (-3938294769/10000000000) (-3938194323/10000000000) pt57.2 hd21.1 (by norm_num)) (imul_nx (-65648703/10000000000) (65648703/10000000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-959246271/5000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-1884193821/10000000000) := imul_px (-959246271/5000000000) (-1884193821/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-416570863/5000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-31850921/400000000) := imul_px (-416570863/5000000000) (-31850921/400000000) hp21 hs21 (by norm_num)
  have hS21 : (-23513743669/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-2281113083/1000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (14853127423/5000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (15221456249/5000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (841839/4194304) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (1704133/8388608) := rpow_mid 22 (by norm_num) rp61 rp62 h1 h2
  have hx22 : (1883943/524288) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (1891545/524288) := imul_nn (1883943/524288) (1891545/524288) hT hL22 (by norm_num)
  have hd22 := dtrig _ (3687/1024) (3801/524288) (by norm_num) hx22
  have hc22 : (-8997109809/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-8932634051/10000000000) := cos_encl2 _ (3687/1024) (isub (-8997109809/10000000000) (-8932634051/10000000000) (imul_py (-8964989731/10000000000) (-8964754129/10000000000) pt60.1 hd22.1 (by norm_num)) (imul_nx (-16060039/5000000000) (16060039/5000000000) pt60.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-1123863197/2500000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-1091336753/2500000000) := sin_encl2 _ (3687/1024) (iadd (-1123863197/2500000000) (-1091336753/2500000000) (imul_py (-4430458117/10000000000) (-4430341683/10000000000) pt60.2 hd22.1 (by norm_num)) (imul_nx (-64994671/10000000000) (64994671/10000000000) pt60.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-1827749221/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-3585739/20000000) := imul_px (-1827749221/10000000000) (-3585739/20000000) hp22 hc22 (by norm_num)
  have hi22 : (-45662221/500000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-219042263/2500000000) := imul_px (-45662221/500000000) (-219042263/2500000000) hp22 hs22 (by norm_num)
  have hS22 : (-2534149289/1000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-2460400033/1000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (14396505213/5000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (14783371723/5000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3290481/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (832759/4194304) := rpow_mid 23 (by norm_num) rp64 rp65 h1 h2
  have hx23 : (955509/262144) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (959371/262144) := imul_nn (955509/262144) (959371/262144) hT hL23 (by norm_num)
  have hd23 := dtrig _ (935/256) (1931/262144) (by norm_num) hx23
  have hc23 : (-2189946057/2500000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-108594137/125000000) := cos_encl2 _ (935/256) (isub (-2189946057/2500000000) (-108594137/125000000) (imul_py (-4361887967/5000000000) (-4361769627/5000000000) pt63.1 hd23.1 (by norm_num)) (imul_nx (-18004147/5000000000) (18004147/5000000000) pt63.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-309536697/625000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-4823932713/10000000000) := sin_encl2 _ (935/256) (iadd (-309536697/625000000) (-4823932713/10000000000) (imul_py (-1222081561/2500000000) (-4888193621/10000000000) pt63.2 hd23.1 (by norm_num)) (imul_nx (-16065227/2500000000) (16065227/2500000000) pt63.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-347842653/2000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-1703867647/10000000000) := imul_px (-347842653/2000000000) (-1703867647/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-491656247/5000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-946108039/10000000000) := imul_px (-491656247/5000000000) (-946108039/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (-5416141231/2000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-26307867977/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (6952424483/2500000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (28620635407/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (804631/4194304) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (3258733/16777216) := rpow_mid 24 (by norm_num) rp67 rp68 h1 h2
  have hx24 : (3873951/1048576) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (3890017/1048576) := imul_nn (3873951/1048576) (3890017/1048576) hT hL24 (by norm_num)
  have hd24 := dtrig _ (3791/1024) (8033/1048576) (by norm_num) hx24
  have hc24 : (-1702065417/2000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (-263394359/312500000) := cos_encl2 _ (3791/1024) (isub (-1702065417/2000000000) (-263394359/312500000) (imul_py (-1693919511/2000000000) (-4234674509/5000000000) pt66.1 hd24.1 (by norm_num)) (imul_nx (-4072953/1000000000) (4072953/1000000000) pt66.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24 : (-2690727259/5000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (-5251529603/10000000000) := sin_encl2 _ (3791/1024) (iadd (-2690727259/5000000000) (-5251529603/10000000000) (imul_py (-5316570067/10000000000) (-2658207027/5000000000) pt66.2 hd24.1 (by norm_num)) (imul_nx (-64884451/10000000000) (64884451/10000000000) pt66.1 hd24.2 (by norm_num)) (by norm_num))
  have hr24 : (-1653008683/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (-1616937763/10000000000) := imul_px (-1653008683/10000000000) (-1616937763/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (-1045270171/10000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (-1007448081/10000000000) := imul_px (-1045270171/10000000000) (-1007448081/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (-14366857419/5000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (-1396240287/500000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (26764427761/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (13806593663/5000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (3150983/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (1595429/8388608) := rpow_mid 25 (by norm_num) rp70 rp71 h1 h2
  have hx25 : (3923711/1048576) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (3939585/1048576) := imul_nn (3923711/1048576) (3939585/1048576) hT hL25 (by norm_num)
  have hd25 := dtrig _ (7679/2048) (7937/1048576) (by norm_num) hx25
  have hc25 : (-1650323271/2000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (-408245767/500000000) := cos_encl2 _ (7679/2048) (isub (-1650323271/2000000000) (-408245767/500000000) (imul_py (-4104191711/5000000000) (-8208148273/10000000000) pt69.1 hd25.1 (by norm_num)) (imul_nx (-43232933/10000000000) (43232933/10000000000) pt69.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25 : (-5773737693/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (-2824655211/5000000000) := sin_encl2 _ (7679/2048) (iadd (-5773737693/10000000000) (-2824655211/5000000000) (imul_py (-5711605869/10000000000) (-2855721123/5000000000) pt69.2 hd25.1 (by norm_num)) (imul_nx (-3883239/625000000) (3883239/625000000) pt69.1 hd25.2 (by norm_num)) (by norm_num))
  have hr25 : (-313874913/2000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (-76673953/500000000) := imul_px (-313874913/2000000000) (-76673953/500000000) hp25 hc25 (by norm_num)
  have hi25 : (-68631683/625000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (-530507597/5000000000) := imul_px (-68631683/625000000) (-530507597/5000000000) hp25 hs25 (by norm_num)
  have hS25 : (-30303089403/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (-4602857/1562500) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (25666320833/10000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (6638043033/2500000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (3087427/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (48859/262144) := rpow_mid 26 (by norm_num) rp73 rp74 h1 h2
  have hx26 : (62055/16384) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (62313/16384) := imul_nn (62055/16384) (62313/16384) hT hL26 (by norm_num)
  have hd26 := dtrig _ (7773/2048) (129/16384) (by norm_num) hx26
  have hc26 : (-319422621/400000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-7889542489/10000000000) := cos_encl2 _ (7773/2048) (isub (-319422621/400000000) (-7889542489/10000000000) (imul_py (-7937677027/10000000000) (-7937430987/10000000000) pt72.1 hd26.1 (by norm_num)) (imul_nx (-23944249/5000000000) (23944249/5000000000) pt72.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26 : (-3072353993/5000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (-6019524299/10000000000) := sin_encl2 _ (7773/2048) (iadd (-3072353993/5000000000) (-6019524299/10000000000) (imul_py (-3041105203/5000000000) (-6082021879/10000000000) pt72.2 hd26.1 (by norm_num)) (imul_nx (-3124879/500000000) (3124879/500000000) pt72.1 hd26.2 (by norm_num)) (by norm_num))
  have hr26 : (-74418401/500000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-725936487/5000000000) := imul_px (-74418401/500000000) (-725936487/5000000000) hp26 hc26 (by norm_num)
  have hi26 : (-1145264769/10000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (-69233931/625000000) := imul_px (-1145264769/10000000000) (-69233931/625000000) hp26 hs26 (by norm_num)
  have hS26 : (-31791457423/10000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (-15455078887/5000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (383141501/156250000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (6361107309/2500000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (378435/2097152) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (1533357/8388608) := rpow_mid 27 (by norm_num) rp76 rp77 h1 h2
  have hx27 : (1004381/262144) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (1008547/262144) := imul_nn (1004381/262144) (1008547/262144) hT hL27 (by norm_num)
  have hd27 := dtrig _ (7863/2048) (2083/262144) (by norm_num) hx27
  have hc27 : (-7713868601/10000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-761151961/1000000000) := cos_encl2 _ (7863/2048) (isub (-7713868601/10000000000) (-761151961/1000000000) (imul_py (-3831407531/5000000000) (-7662573149/10000000000) pt75.1 hd27.1 (by norm_num)) (imul_nx (-51053539/10000000000) (51053539/10000000000) pt75.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27 : (-6485938671/10000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (-1272791631/2000000000) := sin_encl2 _ (7863/2048) (iadd (-6485938671/10000000000) (-1272791631/2000000000) (imul_py (-803131229/1250000000) (-3212423497/5000000000) pt75.2 hd27.1 (by norm_num)) (imul_nx (-60888839/10000000000) (60888839/10000000000) pt75.1 hd27.2 (by norm_num)) (by norm_num))
  have hr27 : (-1410021117/10000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-686756473/5000000000) := imul_px (-1410021117/10000000000) (-686756473/5000000000) hp27 hc27 (by norm_num)
  have hi27 : (-237113463/2000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (-1148388149/10000000000) := imul_px (-237113463/2000000000) (-1148388149/10000000000) hp27 hs27 (by norm_num)
  have hS27 : (-1660073927/500000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (-100886471/31250000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (23335488749/10000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (24296041087/10000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have e1 := imul_nx (3877823729/2500000000) (2010245771/1250000000) hM hS27 (by norm_num)
  have e2 := imul_nn (2712750567/1000000000) (28358035457/10000000000) hT hI27 (by norm_num)
  have e3 := icmul (-38070570159/10000000000) (-18542424771/5000000000) (((27:ℕ)):ℝ) (by positivity) hr27 (by norm_num)
  have hPR : (4568230427/10000000000) ≤ PRe 27 σ t ∧ PRe 27 σ t ≤ (7355152083/10000000000) := iadd (4568230427/10000000000) (7355152083/10000000000) (iadd (21319400293/5000000000) (355520013/80000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-19376175367/5000000000) (-9382441803/2500000000) hT hS27 (by norm_num)
  have f2 := imul_py (-5884197451/5000000000) (-11211973109/10000000000) hM hI27 (by norm_num)
  have f3 := icmul (-6402063501/2000000000) (-31006480023/10000000000) (((27:ℕ)):ℝ) (by positivity) hi27 (by norm_num)
  have hPI : (1733051199/5000000000) ≤ PIm 27 σ t ∧ PIm 27 σ t ≤ (1249789039/2000000000) := isub (1733051199/5000000000) (1249789039/2000000000) (isub (-220323021/80000000) (-2576137231/1000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (4568230427/10000000000)^2 ≤ PRe 27 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1733051199/5000000000)^2 ≤ PIm 27 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 27 σ t (33/64) (133/256) (747/640) (1533357/8388608) (4568230427/10000000000) (1733051199/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp27.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx1 (σ t : ℝ) (h1 : (133/256) ≤ σ) (h2 : σ ≤ (67/128)) (h3 : (93/80) ≤ t) (h4 : t ≤ (747/640)) : ZC σ t := by
  refine ⟨23, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (93/80) ≤ t ∧ t ≤ (747/640) := ⟨h3, h4⟩
  have hM : (-123/256) ≤ σ - 1 ∧ σ - 1 ≤ (-61/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5851881/8388608) := rpow_mid 2 (by norm_num) rp78 rp79 h1 h2
  have hx2 : (844925/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (848771/1048576) := imul_nn (844925/1048576) (848771/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (827/1024) (1923/1048576) (by norm_num) hx2
  have hc2 : (6898958871/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3462737897/5000000000) := cos_encl2 _ (827/1024) (isub (6898958871/10000000000) (3462737897/5000000000) (imul_nn (21600661/31250000) (1382444629/2000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-13252649/10000000000) (13252649/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3606866577/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3619549089/5000000000) := sin_encl2 _ (827/1024) (iadd (3606866577/5000000000) (3619549089/5000000000) (imul_nn (7226409589/10000000000) (7226421743/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-2535287/2000000000) (2535287/2000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (119992217/250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (603900257/1250000000) := imul_nn (119992217/250000000) (603900257/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (1003736187/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1009996917/2000000000) := imul_nn (1003736187/2000000000) (1009996917/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (369992217/250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1853900257/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1003736187/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1009996917/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (18517/32768) := rpow_mid 3 (by norm_num) rp80 rp81 h1 h2
  have hx3 : (669587/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (672365/524288) := imul_nn (669587/524288) (672365/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2621/2048) (1389/524288) (by norm_num) hx3
  have hc3 : (568764209/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (144729471/500000000) := cos_encl2 _ (2621/2048) (isub (568764209/2000000000) (144729471/500000000) (imul_nn (2869200197/10000000000) (717302567/2500000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-1586197/625000000) (1586197/625000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9571907353/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9587143813/10000000000) := sin_encl2 _ (2621/2048) (iadd (9571907353/10000000000) (9587143813/10000000000) (imul_nn (9579508773/10000000000) (9579542393/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-380071/500000000) (380071/500000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1600143783/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1635715097/10000000000) := imul_nn (1600143783/10000000000) (1635715097/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2692931061/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (541763739/1000000000) := imul_nn (2692931061/5000000000) (541763739/1000000000) hp3 hs3 (by norm_num)
  have hS3 : (16399832463/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16466917153/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (10404543057/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (418704879/400000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8164527/16777216) := rpow_mid 4 (by norm_num) rp82 rp83 h1 h2
  have hx4 : (1689703/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1696665/1048576) := imul_nn (1689703/1048576) (1696665/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3307/2048) (3481/1048576) (by norm_num) hx4
  have hc4 : (-472521543/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-203094213/5000000000) := cos_encl2 _ (3307/2048) (isub (-472521543/10000000000) (-203094213/5000000000) (imul_py (-109839049/2500000000) (-439353773/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-33165347/10000000000) (33165347/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (2497207511/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4995901097/5000000000) := sin_encl2 _ (3307/2048) (iadd (2497207511/2500000000) (4995901097/5000000000) (imul_nn (9990288593/10000000000) (1998068729/2000000000) pt6.2 hd4.1 (by norm_num)) (imul_nx (-1458549/10000000000) (1458549/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-229949647/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-196601407/10000000000) := imul_px (-229949647/10000000000) (-196601407/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (483474643/1000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2431223953/5000000000) := imul_nn (483474643/1000000000) (2431223953/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (252654419/156250000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (8135157873/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (15239289487/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (15330069881/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3635409/8388608) := rpow_mid 5 (by norm_num) rp84 rp85 h1 h2
  have hx5 : (1961369/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1969767/1048576) := imul_nn (1961369/1048576) (1969767/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3839/2048) (4199/1048576) (by norm_num) hx5
  have hc5 : (-94652753/312500000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2952440091/10000000000) := cos_encl2 _ (3839/2048) (isub (-94652753/312500000) (-2952440091/10000000000) (imul_py (-747669021/2500000000) (-2990652103/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-9553003/2500000000) (9553003/2500000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2382566659/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9554295343/10000000000) := sin_encl2 _ (3839/2048) (iadd (2382566659/2500000000) (9554295343/10000000000) (imul_nn (4771121367/5000000000) (1908463849/2000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-5988049/5000000000) (5988049/5000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-656321469/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1271492597/10000000000) := imul_px (-656321469/5000000000) (-1271492597/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (4104287677/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2070294099/5000000000) := imul_nn (4104287677/10000000000) (2070294099/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (7428619939/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (14998823149/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (4835894291/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19470658079/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3306863/8388608) := rpow_mid 6 (by norm_num) rp86 rp87 h1 h2
  have hx6 : (545917/262144) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (548227/262144) := imul_nn (545917/262144) (548227/262144) hT hL6 (by norm_num)
  have hd6 := dtrig _ (2137/1024) (1155/262144) (by norm_num) hx6
  have hc6 : (-1243348397/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4896704479/10000000000) := cos_encl2 _ (2137/1024) (isub (-1243348397/2500000000) (-4896704479/10000000000) (imul_py (-987014597/2000000000) (-2467512541/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-38320603/10000000000) (38320603/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (8675588319/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (217979009/250000000) := sin_encl2 _ (2137/1024) (iadd (8675588319/10000000000) (217979009/250000000) (imul_nn (8697332129/10000000000) (173948331/200000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-2174381/1000000000) (2174381/1000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1960555463/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-95842949/500000000) := imul_px (-1960555463/10000000000) (-95842949/500000000) hp6 hc6 (by norm_num)
  have hi6 : (135845481/400000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1718584823/5000000000) := imul_nn (135845481/400000000) (1718584823/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (2579336883/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (13081964169/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (22739714189/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (916313109/400000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6104713/16777216) := rpow_mid 7 (by norm_num) rp88 rp89 h1 h2
  have hx7 : (1185919/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1190785/524288) := imul_nn (1185919/524288) (1190785/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2321/1024) (2433/524288) (by norm_num) hx7
  have hc7 : (-3222827581/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-6374349741/10000000000) := cos_encl2 _ (2321/1024) (isub (-3222827581/5000000000) (-6374349741/10000000000) (imul_py (-3205018481/5000000000) (-6409967941/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-178091/50000000) (178091/50000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (3822774493/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (3852562101/5000000000) := sin_encl2 _ (2321/1024) (iadd (3822774493/5000000000) (3852562101/5000000000) (imul_nn (7675295271/10000000000) (7675377917/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-5949257/2000000000) (5949257/2000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-2345375709/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-575466013/2500000000) := imul_px (-2345375709/10000000000) (-575466013/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (1380455661/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (700914441/2500000000) := imul_nn (1380455661/5000000000) (700914441/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (5275654353/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (10780100117/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (25500625511/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (25711485489/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2847781/8388608) := rpow_mid 8 (by norm_num) rp90 rp91 h1 h2
  have hx8 : (316847/131072) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (318161/131072) := imul_nn (316847/131072) (318161/131072) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4961/2048) (657/131072) (by norm_num) hx8
  have hc8 : (-7556159147/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7490019261/10000000000) := cos_encl2 _ (4961/2048) (isub (-7556159147/10000000000) (-7490019261/10000000000) (imul_py (-376156823/500000000) (-1880760487/2500000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-33022687/10000000000) (33022687/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (6550258561/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (3312880477/5000000000) := sin_encl2 _ (4961/2048) (iadd (6550258561/10000000000) (3312880477/5000000000) (imul_nn (52703747/80000000) (329402557/500000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-18854907/5000000000) (18854907/5000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2565179641/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-315269243/1250000000) := imul_px (-2565179641/10000000000) (-315269243/1250000000) hp8 hc8 (by norm_num)
  have hi8 : (441140667/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (281165781/1250000000) := imul_nn (441140667/2000000000) (281165781/1250000000) hp8 hs8 (by norm_num)
  have hS8 : (1597225813/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (8257946173/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (13853164423/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (27960811737/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5357489/16777216) := rpow_mid 9 (by norm_num) rp92 rp93 h1 h2
  have hx9 : (2678349/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2689459/1048576) := imul_nn (2678349/1048576) (2689459/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (2621/1024) (5555/1048576) (by norm_num) hx9
  have hc9 : (-1676529699/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-416214363/500000000) := cos_encl2 _ (2621/1024) (isub (-1676529699/2000000000) (-416214363/500000000) (imul_py (-8353526489/10000000000) (-4176704633/5000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-14561003/5000000000) (14561003/5000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (2726406493/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (5541398429/10000000000) := sin_encl2 _ (2621/1024) (iadd (2726406493/5000000000) (5541398429/10000000000) (imul_nn (5497067137/10000000000) (2748572139/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-44254151/10000000000) (44254151/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-669210361/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2635484933/10000000000) := imul_px (-669210361/2500000000) (-2635484933/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (1726370801/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (176954157/1000000000) := imul_nn (1726370801/10000000000) (176954157/1000000000) hp9 hs9 (by norm_num)
  have hS9 : (5309287621/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (140561531/250000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (29432699647/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (29730353307/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5026691/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (317007/1048576) := rpow_mid 10 (by norm_num) rp94 rp95 h1 h2
  have hx10 : (2806733/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2818099/1048576) := imul_nn (2806733/1048576) (2818099/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5493/2048) (5683/1048576) (by norm_num) hx10
  have hc10 : (-8986939119/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-4469368993/5000000000) := cos_encl2 _ (5493/2048) (isub (-8986939119/10000000000) (-4469368993/5000000000) (imul_py (-8962904371/10000000000) (-4481386367/5000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-6008687/2500000000) (6008687/2500000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (4386033663/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (4483251859/10000000000) := sin_encl2 _ (5493/2048) (iadd (4386033663/10000000000) (4483251859/10000000000) (imul_nn (886922039/2000000000) (4434675327/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-12144133/2500000000) (12144133/2500000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-1358472161/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2678172217/10000000000) := imul_px (-1358472161/5000000000) (-2678172217/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (657058833/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (338845783/2500000000) := imul_nn (657058833/5000000000) (338845783/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (2592343299/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2944289023/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (30746817313/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (31085736439/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4782067/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4827075/16777216) := rpow_mid 11 (by norm_num) rp96 rp97 h1 h2
  have hx11 : (730633/262144) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (733687/262144) := imul_nn (730633/262144) (733687/262144) hT hL11 (by norm_num)
  have hd11 := dtrig _ (715/256) (1527/262144) (by norm_num) hx11
  have hc11 : (-1883667093/2000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-234459469/250000000) := cos_encl2 _ (715/256) (isub (-1883667093/2000000000) (-234459469/250000000) (imul_py (-4699218419/5000000000) (-9398277387/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-19898627/10000000000) (19898627/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (13129859/39062500) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (694158891/2000000000) := sin_encl2 _ (715/256) (iadd (13129859/39062500) (694158891/2000000000) (imul_nn (3415990201/10000000000) (1708024079/5000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-54746297/10000000000) (54746297/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2709806661/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2673151229/10000000000) := imul_px (-2709806661/10000000000) (-2673151229/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (479033397/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (998603413/10000000000) := imul_nn (479033397/5000000000) (998603413/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (-58731681/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (135568897/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (31704884107/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (8021084963/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4569153/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4613725/16777216) := rpow_mid 12 (by norm_num) rp98 rp99 h1 h2
  have hx12 : (3029025/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (3041247/1048576) := imul_nn (3029025/1048576) (3041247/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (741/256) (6111/1048576) (by norm_num) hx12
  have hc12 : (-4855302523/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9681935441/10000000000) := cos_encl2 _ (741/256) (isub (-4855302523/5000000000) (-9681935441/10000000000) (imul_py (-9696352577/10000000000) (-969618791/1000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-14252469/10000000000) (14252469/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (2389005583/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (156379121/625000000) := sin_encl2 _ (741/256) (iadd (2389005583/10000000000) (156379121/625000000) (imul_nn (2445514993/10000000000) (1222778263/5000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-5650941/1000000000) (5650941/1000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2670410947/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-65920121/250000000) := imul_px (-2670410947/10000000000) (-65920121/250000000) hp12 hc12 (by norm_num)
  have hi12 : (650628329/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (688066731/10000000000) := imul_nn (650628329/10000000000) (688066731/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-2787874309/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-1182833523/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (8088878109/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (32772406583/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4381673/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (553225/2097152) := rpow_mid 13 (by norm_num) rp100 rp101 h1 h2
  have hx13 : (3126595/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3139261/1048576) := imul_nn (3126595/1048576) (3139261/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (6119/2048) (6333/1048576) (by norm_num) hx13
  have hc13 : (-9891213577/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1974505733/2000000000) := cos_encl2 _ (6119/2048) (isub (-9891213577/10000000000) (-1974505733/2000000000) (imul_py (-4940980619/5000000000) (-2470445251/2500000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-9252339/10000000000) (9252339/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (368057351/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (795811959/5000000000) := sin_encl2 _ (6119/2048) (iadd (368057351/2500000000) (795811959/5000000000) (imul_nn (153191269/1000000000) (191492579/1250000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-29841643/5000000000) (29841643/5000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-1304642351/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-515677837/2000000000) := imul_px (-1304642351/5000000000) (-515677837/2000000000) hp13 hc13 (by norm_num)
  have hi13 : (384499301/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (6560431/156250000) := imul_nn (384499301/10000000000) (6560431/156250000) hp13 hs13 (by norm_num)
  have hS13 : (-5397159011/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-4944056231/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (32740011737/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (33192274167/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2107479/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4258639/16777216) := rpow_mid 14 (by norm_num) rp102 rp103 h1 h2
  have hx14 : (1608465/524288) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1615087/524288) := imul_nn (1608465/524288) (1615087/524288) hT hL14 (by norm_num)
  have hd14 := dtrig _ (787/256) (3311/524288) (by norm_num) hx14
  have hc14 : (-998156397/1000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-997286181/1000000000) := cos_encl2 _ (787/256) (isub (-998156397/1000000000) (-997286181/1000000000) (imul_py (-997731237/1000000000) (-997711341/1000000000) pt36.1 hd14.1 (by norm_num)) (imul_px (-10629/25000000) (10629/25000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (610206979/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (736238477/10000000000) := sin_encl2 _ (787/256) (iadd (610206979/10000000000) (736238477/10000000000) (imul_nn (134643203/2000000000) (673229441/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-15752259/2500000000) (15752259/2500000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-506733389/2000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-1252746393/5000000000) := imul_px (-506733389/2000000000) (-1252746393/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (76651477/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (5840089/312500000) := imul_nn (76651477/5000000000) (5840089/312500000) hp14 hs14 (by norm_num)
  have hS14 : (-1982706489/2500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-7449549017/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (32893314691/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (6675831403/2000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4065457/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (513587/2097152) := rpow_mid 15 (by norm_num) rp104 rp105 h1 h2
  have hx15 : (1650349/524288) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1657171/524288) := imul_nn (1650349/524288) (1657171/524288) hT hL15 (by norm_num)
  have hd15 := dtrig _ (1615/512) (3411/524288) (by norm_num) hx15
  have hc15 : (-625001221/625000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-2499538723/2500000000) := cos_encl2 _ (1615/512) (isub (-625001221/625000000) (-2499538723/2500000000) (imul_py (-399967721/400000000) (-9998981403/10000000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-826511/10000000000) (826511/10000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (-192093209/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-12396339/2000000000) := sin_encl2 _ (1615/512) (iadd (-192093209/10000000000) (-12396339/2000000000) (imul_py (-127038797/10000000000) (-127036107/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_nx (-16263603/2500000000) (16263603/2500000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-2448978441/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-151422131/625000000) := imul_px (-2448978441/10000000000) (-151422131/625000000) hp15 hc15 (by norm_num)
  have hi15 : (-47043121/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-15019411/10000000000) := imul_px (-47043121/10000000000) (-15019411/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (-10379804397/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-9872303113/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (3284627157/1000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (8341034401/2500000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (982603/4194304) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (124163/524288) := rpow_mid 16 (by norm_num) rp106 rp107 h1 h2
  have hx16 : (1689703/524288) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (1696665/524288) := imul_nn (1689703/524288) (1696665/524288) hT hL16 (by norm_num)
  have hd16 := dtrig _ (3307/1024) (3481/524288) (by norm_num) hx16
  have hc16 : (-2491805447/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-4977672551/5000000000) := cos_encl2 _ (3307/1024) (isub (-2491805447/2500000000) (-4977672551/5000000000) (imul_py (-9961393227/10000000000) (-9961173663/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_nx (-5828561/10000000000) (5828561/10000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-944002353/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-12682907/156250000) := sin_encl2 _ (3307/1024) (iadd (-944002353/10000000000) (-12682907/156250000) (imul_py (-219465969/2500000000) (-35113781/400000000) pt42.2 hd16.1 (by norm_num)) (imul_nx (-66138477/10000000000) (66138477/10000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-1180229339/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-2332246771/10000000000) := imul_px (-1180229339/5000000000) (-2332246771/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (-223560647/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-95079517/5000000000) := imul_px (-223560647/10000000000) (-95079517/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (-509610523/400000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-3051137471/2500000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (32622710923/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (3317397857/1000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3807645/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3850025/16777216) := rpow_mid 17 (by norm_num) rp108 rp109 h1 h2
  have hx17 : (107925/32768) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (108363/32768) := imul_nn (107925/32768) (108363/32768) hT hL17 (by norm_num)
  have hd17 := dtrig _ (6759/2048) (219/32768) (by norm_num) hx17
  have hc17 : (-9884897161/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-1232944071/1250000000) := cos_encl2 _ (6759/2048) (isub (-9884897161/10000000000) (-1232944071/1250000000) (imul_py (-987433513/1000000000) (-9874114599/10000000000) pt45.1 hd17.1 (by norm_num)) (imul_nx (-10562031/10000000000) (10562031/10000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-329268703/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-1514320951/10000000000) := sin_encl2 _ (6759/2048) (iadd (-329268703/2000000000) (-1514320951/10000000000) (imul_py (-1580349881/10000000000) (-316062917/2000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-32996817/5000000000) (32996817/5000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-1134189999/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-2238566077/10000000000) := imul_px (-1134189999/5000000000) (-2238566077/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (-377801877/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-171840089/5000000000) := imul_px (-377801877/10000000000) (-171840089/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (-15008643073/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-14443115961/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (16122454523/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (4103787299/1250000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (923853/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3737377/16777216) := rpow_mid 18 (by norm_num) rp110 rp111 h1 h2
  have hx18 : (3522997/1048576) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (3537483/1048576) := imul_nn (3522997/1048576) (3537483/1048576) hT hL18 (by norm_num)
  have hd18 := dtrig _ (6895/2048) (7243/1048576) (by norm_num) hx18
  have hc18 : (-9763121427/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9732052549/10000000000) := cos_encl2 _ (6895/2048) (isub (-9763121427/10000000000) (-9732052549/10000000000) (imul_py (-4873851631/5000000000) (-4873735357/5000000000) pt48.1 hd18.1 (by norm_num)) (imul_nx (-3083633/2000000000) (3083633/2000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-2299434301/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-2164717247/10000000000) := sin_encl2 _ (6895/2048) (iadd (-2299434301/10000000000) (-2164717247/10000000000) (imul_py (-174383/781250) (-558012287/2500000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-67331901/10000000000) (67331901/10000000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-2174882023/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-2143618093/10000000000) := imul_px (-2174882023/10000000000) (-2143618093/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (-128058387/2500000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-14900271/312500000) := imul_px (-128058387/2500000000) (-14900271/312500000) hp18 hs18 (by norm_num)
  have hS18 : (-2147940637/1250000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-8293367027/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (15866337749/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (808837243/250000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3592295/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (56779/262144) := rpow_mid 19 (by norm_num) rp112 rp113 h1 h2
  have hx19 : (3588921/1048576) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (3603655/1048576) := imul_nn (3588921/1048576) (3603655/1048576) hT hL19 (by norm_num)
  have hd19 := dtrig _ (439/128) (7367/1048576) (by norm_num) hx19
  have hc19 : (-2401957773/2500000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-74747427/78125000) := cos_encl2 _ (439/128) (isub (-2401957773/2500000000) (-74747427/78125000) (imul_py (-9587869191/10000000000) (-9587632557/10000000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-19961901/10000000000) (19961901/10000000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-363577841/1250000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2773829259/10000000000) := sin_encl2 _ (439/128) (iadd (-363577841/1250000000) (-2773829259/10000000000) (imul_py (-2774669/9765625) (-2841190931/10000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-8420209/1250000000) (8420209/1250000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-260125657/1250000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-2048605409/10000000000) := imul_px (-260125657/1250000000) (-2048605409/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-9843629/156250000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-118785059/2000000000) := imul_px (-9843629/156250000) (-118785059/2000000000) hp19 hs19 (by norm_num)
  have hS19 : (-1204033147/625000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-18635339463/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (15551341621/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (1270382577/400000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3497129/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1769149/8388608) := rpow_mid 20 (by norm_num) rp114 rp115 h1 h2
  have hx20 : (1825853/524288) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (1833411/524288) := imul_nn (1825853/524288) (1833411/524288) hT hL20 (by norm_num)
  have hd20 := dtrig _ (7147/2048) (3779/524288) (by norm_num) hx20
  have hc20 : (-9424633483/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-9375208179/10000000000) := cos_encl2 _ (7147/2048) (isub (-9424633483/10000000000) (-9375208179/10000000000) (imul_py (-9400042923/10000000000) (-9399798739/10000000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-153691/62500000) (153691/62500000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-869845113/2500000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-835945811/2500000000) := sin_encl2 _ (7147/2048) (iadd (-869845113/2500000000) (-835945811/2500000000) (imul_py (-42645327/125000000) (-26652637/78125000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-16938573/2500000000) (16938573/2500000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-993822867/5000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-244277063/1250000000) := imul_px (-993822867/5000000000) (-244277063/1250000000) hp20 hc20 (by norm_num)
  have hi20 : (-366898921/5000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-348497669/5000000000) := imul_px (-366898921/5000000000) (-348497669/5000000000) hp20 hs20 (by norm_num)
  have hS20 : (-10626088043/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-20589555967/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (151844427/50000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (31062569087/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (852237/4194304) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3449737/16777216) := rpow_mid 21 (by norm_num) rp116 rp117 h1 h2
  have hx21 : (3711167/1048576) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (3726145/1048576) := imul_nn (3711167/1048576) (3726145/1048576) hT hL21 (by norm_num)
  have hd21 := dtrig _ (7263/2048) (7489/1048576) (by norm_num) hx21
  have hc21 : (-2304990691/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9163473199/10000000000) := cos_encl2 _ (7263/2048) (isub (-2304990691/2500000000) (-9163473199/10000000000) (imul_py (-9191835199/10000000000) (-2297900191/2500000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-5625513/2000000000) (5625513/2000000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-250246467/625000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-193627281/500000000) := sin_encl2 _ (7263/2048) (iadd (-250246467/625000000) (-193627281/500000000) (imul_py (-3938294769/10000000000) (-3938194323/10000000000) pt57.2 hd21.1 (by norm_num)) (imul_nx (-65648703/10000000000) (65648703/10000000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-1895811957/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-1861918189/10000000000) := imul_px (-1895811957/10000000000) (-1861918189/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-205823063/2500000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-786859193/10000000000) := imul_px (-205823063/2500000000) (-786859193/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-23147988043/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-5612868539/2500000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (7386398287/2500000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (15137854947/5000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (1663471/8388608) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3367361/16777216) := rpow_mid 22 (by norm_num) rp118 rp119 h1 h2
  have hx22 : (1883943/524288) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (1891545/524288) := imul_nn (1883943/524288) (1891545/524288) hT hL22 (by norm_num)
  have hd22 := dtrig _ (3687/1024) (3801/524288) (by norm_num) hx22
  have hc22 : (-8997109809/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-8932634051/10000000000) := cos_encl2 _ (3687/1024) (isub (-8997109809/10000000000) (-8932634051/10000000000) (imul_py (-8964989731/10000000000) (-8964754129/10000000000) pt60.1 hd22.1 (by norm_num)) (imul_nx (-16060039/5000000000) (16060039/5000000000) pt60.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-1123863197/2500000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-1091336753/2500000000) := sin_encl2 _ (3687/1024) (iadd (-1123863197/2500000000) (-1091336753/2500000000) (imul_py (-4430458117/10000000000) (-4430341683/10000000000) pt60.2 hd22.1 (by norm_num)) (imul_nx (-64994671/10000000000) (64994671/10000000000) pt60.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-361162623/2000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-110709501/625000000) := imul_px (-361162623/2000000000) (-110709501/625000000) hp22 hc22 (by norm_num)
  have hi22 : (-902283931/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-865653533/10000000000) := imul_px (-902283931/10000000000) (-865653533/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-12476900579/5000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-6055706543/2500000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (28643309217/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (29410056361/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3250425/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1645243/8388608) := rpow_mid 23 (by norm_num) rp120 rp121 h1 h2
  have hx23 : (955509/262144) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (959371/262144) := imul_nn (955509/262144) (959371/262144) hT hL23 (by norm_num)
  have hd23 := dtrig _ (935/256) (1931/262144) (by norm_num) hx23
  have hc23 : (-2189946057/2500000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-108594137/125000000) := cos_encl2 _ (935/256) (isub (-2189946057/2500000000) (-108594137/125000000) (imul_py (-4361887967/5000000000) (-4361769627/5000000000) pt63.1 hd23.1 (by norm_num)) (imul_nx (-18004147/5000000000) (18004147/5000000000) pt63.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-309536697/625000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-4823932713/10000000000) := sin_encl2 _ (935/256) (iadd (-309536697/625000000) (-4823932713/10000000000) (imul_py (-1222081561/2500000000) (-4888193621/10000000000) pt63.2 hd23.1 (by norm_num)) (imul_nx (-16065227/2500000000) (16065227/2500000000) pt63.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-214755143/1250000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-841562981/5000000000) := imul_px (-214755143/1250000000) (-841562981/5000000000) hp23 hc23 (by norm_num)
  have hi23 : (-971342247/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-467295393/5000000000) := imul_px (-971342247/10000000000) (-467295393/5000000000) hp23 hs23 (by norm_num)
  have hS23 : (-13335921151/5000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-12952976067/5000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (2767196697/1000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (1139018623/400000000) := SI_step 22 hI22 hi23 (by norm_num)
  have e1 := imul_nx (12345805313/10000000000) (3203746683/2500000000) hM hS23 (by norm_num)
  have e2 := imul_nn (16084330801/5000000000) (8309051869/2500000000) hT hI23 (by norm_num)
  have e3 := icmul (-4939368289/1250000000) (-19355948563/5000000000) (((23:ℕ)):ℝ) (by positivity) hr23 (by norm_num)
  have hPR : (4999520603/10000000000) ≤ PRe 23 σ t ∧ PRe 23 σ t ≤ (3669648541/5000000000) := iadd (4999520603/10000000000) (3669648541/5000000000) (iadd (8902893383/2000000000) (1439099819/312500000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-31131040937/10000000000) (-6023133871/2000000000) hT hS23 (by norm_num)
  have f2 := imul_py (-13681571351/10000000000) (-13187421759/10000000000) hM hI23 (by norm_num)
  have f3 := icmul (-22340871681/10000000000) (-10747794039/5000000000) (((23:ℕ)):ℝ) (by positivity) hi23 (by norm_num)
  have hPI : (35519689/100000000) ≤ PIm 23 σ t ∧ PIm 23 σ t ≤ (5906773677/10000000000) := isub (35519689/100000000) (5906773677/10000000000) (isub (-8971809589/5000000000) (-4108524501/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (4999520603/10000000000)^2 ≤ PRe 23 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (35519689/100000000)^2 ≤ PIm 23 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 23 σ t (133/256) (67/128) (747/640) (1645243/8388608) (4999520603/10000000000) (35519689/100000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp23.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx2 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (133/256)) (h3 : (747/640) ≤ t) (h4 : t ≤ (75/64)) : ZC σ t := by
  refine ⟨29, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (747/640) ≤ t ∧ t ≤ (75/64) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-123/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11703757/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (212025/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (212935/262144) := imul_nn (212025/262144) (212935/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (415/512) (455/262144) (by norm_num) hx2
  have hc2 : (6878434069/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3451800129/5000000000) := cos_encl2 _ (415/512) (isub (6878434069/10000000000) (3451800129/5000000000) (imul_nn (6891011973/10000000000) (3445511177/5000000000) pt122.1 hd2.1 (by norm_num)) (imul_px (-786119/625000000) (786119/625000000) pt122.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3617334889/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1451720403/2000000000) := sin_encl2 _ (415/512) (iadd (3617334889/5000000000) (1451720403/2000000000) (imul_nn (3623315219/5000000000) (1449328271/2000000000) pt122.2 hd2.1 (by norm_num)) (imul_px (-598033/500000000) (598033/500000000) pt122.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (959676753/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4828999419/10000000000) := imul_nn (959676753/2000000000) (4828999419/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (2523446591/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2538659801/5000000000) := imul_nn (2523446591/5000000000) (2538659801/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (2959676753/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14828999419/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2523446591/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2538659801/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9480699/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1344169/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1349975/1048576) := imul_nn (1344169/1048576) (1349975/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2631/2048) (2903/1048576) (by norm_num) hx3
  have hc3 : (2795830731/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2848960733/10000000000) := cos_encl2 _ (2631/2048) (isub (2795830731/10000000000) (2848960733/10000000000) (imul_nn (2822390323/10000000000) (2822401141/10000000000) pt123.1 hd3.1 (by norm_num)) (imul_px (-3319949/1250000000) (3319949/1250000000) pt123.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (2396396831/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9601251821/10000000000) := sin_encl2 _ (2631/2048) (iadd (2396396831/2500000000) (9601251821/10000000000) (imul_nn (9593401189/10000000000) (2398359489/2500000000) pt123.2 hd3.1 (by norm_num)) (imul_px (-1562773/2000000000) (1562773/2000000000) pt123.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1579906321/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (808427243/5000000000) := imul_nn (1579906321/10000000000) (808427243/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (541675497/1000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5448943853/10000000000) := imul_nn (541675497/1000000000) (5448943853/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (8189145043/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (3289170781/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1307956019/1250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2105252691/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (4082261/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1696201/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1703479/1048576) := imul_nn (1696201/1048576) (1703479/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (415/256) (3639/1048576) (by norm_num) hx4
  have hc4 : (-268711253/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-468098837/10000000000) := cos_encl2 _ (415/256) (isub (-268711253/5000000000) (-468098837/10000000000) (imul_py (-251381093/5000000000) (-502759157/10000000000) pt124.1 hd4.1 (by norm_num)) (imul_px (-216627/62500000) (216627/62500000) pt124.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (2496387143/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (998909831/1000000000) := sin_encl2 _ (415/256) (iadd (2496387143/2500000000) (998909831/1000000000) (imul_nn (9987293369/10000000000) (9987353513/10000000000) pt124.2 hd4.1 (by norm_num)) (imul_nx (-1744797/10000000000) (1744797/10000000000) pt124.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-4108647/156250000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-9111889/400000000) := imul_px (-4108647/156250000) (-9111889/400000000) hp4 hc4 (by norm_num)
  have hi4 : (4859401643/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4887527797/10000000000) := imul_nn (4859401643/10000000000) (4887527797/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (8057668339/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (405451417/250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3064609959/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3853447813/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7270813/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (984883/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (988877/524288) := imul_nn (984883/524288) (988877/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3855/2048) (1997/524288) (by norm_num) hx5
  have hc5 : (-3101389781/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-3028854837/10000000000) := cos_encl2 _ (3855/2048) (isub (-3101389781/10000000000) (-3028854837/10000000000) (imul_py (-3065133427/10000000000) (-3065111191/10000000000) pt125.1 hd5.1 (by norm_num)) (imul_px (-18128177/5000000000) (18128177/5000000000) pt125.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (190138391/200000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9530338637/10000000000) := sin_encl2 _ (3855/2048) (iadd (190138391/200000000) (9530338637/10000000000) (imul_nn (1189824321/1250000000) (9518663619/10000000000) pt125.2 hd5.1 (by norm_num)) (imul_nx (-5837509/5000000000) (5837509/5000000000) pt125.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-27050799/200000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-65631381/500000000) := imul_px (-27050799/200000000) (-65631381/500000000) hp5 hc5 (by norm_num)
  have hi5 : (2060026951/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4156254017/10000000000) := imul_nn (2060026951/5000000000) (4156254017/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (1845349591/1250000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (745271453/500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (19443103697/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19570045269/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6613721/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (2192907/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2202101/1048576) := imul_nn (2192907/1048576) (2202101/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1073/512) (4597/1048576) (by norm_num) hx6
  have hc6 : (-5049261731/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-994667433/2000000000) := cos_encl2 _ (1073/512) (isub (-5049261731/10000000000) (-994667433/2000000000) (imul_py (-626415441/1250000000) (-626409421/1250000000) pt126.1 hd6.1 (by norm_num)) (imul_px (-37938203/10000000000) (37938203/10000000000) pt126.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (8631653509/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4337838183/5000000000) := sin_encl2 _ (1073/512) (iadd (8631653509/10000000000) (4337838183/5000000000) (imul_nn (2163405839/2500000000) (8653706519/10000000000) pt126.2 hd6.1 (by norm_num)) (imul_nx (-21969847/10000000000) (21969847/10000000000) pt126.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-2004443521/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-980265869/5000000000) := imul_px (-2004443521/10000000000) (-980265869/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (3402671103/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (688809739/2000000000) := imul_nn (3402671103/10000000000) (688809739/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (12758353207/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (6472448661/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (57114437/25000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (5753523491/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1526177/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (2381569/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2391295/1048576) := imul_nn (2381569/1048576) (2391295/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4661/2048) (4863/1048576) (by norm_num) hx7
  have hc7 : (-1629071531/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-6445578593/10000000000) := cos_encl2 _ (4661/2048) (isub (-1629071531/2500000000) (-6445578593/10000000000) (imul_py (-810120901/1250000000) (-6480897509/10000000000) pt127.1 hd7.1 (by norm_num)) (imul_px (-8829729/2500000000) (8829729/2500000000) pt127.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (1896360387/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (7645637249/10000000000) := sin_encl2 _ (4661/2048) (iadd (1896360387/2500000000) (7645637249/10000000000) (imul_nn (475968653/625000000) (7615580349/10000000000) pt127.2 hd7.1 (by norm_num)) (imul_nx (-300569/100000000) (300569/100000000) pt127.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-2389167859/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1172672963/5000000000) := imul_px (-2389167859/10000000000) (-1172672963/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (345013333/1250000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1401619759/5000000000) := imul_nn (345013333/1250000000) (1401619759/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (2592296337/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2649887849/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3200735183/1250000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (12908666741/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5695557/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5742015/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (636249/262144) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (638887/262144) := imul_nn (636249/262144) (638887/262144) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4981/2048) (1319/262144) (by norm_num) hx8
  have hc8 : (-3809945127/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1888559999/2500000000) := cos_encl2 _ (4981/2048) (isub (-3809945127/5000000000) (-1888559999/2500000000) (imul_py (-3793556573/5000000000) (-474188569/625000000) pt128.1 hd8.1 (by norm_num)) (imul_px (-8194277/2500000000) (8194277/2500000000) pt128.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3238006183/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (102381957/156250000) := sin_encl2 _ (4981/2048) (iadd (3238006183/5000000000) (102381957/156250000) (imul_nn (814273447/1250000000) (3257135019/5000000000) pt128.2 hd8.1 (by norm_num)) (imul_nx (-3817521/1000000000) (3817521/1000000000) pt128.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-162994579/625000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2564525871/10000000000) := imul_px (-162994579/625000000) (-2564525871/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (1099243687/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (448515879/2000000000) := imul_nn (1099243687/5000000000) (448515879/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (1940318021/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (321401021/400000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (13902184419/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (28059912877/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1339371/4194304) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2701835/8388608) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (2689149/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2700163/1048576) := imul_nn (2689149/1048576) (2700163/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5263/2048) (5507/1048576) (by norm_num) hx9
  have hc9 : (-8437872551/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4190459287/5000000000) := cos_encl2 _ (5263/2048) (isub (-8437872551/10000000000) (-4190459287/5000000000) (imul_py (-8409453551/10000000000) (-4204668787/5000000000) pt129.1 hd9.1 (by norm_num)) (imul_px (-28419/10000000) (28419/10000000) pt129.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (1073392081/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (5455365991/10000000000) := sin_encl2 _ (5263/2048) (iadd (1073392081/2000000000) (5455365991/10000000000) (imul_nn (1352781471/2500000000) (10568751/19531250) pt129.2 hd9.1 (by norm_num)) (imul_nx (-44165479/10000000000) (44165479/10000000000) pt129.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-679425579/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-41816977/156250000) := imul_px (-679425579/2500000000) (-41816977/156250000) hp9 hc9 (by norm_num)
  have hi9 : (1713836461/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1757085177/10000000000) := imul_nn (1713836461/10000000000) (1757085177/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (630446221/1250000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (5358738997/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (29518205299/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (14908499027/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5072107/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5117939/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (2817943/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2829417/1048576) := imul_nn (2817943/1048576) (2829417/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5515/2048) (5737/1048576) (by norm_num) hx10
  have hc10 : (-9033759399/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8986154621/10000000000) := cos_encl2 _ (5515/2048) (isub (-9033759399/10000000000) (-8986154621/10000000000) (imul_py (-4505012219/5000000000) (-4504944791/5000000000) pt130.1 hd10.1 (by norm_num)) (imul_px (-23734961/10000000000) (23734961/10000000000) pt130.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (428877927/1000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (175497441/400000000) := sin_encl2 _ (5515/2048) (iadd (428877927/1000000000) (175497441/400000000) (imul_nn (2169037591/5000000000) (4338140113/10000000000) pt130.2 hd10.1 (by norm_num)) (imul_nx (-6161989/1250000000) (6161989/1250000000) pt130.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2755774829/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2716704473/10000000000) := imul_px (-2755774829/10000000000) (-2716704473/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (64829431/500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (669200121/5000000000) := imul_nn (64829431/500000000) (669200121/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (2287794939/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (660508631/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (30814793919/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (3894424787/1250000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2413535/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2436251/8388608) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (1467149/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1473267/524288) := imul_nn (1467149/524288) (1473267/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5743/2048) (3059/524288) (by norm_num) hx11
  have hc11 : (-4727760653/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-9416732433/10000000000) := cos_encl2 _ (5743/2048) (isub (-4727760653/5000000000) (-9416732433/10000000000) (imul_py (-4718103589/5000000000) (-9436046561/10000000000) pt131.1 hd11.1 (by norm_num)) (imul_px (-1207133/625000000) (1207133/625000000) pt131.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (3255173459/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (3365342407/10000000000) := sin_encl2 _ (5743/2048) (iadd (3255173459/10000000000) (3365342407/10000000000) (imul_nn (2586117/7812500) (1655143053/5000000000) pt131.2 hd11.1 (by norm_num)) (imul_nx (-55056301/10000000000) (55056301/10000000000) pt131.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-549221593/2000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-677335659/2500000000) := imul_px (-549221593/2000000000) (-677335659/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (936564811/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (195475073/2000000000) := imul_nn (936564811/10000000000) (195475073/2000000000) hp11 hs11 (by norm_num)
  have hS11 : (-229156513/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (-4206757/625000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3175135873/1000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (32132773661/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (576715/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4658727/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (3041239/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (3053609/1048576) := imul_nn (3041239/1048576) (3053609/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (93/32) (6185/1048576) (by norm_num) hx12
  have hc12 : (-243452471/250000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-971042199/1000000000) := cos_encl2 _ (93/32) (isub (-243452471/250000000) (-971042199/1000000000) (imul_py (-4862172499/5000000000) (-1215521979/1250000000) pt132.1 hd12.1 (by norm_num)) (imul_px (-6876921/5000000000) (6876921/5000000000) pt132.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (284295337/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (2389120887/10000000000) := sin_encl2 _ (93/32) (iadd (284295337/1250000000) (2389120887/10000000000) (imul_nn (2331721509/10000000000) (1165881037/5000000000) pt132.2 hd12.1 (by norm_num)) (imul_nx (-57358813/10000000000) (57358813/10000000000) pt132.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2704092503/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-166897357/625000000) := imul_px (-2704092503/10000000000) (-166897357/625000000) hp12 hc12 (by norm_num)
  have hi12 : (625447789/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (41463457/625000000) := imul_nn (625447789/10000000000) (41463457/625000000) hp12 hs12 (by norm_num)
  have hS12 : (-3162405529/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-85552057/312500000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (32376806519/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (32796188973/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4425795/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2235183/8388608) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (1569601/524288) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1576127/524288) := imul_nn (1569601/524288) (1576127/524288) hT hL13 (by norm_num)
  have hd13 := dtrig _ (3) (3263/524288) (by norm_num) hx13
  have hc13 : (-9908707823/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9890950377/10000000000) := cos_encl2 _ (3) (isub (-9908707823/10000000000) (-9890950377/10000000000) (imul_py (-9899924967/10000000000) (-9899733233/10000000000) pt133.1 hd13.1 (by norm_num)) (imul_px (-1097857/1250000000) (1097857/1250000000) pt133.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (1349558797/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (1472814033/10000000000) := sin_encl2 _ (3) (iadd (1349558797/10000000000) (1472814033/10000000000) (imul_nn (1411172749/10000000000) (1411200081/10000000000) pt133.2 hd13.1 (by norm_num)) (imul_nx (-481359/78125000) (481359/78125000) pt133.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2640220557/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1304606161/5000000000) := imul_px (-2640220557/10000000000) (-1304606161/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (89002707/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (392438041/10000000000) := imul_nn (89002707/2500000000) (392438041/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-2901313043/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-2673439073/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (32732817347/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (16594313507/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2129317/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (268923/1048576) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14 : (1614915/524288) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1621437/524288) := imul_nn (1614915/524288) (1621437/524288) hT hL14 (by norm_num)
  have hd14 := dtrig _ (6321/2048) (3261/524288) (by norm_num) hx14
  have hc14 : (-1997643301/2000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-4990582117/5000000000) := cos_encl2 _ (6321/2048) (isub (-1997643301/2000000000) (-4990582117/5000000000) (imul_py (-499239347/500000000) (-9984593799/10000000000) pt134.1 hd14.1 (by norm_num)) (imul_px (-685913/2000000000) (685913/2000000000) pt134.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (24463713/500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (613492959/10000000000) := sin_encl2 _ (6321/2048) (iadd (24463713/500000000) (613492959/10000000000) (imul_nn (137844569/2500000000) (551388943/10000000000) pt134.2 hd14.1 (by norm_num)) (imul_nx (-3881501/625000000) (3881501/625000000) pt134.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-2561627529/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-2533562503/10000000000) := imul_px (-2561627529/10000000000) (-2533562503/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (124194621/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (157339447/10000000000) := imul_nn (124194621/10000000000) (157339447/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-1672850723/2000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-7880440649/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (128347703/39062500) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (33345966461/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4108691/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2076195/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15 : (3314011/1048576) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (3327653/1048576) := imul_nn (3314011/1048576) (3327653/1048576) hT hL15 (by norm_num)
  have hd15 := dtrig _ (3243/1024) (6821/1048576) (by norm_num) hx15
  have hc15 : (-4999213279/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-9994910917/10000000000) := cos_encl2 _ (3243/1024) (isub (-4999213279/5000000000) (-9994910917/10000000000) (imul_py (-2499193623/2500000000) (-9996562983/10000000000) pt135.1 hd15.1 (by norm_num)) (imul_nx (-826033/5000000000) (826033/5000000000) pt135.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (-159498587/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-188933511/10000000000) := sin_encl2 _ (3243/1024) (iadd (-159498587/5000000000) (-188933511/10000000000) (imul_py (-25396803/1000000000) (-50792531/2000000000) pt135.2 hd15.1 (by norm_num)) (imul_nx (-8128643/1250000000) (8128643/1250000000) pt135.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-61865697/250000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-2447724373/10000000000) := imul_px (-61865697/250000000) (-2447724373/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-78952353/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-23134631/5000000000) := imul_px (-78952353/10000000000) (-23134631/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (-2167776299/2000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-5164082511/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (6555611923/2000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (33299697199/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3973211/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16 : (3393329/1048576) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3407055/1048576) := imul_nn (3393329/1048576) (3407055/1048576) hT hL16 (by norm_num)
  have hd16 := dtrig _ (6641/2048) (6863/1048576) (by norm_num) hx16
  have hc16 : (-1244444899/1250000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-4971068349/5000000000) := cos_encl2 _ (6641/2048) (isub (-1244444899/1250000000) (-4971068349/5000000000) (imul_py (-4974477247/5000000000) (-2487185349/2500000000) pt136.1 hd16.1 (by norm_num)) (imul_nx (-3302349/5000000000) (3302349/5000000000) pt136.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-537113659/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-235993139/2500000000) := sin_encl2 _ (6641/2048) (iadd (-537113659/5000000000) (-235993139/2500000000) (imul_py (-201822149/2000000000) (-1009089129/10000000000) pt136.2 hd16.1 (by norm_num)) (imul_nx (-65116573/10000000000) (65116573/10000000000) pt136.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-74480333/312500000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-2354515009/10000000000) := imul_px (-74480333/312500000) (-2354515009/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (-64292769/2500000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-55888327/2500000000) := imul_px (-64292769/2500000000) (-55888327/2500000000) hp16 hs16 (by norm_num)
  have hS16 : (-13222252151/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-12682680031/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (32520888539/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (33076143891/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (962505/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1946435/8388608) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17 : (3467411/1048576) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (3481453/1048576) := imul_nn (3467411/1048576) (3481453/1048576) hT hL17 (by norm_num)
  have hd17 := dtrig _ (3393/1024) (7021/1048576) (by norm_num) hx17
  have hc17 : (-4932047633/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-9840969751/10000000000) := cos_encl2 _ (3393/1024) (isub (-4932047633/5000000000) (-9840969751/10000000000) (imul_py (-492632147/500000000) (-9852422077/10000000000) pt137.1 hd17.1 (by norm_num)) (imul_nx (-5726163/5000000000) (5726163/5000000000) pt137.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-888179403/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-822189423/5000000000) := sin_encl2 _ (3393/1024) (iadd (-888179403/5000000000) (-822189423/5000000000) (imul_py (-1710387997/10000000000) (-342069931/2000000000) pt137.2 hd17.1 (by norm_num)) (imul_nx (-65970809/10000000000) (65970809/10000000000) pt137.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-1144398467/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-225829663/1000000000) := imul_px (-1144398467/5000000000) (-225829663/1000000000) hp17 hc17 (by norm_num)
  have hi17 : (-4121741/100000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-75470107/2000000000) := imul_px (-4121741/100000000) (-75470107/2000000000) hp17 hs17 (by norm_num)
  have hS17 : (-3102209817/2000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-14940976661/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (32108714439/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (8174698339/2500000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (934343/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3779813/16777216) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18 : (3537463/1048576) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (3551689/1048576) := imul_nn (3537463/1048576) (3551689/1048576) hT hL18 (by norm_num)
  have hd18 := dtrig _ (6923/2048) (7113/1048576) (by norm_num) hx18
  have hc18 : (-9732320203/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9700008607/10000000000) := cos_encl2 _ (6923/2048) (isub (-9732320203/10000000000) (-9700008607/10000000000) (imul_py (-9716276181/10000000000) (-9716052629/10000000000) pt138.1 hd18.1 (by norm_num)) (imul_nx (-8022011/5000000000) (8022011/5000000000) pt138.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-1215534619/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-2299194383/10000000000) := sin_encl2 _ (6923/2048) (iadd (-1215534619/5000000000) (-2299194383/10000000000) (imul_py (-118257951/500000000) (-2365104601/10000000000) pt138.2 hd18.1 (by norm_num)) (imul_nx (-32955109/5000000000) (32955109/5000000000) pt138.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-43852747/200000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1080409901/5000000000) := imul_px (-43852747/200000000) (-1080409901/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (-547706313/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-64022427/1250000000) := imul_px (-547706313/10000000000) (-64022427/1250000000) hp18 hs18 (by norm_num)
  have hS18 : (-3540737287/2000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-17101796463/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (15780504063/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (1609330697/500000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3633851/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3675893/16777216) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19 : (1801827/524288) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (1809309/524288) := imul_nn (1801827/524288) (1809309/524288) hT hL19 (by norm_num)
  have hd19 := dtrig _ (7053/2048) (3741/524288) (by norm_num) hx19
  have hc19 : (-1913583361/2000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9525193403/10000000000) := cos_encl2 _ (7053/2048) (isub (-1913583361/2000000000) (-9525193403/10000000000) (imul_py (-9546676619/10000000000) (-9546433589/10000000000) pt139.1 hd19.1 (by norm_num)) (imul_nx (-10620093/5000000000) (10620093/5000000000) pt139.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-3044856671/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-581708469/2000000000) := sin_encl2 _ (7053/2048) (iadd (-3044856671/10000000000) (-581708469/2000000000) (imul_py (-1488368699/5000000000) (-1488330809/5000000000) pt139.2 hd19.1 (by norm_num)) (imul_nx (-68119273/10000000000) (68119273/10000000000) pt139.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-2096333409/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-2063103531/10000000000) := imul_px (-2096333409/10000000000) (-2063103531/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-667129/10000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-314986989/5000000000) := imul_px (-667129/10000000) (-314986989/5000000000) hp19 hs19 (by norm_num)
  have hS19 : (-4950004961/2500000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-9582449997/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (15446939563/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (15778319981/5000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3538293/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3579947/16777216) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20 : (916511/262144) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (920289/262144) := imul_nn (916511/262144) (920289/262144) hT hL20 (by norm_num)
  have hd20 := dtrig _ (7175/2048) (1889/262144) (by norm_num) hx20
  have hc20 : (-1172253793/1250000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-1865354381/2000000000) := cos_encl2 _ (7175/2048) (isub (-1172253793/1250000000) (-1865354381/2000000000) (imul_py (-1870504507/2000000000) (-4676139857/5000000000) pt140.1 hd20.1 (by norm_num)) (imul_nx (-25507809/10000000000) (25507809/10000000000) pt140.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-721442691/2000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-3472333683/10000000000) := sin_encl2 _ (7175/2048) (iadd (-721442691/2000000000) (-3472333683/10000000000) (imul_py (-1769909761/5000000000) (-13827061/39062500) pt140.2 hd20.1 (by norm_num)) (imul_nx (-67393933/10000000000) (67393933/10000000000) pt140.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-1000548947/5000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-393400809/2000000000) := imul_px (-1000548947/5000000000) (-393400809/2000000000) hp20 hc20 (by norm_num)
  have hi20 : (-769712507/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-14646213/200000000) := imul_px (-769712507/10000000000) (-14646213/200000000) hp20 hs20 (by norm_num)
  have hS20 : (-10900558869/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-21131904039/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (30124166619/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (963260291/312500000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (862433/4194304) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (54547/262144) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21 : (1862949/524288) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1870555/524288) := imul_nn (1862949/524288) (1870555/524288) hT hL21 (by norm_num)
  have hd21 := dtrig _ (1823/512) (3803/524288) (by norm_num) hx21
  have hc21 : (-1145582113/1250000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-2276350033/2500000000) := cos_encl2 _ (1823/512) (isub (-1145582113/1250000000) (-2276350033/2500000000) (imul_py (-9135148681/10000000000) (-1826981671/2000000000) pt141.1 hd21.1 (by norm_num)) (imul_nx (-29508223/10000000000) (29508223/10000000000) pt141.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-4134316557/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-250105203/625000000) := sin_encl2 _ (1823/512) (iadd (-4134316557/10000000000) (-250105203/625000000) (imul_py (-2034026707/5000000000) (-4067946391/10000000000) pt141.2 hd21.1 (by norm_num)) (imul_nx (-66263143/10000000000) (66263143/10000000000) pt141.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-1906984483/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-936126417/5000000000) := imul_px (-1906984483/10000000000) (-936126417/5000000000) hp21 hc21 (by norm_num)
  have hi21 : (-215067449/2500000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-822826311/10000000000) := imul_px (-215067449/2500000000) (-822826311/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-23708102221/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-23004156873/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (29263896823/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (30001503001/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (841839/4194304) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (1704133/8388608) := rpow_mid 22 (by norm_num) rp61 rp62 h1 h2
  have hx22 : (3783079/1048576) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (3798617/1048576) := imul_nn (3783079/1048576) (3798617/1048576) hT hL22 (by norm_num)
  have hd22 := dtrig _ (1851/512) (7769/1048576) (by norm_num) hx22
  have hc22 : (-446646303/500000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-1773018313/2000000000) := cos_encl2 _ (1851/512) (isub (-446646303/500000000) (-1773018313/2000000000) (imul_py (-4449565471/5000000000) (-8898886683/10000000000) pt142.1 hd22.1 (by norm_num)) (imul_nx (-16897559/5000000000) (16897559/5000000000) pt142.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-4627235699/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-2247620737/5000000000) := sin_encl2 _ (1851/512) (iadd (-4627235699/10000000000) (-2247620737/5000000000) (imul_py (-912260237/2000000000) (-1140293997/2500000000) pt142.2 hd22.1 (by norm_num)) (imul_nx (-32967257/5000000000) (32967257/5000000000) pt142.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-1814710389/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-444828261/2500000000) := imul_px (-1814710389/10000000000) (-444828261/2500000000) hp22 hc22 (by norm_num)
  have hi22 : (-940015919/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-902240177/10000000000) := imul_px (-940015919/10000000000) (-902240177/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-2552281261/1000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-24783469917/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (3540485113/1250000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (3637407853/1250000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3290481/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (832759/4194304) := rpow_mid 23 (by norm_num) rp64 rp65 h1 h2
  have hx23 : (119917/32768) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (120403/32768) := imul_nn (119917/32768) (120403/32768) hT hL23 (by norm_num)
  have hd23 := dtrig _ (3755/1024) (243/32768) (by norm_num) hx23
  have hc23 : (-8688430657/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-215345097/250000000) := cos_encl2 _ (3755/1024) (isub (-8688430657/10000000000) (-215345097/250000000) (imul_py (-865123621/1000000000) (-8650998327/10000000000) pt143.1 hd23.1 (by norm_num)) (imul_nx (-37194447/10000000000) (37194447/10000000000) pt143.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-5079742501/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-990258681/2000000000) := sin_encl2 _ (3755/1024) (iadd (-5079742501/10000000000) (-990258681/2000000000) (imul_py (-501558691/1000000000) (-1253862249/2500000000) pt143.2 hd23.1 (by norm_num)) (imul_nx (-64155591/10000000000) (64155591/10000000000) pt143.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-345009271/2000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-844703853/5000000000) := imul_px (-345009271/2000000000) (-844703853/5000000000) hp23 hc23 (by norm_num)
  have hi23 : (-50427929/500000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-971087031/10000000000) := imul_px (-50427929/500000000) (-971087031/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (-5449571793/2000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-26472877623/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (6828830581/2500000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (28128175793/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (804631/4194304) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (3258733/16777216) := rpow_mid 24 (by norm_num) rp67 rp68 h1 h2
  have hx24 : (3889495/1048576) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (3905193/1048576) := imul_nn (3889495/1048576) (3905193/1048576) hT hL24 (by norm_num)
  have hd24 := dtrig _ (1903/512) (7849/1048576) (by norm_num) hx24
  have hc24 : (-1686306641/2000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (-4174928083/5000000000) := cos_encl2 _ (1903/512) (isub (-1686306641/2000000000) (-4174928083/5000000000) (imul_py (-8390812223/10000000000) (-2097644287/2500000000) pt144.1 hd24.1 (by norm_num)) (imul_nx (-20360491/5000000000) (20360491/5000000000) pt144.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24 : (-687858763/1250000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (-672137587/1250000000) := sin_encl2 _ (1903/512) (iadd (-687858763/1250000000) (-672137587/1250000000) (imul_py (-1360015401/2500000000) (-1359977299/2500000000) pt144.2 hd24.1 (by norm_num)) (imul_nx (-125617/20000000) (125617/20000000) pt144.1 hd24.2 (by norm_num)) (by norm_num))
  have hr24 : (-204713013/1250000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (-1601827887/10000000000) := imul_px (-204713013/1250000000) (-1601827887/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (-1068853403/10000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (-1031537511/10000000000) := imul_px (-1068853403/10000000000) (-1031537511/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (-28885563069/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (-2807470551/1000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (26246468921/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (13548319141/5000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (3150983/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (1595429/8388608) := rpow_mid 25 (by norm_num) rp70 rp71 h1 h2
  have hx25 : (3939533/1048576) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (3955507/1048576) := imul_nn (3939533/1048576) (3955507/1048576) hT hL25 (by norm_num)
  have hd25 := dtrig _ (3855/1024) (7987/1048576) (by norm_num) hx25
  have hc25 : (-8165438077/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (-8076309171/10000000000) := cos_encl2 _ (3855/1024) (isub (-8165438077/10000000000) (-8076309171/10000000000) (imul_py (-8120991417/10000000000) (-8120755831/10000000000) pt145.1 hd25.1 (by norm_num)) (imul_nx (-2222333/500000000) (2222333/500000000) pt145.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25 : (-1474263093/2500000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (-5773167963/10000000000) := sin_encl2 _ (3855/1024) (iadd (-1474263093/2500000000) (-5773167963/10000000000) (imul_py (-2917597403/5000000000) (-5835025529/10000000000) pt145.2 hd25.1 (by norm_num)) (imul_nx (-30928783/5000000000) (30928783/5000000000) pt145.1 hd25.2 (by norm_num)) (by norm_num))
  have hr25 : (-776492161/5000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (-30336753/200000000) := imul_px (-776492161/5000000000) (-30336753/200000000) hp25 hc25 (by norm_num)
  have hi25 : (-1121560141/10000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (-542138639/5000000000) := imul_px (-1121560141/10000000000) (-542138639/5000000000) hp25 hs25 (by norm_num)
  have hS25 : (-30438547391/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (-739788579/250000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (1256245439/500000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (6503090251/2500000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (3087427/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (48859/262144) := rpow_mid 26 (by norm_num) rp73 rp74 h1 h2
  have hx26 : (1993767/524288) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (2001881/524288) := imul_nn (1993767/524288) (2001881/524288) hT hL26 (by norm_num)
  have hd26 := dtrig _ (1951/512) (4057/524288) (by norm_num) hx26
  have hc26 : (-1578539131/2000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-7796482499/10000000000) := cos_encl2 _ (1951/512) (isub (-1578539131/2000000000) (-7796482499/10000000000) (imul_py (-784470651/1000000000) (-1961117911/2500000000) pt146.1 hd26.1 (by norm_num)) (imul_nx (-9597829/2000000000) (9597829/2000000000) pt146.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26 : (-3131181333/5000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (-3070385267/5000000000) := sin_encl2 _ (1951/512) (iadd (-3131181333/5000000000) (-3070385267/5000000000) (imul_py (-6201659437/10000000000) (-6201473763/10000000000) pt146.2 hd26.1 (by norm_num)) (imul_nx (-60703229/10000000000) (60703229/10000000000) pt146.1 hd26.2 (by norm_num)) (by norm_num))
  have hr26 : (-9194117/62500000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-143474761/1000000000) := imul_px (-9194117/62500000) (-143474761/1000000000) hp26 hc26 (by norm_num)
  have hi26 : (-583596759/5000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (-1130055233/10000000000) := imul_px (-583596759/5000000000) (-1130055233/10000000000) hp26 hs26 (by norm_num)
  have hS26 : (-31909606111/10000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (-3102629077/1000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (11978857631/5000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (24882305771/10000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (378435/2097152) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (1533357/8388608) := rpow_mid 27 (by norm_num) rp76 rp77 h1 h2
  have hx27 : (4033531/1048576) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (4049925/1048576) := imul_nn (4033531/1048576) (4049925/1048576) hT hL27 (by norm_num)
  have hd27 := dtrig _ (3947/1024) (8197/1048576) (by norm_num) hx27
  have hc27 : (-3807907021/5000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-7513328353/10000000000) := cos_encl2 _ (3947/1024) (isub (-3807907021/5000000000) (-7513328353/10000000000) (imul_py (-7564686767/10000000000) (-1891113907/2500000000) pt147.1 hd27.1 (by norm_num)) (imul_nx (-2045091/400000000) (2045091/400000000) pt147.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27 : (-3299717213/5000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (-6480964213/10000000000) := sin_encl2 _ (3947/1024) (iadd (-3299717213/5000000000) (-6480964213/10000000000) (imul_py (-6540299239/10000000000) (-32700497/50000000) pt147.2 hd27.1 (by norm_num)) (imul_nx (-59135187/10000000000) (59135187/10000000000) pt147.1 hd27.2 (by norm_num)) (by norm_num))
  have hr27 : (-278419537/2000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-27115883/200000000) := imul_px (-278419537/2000000000) (-27115883/200000000) hp27 hc27 (by norm_num)
  have hi27 : (-4825253/40000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (-1169502111/10000000000) := imul_px (-4825253/40000000) (-1169502111/10000000000) hp27 hs27 (by norm_num)
  have hS27 : (-8325425949/2500000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (-809552123/250000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (5687850503/2500000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (1185640183/500000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (46419/262144) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (3009743/16777216) := rpow_mid 28 (by norm_num) rp149 rp150 h1 h2
  have hx28 : (4077931/1048576) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (4094613/1048576) := imul_nn (4077931/1048576) (4094613/1048576) hT hL28 (by norm_num)
  have hd28 := dtrig _ (7981/2048) (8341/1048576) (by norm_num) hx28
  have hc28 : (-7334644757/10000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-7225346497/10000000000) := cos_encl2 _ (7981/2048) (isub (-7334644757/10000000000) (-7225346497/10000000000) (imul_py (-7280110791/10000000000) (-7279880463/10000000000) pt148.1 hd28.1 (by norm_num)) (imul_nx (-27266983/5000000000) (27266983/5000000000) pt148.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28 : (-3456781997/5000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (-6797526393/10000000000) := sin_encl2 _ (7981/2048) (iadd (-3456781997/5000000000) (-6797526393/10000000000) (imul_py (-6855653643/10000000000) (-856929593/1250000000) pt148.2 hd28.1 (by norm_num)) (imul_nx (-57910351/10000000000) (57910351/10000000000) pt148.1 hd28.2 (by norm_num)) (by norm_num))
  have hr28 : (-32894903/250000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-1279424129/10000000000) := imul_px (-32894903/250000000) (-1279424129/10000000000) hp28 hc28 (by norm_num)
  have hi28 : (-1240256479/10000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (-1203668127/10000000000) := imul_px (-1240256479/10000000000) (-1203668127/10000000000) hp28 hs28 (by norm_num)
  have hS28 : (-8654374979/2500000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (-33661509049/10000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (21511145533/10000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (22509135533/10000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (2917145/16777216) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (1477887/8388608) := rpow_mid 29 (by norm_num) rp152 rp153 h1 h2
  have hx29 : (2060413/524288) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (2068867/524288) := imul_nn (2060413/524288) (2068867/524288) hT hL29 (by norm_num)
  have hd29 := dtrig _ (8065/2048) (4227/524288) (by norm_num) hx29
  have hc29 : (-352525549/500000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-1733754419/2500000000) := cos_encl2 _ (8065/2048) (isub (-352525549/500000000) (-1733754419/2500000000) (imul_py (-3496438983/5000000000) (-699265069/1000000000) pt151.1 hd29.1 (by norm_num)) (imul_nx (-28816507/5000000000) (28816507/5000000000) pt151.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29 : (-7204781581/10000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (-1772947753/2500000000) := sin_encl2 _ (8065/2048) (iadd (-7204781581/10000000000) (-1772947753/2500000000) (imul_py (-3574201231/5000000000) (-7148170131/10000000000) pt151.2 hd29.1 (by norm_num)) (imul_nx (-56379119/10000000000) (56379119/10000000000) pt151.1 hd29.2 (by norm_num)) (by norm_num))
  have hr29 : (-310535983/2500000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-1205828913/10000000000) := imul_px (-310535983/2500000000) (-1205828913/10000000000) hp29 hc29 (by norm_num)
  have hi29 : (-317330749/2500000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (-616543969/5000000000) := imul_px (-317330749/2500000000) (-616543969/5000000000) hp29 hs29 (by norm_num)
  have hS29 : (-4482455481/1250000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (-17433668981/5000000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (20241822537/10000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (4255209519/2000000000) := SI_step 28 hI28 hi29 (by norm_num)
  have e1 := imul_nx (8376333143/5000000000) (17369514989/10000000000) hM hS29 (by norm_num)
  have e2 := imul_nn (11813001121/5000000000) (6233217069/2500000000) hT hI29 (by norm_num)
  have e3 := icmul (-9005543507/2500000000) (-34969038477/10000000000) (((29:ℕ)):ℝ) (by positivity) hr29 (by norm_num)
  have hPR : (8712989/20000000) ≤ PRe 29 σ t ∧ PRe 29 σ t ≤ (1833336197/2500000000) := iadd (8712989/20000000) (1833336197/2500000000) (iadd (2523666783/625000000) (8460476653/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-8404604027/2000000000) (-40696721027/10000000000) hT hS29 (by norm_num)
  have f2 := imul_py (-5152792777/5000000000) (-2431390793/2500000000) hM hI29 (by norm_num)
  have f3 := icmul (-9202591721/2500000000) (-17879775101/5000000000) (((29:ℕ)):ℝ) (by positivity) hi29 (by norm_num)
  have hPI : (3462093239/10000000000) ≤ PIm 29 σ t ∧ PIm 29 σ t ≤ (6419231411/10000000000) := isub (3462093239/10000000000) (6419231411/10000000000) (isub (-32297456963/10000000000) (-30391135473/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (8712989/20000000)^2 ≤ PRe 29 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3462093239/10000000000)^2 ≤ PIm 29 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 29 σ t (33/64) (133/256) (75/64) (1477887/8388608) (8712989/20000000) (3462093239/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp29.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx3 (σ t : ℝ) (h1 : (133/256) ≤ σ) (h2 : σ ≤ (67/128)) (h3 : (747/640) ≤ t) (h4 : t ≤ (75/64)) : ZC σ t := by
  refine ⟨24, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (747/640) ≤ t ∧ t ≤ (75/64) := ⟨h3, h4⟩
  have hM : (-123/256) ≤ σ - 1 ∧ σ - 1 ≤ (-61/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5851881/8388608) := rpow_mid 2 (by norm_num) rp78 rp79 h1 h2
  have hx2 : (212025/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (212935/262144) := imul_nn (212025/262144) (212935/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (415/512) (455/262144) (by norm_num) hx2
  have hc2 : (6878434069/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3451800129/5000000000) := cos_encl2 _ (415/512) (isub (6878434069/10000000000) (3451800129/5000000000) (imul_nn (6891011973/10000000000) (3445511177/5000000000) pt122.1 hd2.1 (by norm_num)) (imul_px (-786119/625000000) (786119/625000000) pt122.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3617334889/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1451720403/2000000000) := sin_encl2 _ (415/512) (iadd (3617334889/5000000000) (1451720403/2000000000) (imul_nn (3623315219/5000000000) (1449328271/2000000000) pt122.2 hd2.1 (by norm_num)) (imul_px (-598033/500000000) (598033/500000000) pt122.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (299088083/625000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2407970857/5000000000) := imul_nn (299088083/625000000) (2407970857/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (5033246797/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2531795217/5000000000) := imul_nn (5033246797/10000000000) (2531795217/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (924088083/625000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7407970857/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (5033246797/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2531795217/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (18517/32768) := rpow_mid 3 (by norm_num) rp80 rp81 h1 h2
  have hx3 : (1344169/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1349975/1048576) := imul_nn (1344169/1048576) (1349975/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2631/2048) (2903/1048576) (by norm_num) hx3
  have hc3 : (2795830731/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2848960733/10000000000) := cos_encl2 _ (2631/2048) (isub (2795830731/10000000000) (2848960733/10000000000) (imul_nn (2822390323/10000000000) (2822401141/10000000000) pt123.1 hd3.1 (by norm_num)) (imul_px (-3319949/1250000000) (3319949/1250000000) pt123.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (2396396831/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9601251821/10000000000) := sin_encl2 _ (2631/2048) (iadd (2396396831/2500000000) (9601251821/10000000000) (imul_nn (9593401189/10000000000) (2398359489/2500000000) pt123.2 hd3.1 (by norm_num)) (imul_px (-1562773/2000000000) (1562773/2000000000) pt123.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (196642611/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (8049653/50000000) := imul_nn (196642611/1250000000) (8049653/50000000) hp3 hc3 (by norm_num)
  have hi3 : (1348389871/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5425609741/10000000000) := imul_nn (1348389871/2500000000) (5425609741/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (2044818777/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8212936157/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (10426806281/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (419568007/400000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8164527/16777216) := rpow_mid 4 (by norm_num) rp82 rp83 h1 h2
  have hx4 : (1696201/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1703479/1048576) := imul_nn (1696201/1048576) (1703479/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (415/256) (3639/1048576) (by norm_num) hx4
  have hc4 : (-268711253/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-468098837/10000000000) := cos_encl2 _ (415/256) (isub (-268711253/5000000000) (-468098837/10000000000) (imul_py (-251381093/5000000000) (-502759157/10000000000) pt124.1 hd4.1 (by norm_num)) (imul_px (-216627/62500000) (216627/62500000) pt124.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (2496387143/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (998909831/1000000000) := sin_encl2 _ (415/256) (iadd (2496387143/2500000000) (998909831/1000000000) (imul_nn (9987293369/10000000000) (9987353513/10000000000) pt124.2 hd4.1 (by norm_num)) (imul_nx (-1744797/10000000000) (1744797/10000000000) pt124.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-130766647/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-14160437/625000000) := imul_px (-130766647/5000000000) (-14160437/625000000) hp4 hc4 (by norm_num)
  have hi4 : (4833158147/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4861132077/10000000000) := imul_nn (4833158147/10000000000) (4861132077/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (8048508461/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (8099652661/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3814991107/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3837583063/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3635409/8388608) := rpow_mid 5 (by norm_num) rp84 rp85 h1 h2
  have hx5 : (984883/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (988877/524288) := imul_nn (984883/524288) (988877/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3855/2048) (1997/524288) (by norm_num) hx5
  have hc5 : (-3101389781/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-3028854837/10000000000) := cos_encl2 _ (3855/2048) (isub (-3101389781/10000000000) (-3028854837/10000000000) (imul_py (-3065133427/10000000000) (-3065111191/10000000000) pt125.1 hd5.1 (by norm_num)) (imul_px (-18128177/5000000000) (18128177/5000000000) pt125.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (190138391/200000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9530338637/10000000000) := sin_encl2 _ (3855/2048) (iadd (190138391/200000000) (9530338637/10000000000) (imul_nn (1189824321/1250000000) (9518663619/10000000000) pt125.2 hd5.1 (by norm_num)) (imul_nx (-5837509/5000000000) (5837509/5000000000) pt125.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-1344063321/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-326100309/2500000000) := imul_px (-1344063321/10000000000) (-326100309/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (2047116531/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1032551493/2500000000) := imul_nn (2047116531/5000000000) (1032551493/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (14752953601/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (7447452043/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1935419749/1000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1217533639/625000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3306863/8388608) := rpow_mid 6 (by norm_num) rp86 rp87 h1 h2
  have hx6 : (2192907/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2202101/1048576) := imul_nn (2192907/1048576) (2202101/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1073/512) (4597/1048576) (by norm_num) hx6
  have hc6 : (-5049261731/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-994667433/2000000000) := cos_encl2 _ (1073/512) (isub (-5049261731/10000000000) (-994667433/2000000000) (imul_py (-626415441/1250000000) (-626409421/1250000000) pt126.1 hd6.1 (by norm_num)) (imul_px (-37938203/10000000000) (37938203/10000000000) pt126.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (8631653509/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4337838183/5000000000) := sin_encl2 _ (1073/512) (iadd (8631653509/10000000000) (4337838183/5000000000) (imul_nn (2163405839/2500000000) (8653706519/10000000000) pt126.2 hd6.1 (by norm_num)) (imul_nx (-21969847/10000000000) (21969847/10000000000) pt126.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-248807919/1250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-973428767/5000000000) := imul_px (-248807919/1250000000) (-973428767/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (3378938349/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3420027873/10000000000) := imul_nn (3378938349/10000000000) (3420027873/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (12762490249/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1618505819/1250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (22733135839/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22900566097/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6104713/16777216) := rpow_mid 7 (by norm_num) rp88 rp89 h1 h2
  have hx7 : (2381569/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2391295/1048576) := imul_nn (2381569/1048576) (2391295/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4661/2048) (4863/1048576) (by norm_num) hx7
  have hc7 : (-1629071531/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-6445578593/10000000000) := cos_encl2 _ (4661/2048) (isub (-1629071531/2500000000) (-6445578593/10000000000) (imul_py (-810120901/1250000000) (-6480897509/10000000000) pt127.1 hd7.1 (by norm_num)) (imul_px (-8829729/2500000000) (8829729/2500000000) pt127.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (1896360387/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (7645637249/10000000000) := sin_encl2 _ (4661/2048) (iadd (1896360387/2500000000) (7645637249/10000000000) (imul_nn (475968653/625000000) (7615580349/10000000000) pt127.2 hd7.1 (by norm_num)) (imul_nx (-300569/100000000) (300569/100000000) pt127.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-148192259/625000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-581896439/2500000000) := imul_px (-148192259/625000000) (-581896439/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (171200357/625000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2782012291/10000000000) := imul_nn (171200357/625000000) (2782012291/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (2078282821/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2655115199/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (25472341551/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (6420644597/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2847781/8388608) := rpow_mid 8 (by norm_num) rp90 rp91 h1 h2
  have hx8 : (636249/262144) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (638887/262144) := imul_nn (636249/262144) (638887/262144) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4981/2048) (1319/262144) (by norm_num) hx8
  have hc8 : (-3809945127/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1888559999/2500000000) := cos_encl2 _ (4981/2048) (isub (-3809945127/5000000000) (-1888559999/2500000000) (imul_py (-3793556573/5000000000) (-474188569/625000000) pt128.1 hd8.1 (by norm_num)) (imul_px (-8194277/2500000000) (8194277/2500000000) pt128.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3238006183/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (102381957/156250000) := sin_encl2 _ (4981/2048) (iadd (3238006183/5000000000) (102381957/156250000) (imul_nn (814273447/1250000000) (3257135019/5000000000) pt128.2 hd8.1 (by norm_num)) (imul_nx (-3817521/1000000000) (3817521/1000000000) pt128.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2586815201/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2543779333/10000000000) := imul_px (-2586815201/10000000000) (-2543779333/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (2180702019/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2224436889/10000000000) := imul_nn (2180702019/10000000000) (2224436889/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (975574863/1250000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (8076681463/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2765304357/1000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (27907015277/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5357489/16777216) := rpow_mid 9 (by norm_num) rp92 rp93 h1 h2
  have hx9 : (2689149/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2700163/1048576) := imul_nn (2689149/1048576) (2700163/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5263/2048) (5507/1048576) (by norm_num) hx9
  have hc9 : (-8437872551/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4190459287/5000000000) := cos_encl2 _ (5263/2048) (isub (-8437872551/10000000000) (-4190459287/5000000000) (imul_py (-8409453551/10000000000) (-4204668787/5000000000) pt129.1 hd9.1 (by norm_num)) (imul_px (-28419/10000000) (28419/10000000) pt129.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (1073392081/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (5455365991/10000000000) := sin_encl2 _ (5263/2048) (iadd (1073392081/2000000000) (5455365991/10000000000) (imul_nn (1352781471/2500000000) (10568751/19531250) pt129.2 hd9.1 (by norm_num)) (imul_nx (-44165479/10000000000) (44165479/10000000000) pt129.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-269447621/1000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2653414513/10000000000) := imul_px (-269447621/1000000000) (-2653414513/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (1699189713/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (871034363/5000000000) := imul_nn (1699189713/10000000000) (871034363/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (2555061347/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (108465339/200000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (29352233283/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (29649084003/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5026691/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (317007/1048576) := rpow_mid 10 (by norm_num) rp94 rp95 h1 h2
  have hx10 : (2817943/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2829417/1048576) := imul_nn (2817943/1048576) (2829417/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5515/2048) (5737/1048576) (by norm_num) hx10
  have hc10 : (-9033759399/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8986154621/10000000000) := cos_encl2 _ (5515/2048) (isub (-9033759399/10000000000) (-8986154621/10000000000) (imul_py (-4505012219/5000000000) (-4504944791/5000000000) pt130.1 hd10.1 (by norm_num)) (imul_px (-23734961/10000000000) (23734961/10000000000) pt130.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (428877927/1000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (175497441/400000000) := sin_encl2 _ (5515/2048) (iadd (428877927/1000000000) (175497441/400000000) (imul_nn (2169037591/5000000000) (4338140113/10000000000) pt130.2 hd10.1 (by norm_num)) (imul_nx (-6161989/1250000000) (6161989/1250000000) pt130.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2731099097/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2692378911/10000000000) := imul_px (-2731099097/10000000000) (-2692378911/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (10279831/80000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1326415951/10000000000) := imul_nn (10279831/80000000) (1326415951/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2379023597/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2730888039/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (15318606079/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (15487749977/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4782067/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4827075/16777216) := rpow_mid 11 (by norm_num) rp96 rp97 h1 h2
  have hx11 : (1467149/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1473267/524288) := imul_nn (1467149/524288) (1473267/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5743/2048) (3059/524288) (by norm_num) hx11
  have hc11 : (-4727760653/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-9416732433/10000000000) := cos_encl2 _ (5743/2048) (isub (-4727760653/5000000000) (-9416732433/10000000000) (imul_py (-4718103589/5000000000) (-9436046561/10000000000) pt131.1 hd11.1 (by norm_num)) (imul_px (-1207133/625000000) (1207133/625000000) pt131.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (3255173459/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (3365342407/10000000000) := sin_encl2 _ (5743/2048) (iadd (3255173459/10000000000) (3365342407/10000000000) (imul_nn (2586117/7812500) (1655143053/5000000000) pt131.2 hd11.1 (by norm_num)) (imul_nx (-55056301/10000000000) (55056301/10000000000) pt131.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-1360252813/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2684083307/10000000000) := imul_px (-1360252813/5000000000) (-2684083307/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (463916587/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (484131581/5000000000) := imul_nn (463916587/5000000000) (484131581/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (-341482029/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (11701183/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (7891261333/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (7985940779/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4569153/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4613725/16777216) := rpow_mid 12 (by norm_num) rp98 rp99 h1 h2
  have hx12 : (3041239/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (3053609/1048576) := imul_nn (3041239/1048576) (3053609/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (93/32) (6185/1048576) (by norm_num) hx12
  have hc12 : (-243452471/250000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-971042199/1000000000) := cos_encl2 _ (93/32) (isub (-243452471/250000000) (-971042199/1000000000) (imul_py (-4862172499/5000000000) (-1215521979/1250000000) pt132.1 hd12.1 (by norm_num)) (imul_px (-6876921/5000000000) (6876921/5000000000) pt132.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (284295337/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (2389120887/10000000000) := sin_encl2 _ (93/32) (iadd (284295337/1250000000) (2389120887/10000000000) (imul_nn (2331721509/10000000000) (1165881037/5000000000) pt132.2 hd12.1 (by norm_num)) (imul_nx (-57358813/10000000000) (57358813/10000000000) pt132.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-107118869/400000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-528912589/2000000000) := imul_px (-107118869/400000000) (-528912589/2000000000) hp12 hc12 (by norm_num)
  have hi12 : (619406171/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (328503453/5000000000) := imul_nn (619406171/10000000000) (328503453/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-1509726877/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-2597758213/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (32184451503/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (16300385011/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4381673/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (553225/2097152) := rpow_mid 13 (by norm_num) rp100 rp101 h1 h2
  have hx13 : (1569601/524288) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1576127/524288) := imul_nn (1569601/524288) (1576127/524288) hT hL13 (by norm_num)
  have hd13 := dtrig _ (3) (3263/524288) (by norm_num) hx13
  have hc13 : (-9908707823/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9890950377/10000000000) := cos_encl2 _ (3) (isub (-9908707823/10000000000) (-9890950377/10000000000) (imul_py (-9899924967/10000000000) (-9899733233/10000000000) pt133.1 hd13.1 (by norm_num)) (imul_px (-1097857/1250000000) (1097857/1250000000) pt133.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (1349558797/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (1472814033/10000000000) := sin_encl2 _ (3) (iadd (1349558797/10000000000) (1472814033/10000000000) (imul_nn (1411172749/10000000000) (1411200081/10000000000) pt133.2 hd13.1 (by norm_num)) (imul_nx (-481359/78125000) (481359/78125000) pt133.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-1306949827/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-645800087/2500000000) := imul_px (-1306949827/5000000000) (-645800087/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (44057707/1250000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (194262873/5000000000) := imul_nn (44057707/1250000000) (194262873/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-88021147/156250000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-5180958561/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (32536913159/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (4123661971/1250000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2107479/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4258639/16777216) := rpow_mid 14 (by norm_num) rp102 rp103 h1 h2
  have hx14 : (1614915/524288) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1621437/524288) := imul_nn (1614915/524288) (1621437/524288) hT hL14 (by norm_num)
  have hd14 := dtrig _ (6321/2048) (3261/524288) (by norm_num) hx14
  have hc14 : (-1997643301/2000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-4990582117/5000000000) := cos_encl2 _ (6321/2048) (isub (-1997643301/2000000000) (-4990582117/5000000000) (imul_py (-499239347/500000000) (-9984593799/10000000000) pt134.1 hd14.1 (by norm_num)) (imul_px (-685913/2000000000) (685913/2000000000) pt134.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (24463713/500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (613492959/10000000000) := sin_encl2 _ (6321/2048) (iadd (24463713/500000000) (613492959/10000000000) (imul_nn (137844569/2500000000) (551388943/10000000000) pt134.2 hd14.1 (by norm_num)) (imul_nx (-3881501/625000000) (3881501/625000000) pt134.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-2535355589/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-2507578613/10000000000) := imul_px (-2535355589/10000000000) (-2507578613/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (122920897/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (7786289/500000000) := imul_nn (122920897/10000000000) (7786289/500000000) hp14 hs14 (by norm_num)
  have hS14 : (-8168708997/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-3844268587/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (4082479257/1250000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (8286255387/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4065457/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (513587/2097152) := rpow_mid 15 (by norm_num) rp104 rp105 h1 h2
  have hx15 : (3314011/1048576) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (3327653/1048576) := imul_nn (3314011/1048576) (3327653/1048576) hT hL15 (by norm_num)
  have hd15 := dtrig _ (3243/1024) (6821/1048576) (by norm_num) hx15
  have hc15 : (-4999213279/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-9994910917/10000000000) := cos_encl2 _ (3243/1024) (isub (-4999213279/5000000000) (-9994910917/10000000000) (imul_py (-2499193623/2500000000) (-9996562983/10000000000) pt135.1 hd15.1 (by norm_num)) (imul_nx (-826033/5000000000) (826033/5000000000) pt135.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (-159498587/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-188933511/10000000000) := sin_encl2 _ (3243/1024) (iadd (-159498587/5000000000) (-188933511/10000000000) (imul_py (-25396803/1000000000) (-50792531/2000000000) pt135.2 hd15.1 (by norm_num)) (imul_nx (-8128643/1250000000) (8128643/1250000000) pt135.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-612147081/2500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-151373001/625000000) := imul_px (-612147081/2500000000) (-151373001/625000000) hp15 hc15 (by norm_num)
  have hi15 : (-2441299/312500000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-45782391/10000000000) := imul_px (-2441299/312500000) (-45782391/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (-10617297321/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-1011050519/1000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (4072714061/1250000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (33099239157/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (982603/4194304) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (124163/524288) := rpow_mid 16 (by norm_num) rp106 rp107 h1 h2
  have hx16 : (3393329/1048576) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3407055/1048576) := imul_nn (3393329/1048576) (3407055/1048576) hT hL16 (by norm_num)
  have hd16 := dtrig _ (6641/2048) (6863/1048576) (by norm_num) hx16
  have hc16 : (-1244444899/1250000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-4971068349/5000000000) := cos_encl2 _ (6641/2048) (isub (-1244444899/1250000000) (-4971068349/5000000000) (imul_py (-4974477247/5000000000) (-2487185349/2500000000) pt136.1 hd16.1 (by norm_num)) (imul_nx (-3302349/5000000000) (3302349/5000000000) pt136.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-537113659/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-235993139/2500000000) := sin_encl2 _ (6641/2048) (iadd (-537113659/5000000000) (-235993139/2500000000) (imul_py (-201822149/2000000000) (-1009089129/10000000000) pt136.2 hd16.1 (by norm_num)) (imul_nx (-65116573/10000000000) (65116573/10000000000) pt136.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-2357696717/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-582288107/2500000000) := imul_px (-2357696717/10000000000) (-582288107/2500000000) hp16 hc16 (by norm_num)
  have hi16 : (-318001/12500000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-1727697/78125000) := imul_px (-318001/12500000) (-1727697/78125000) hp16 hs16 (by norm_num)
  have hS16 : (-6487497019/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-6219828809/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (4040913961/1250000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (32878093941/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3807645/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3850025/16777216) := rpow_mid 17 (by norm_num) rp108 rp109 h1 h2
  have hx17 : (3467411/1048576) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (3481453/1048576) := imul_nn (3467411/1048576) (3481453/1048576) hT hL17 (by norm_num)
  have hd17 := dtrig _ (3393/1024) (7021/1048576) (by norm_num) hx17
  have hc17 : (-4932047633/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-9840969751/10000000000) := cos_encl2 _ (3393/1024) (isub (-4932047633/5000000000) (-9840969751/10000000000) (imul_py (-492632147/500000000) (-9852422077/10000000000) pt137.1 hd17.1 (by norm_num)) (imul_nx (-5726163/5000000000) (5726163/5000000000) pt137.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-888179403/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-822189423/5000000000) := sin_encl2 _ (3393/1024) (iadd (-888179403/5000000000) (-822189423/5000000000) (imul_py (-1710387997/10000000000) (-342069931/2000000000) pt137.2 hd17.1 (by norm_num)) (imul_nx (-65970809/10000000000) (65970809/10000000000) pt137.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-282950799/1250000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-34897513/156250000) := imul_px (-282950799/1250000000) (-34897513/156250000) hp17 hc17 (by norm_num)
  have hi17 : (-81527541/2000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-373197251/10000000000) := imul_px (-81527541/2000000000) (-373197251/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (-1523860043/1000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-293461969/200000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (31919673983/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3250489669/1000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (923853/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3737377/16777216) := rpow_mid 18 (by norm_num) rp110 rp111 h1 h2
  have hx18 : (3537463/1048576) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (3551689/1048576) := imul_nn (3537463/1048576) (3551689/1048576) hT hL18 (by norm_num)
  have hd18 := dtrig _ (6923/2048) (7113/1048576) (by norm_num) hx18
  have hc18 : (-9732320203/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9700008607/10000000000) := cos_encl2 _ (6923/2048) (isub (-9732320203/10000000000) (-9700008607/10000000000) (imul_py (-9716276181/10000000000) (-9716052629/10000000000) pt138.1 hd18.1 (by norm_num)) (imul_nx (-8022011/5000000000) (8022011/5000000000) pt138.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-1215534619/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-2299194383/10000000000) := sin_encl2 _ (6923/2048) (iadd (-1215534619/5000000000) (-2299194383/10000000000) (imul_py (-118257951/500000000) (-2365104601/10000000000) pt138.2 hd18.1 (by norm_num)) (imul_nx (-32955109/5000000000) (32955109/5000000000) pt138.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-542005147/2500000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-85462399/400000000) := imul_px (-542005147/2500000000) (-85462399/400000000) hp18 hc18 (by norm_num)
  have hi18 : (-541557209/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-253214553/5000000000) := imul_px (-541557209/10000000000) (-253214553/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (-8703310509/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-672386337/400000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (15689058387/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (62497007/19531250) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3592295/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (56779/262144) := rpow_mid 19 (by norm_num) rp112 rp113 h1 h2
  have hx19 : (1801827/524288) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (1809309/524288) := imul_nn (1801827/524288) (1809309/524288) hT hL19 (by norm_num)
  have hd19 := dtrig _ (7053/2048) (3741/524288) (by norm_num) hx19
  have hc19 : (-1913583361/2000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9525193403/10000000000) := cos_encl2 _ (7053/2048) (isub (-1913583361/2000000000) (-9525193403/10000000000) (imul_py (-9546676619/10000000000) (-9546433589/10000000000) pt139.1 hd19.1 (by norm_num)) (imul_nx (-10620093/5000000000) (10620093/5000000000) pt139.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-3044856671/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-581708469/2000000000) := sin_encl2 _ (7053/2048) (iadd (-3044856671/10000000000) (-581708469/2000000000) (imul_py (-1488368699/5000000000) (-1488330809/5000000000) pt139.2 hd19.1 (by norm_num)) (imul_nx (-68119273/10000000000) (68119273/10000000000) pt139.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-2072360033/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-2039510287/10000000000) := imul_px (-2072360033/10000000000) (-2039510287/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-329749903/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-15569243/250000000) := imul_px (-329749903/5000000000) (-15569243/250000000) hp19 hs19 (by norm_num)
  have hS19 : (-19478981051/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-2356146089/1250000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (3839827121/1250000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (3921962233/1250000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3497129/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1769149/8388608) := rpow_mid 20 (by norm_num) rp114 rp115 h1 h2
  have hx20 : (916511/262144) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (920289/262144) := imul_nn (916511/262144) (920289/262144) hT hL20 (by norm_num)
  have hd20 := dtrig _ (7175/2048) (1889/262144) (by norm_num) hx20
  have hc20 : (-1172253793/1250000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-1865354381/2000000000) := cos_encl2 _ (7175/2048) (isub (-1172253793/1250000000) (-1865354381/2000000000) (imul_py (-1870504507/2000000000) (-4676139857/5000000000) pt140.1 hd20.1 (by norm_num)) (imul_nx (-25507809/10000000000) (25507809/10000000000) pt140.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-721442691/2000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-3472333683/10000000000) := sin_encl2 _ (7175/2048) (iadd (-721442691/2000000000) (-3472333683/10000000000) (imul_py (-1769909761/5000000000) (-13827061/39062500) pt140.2 hd20.1 (by norm_num)) (imul_nx (-67393933/10000000000) (67393933/10000000000) pt140.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-1977817179/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-972060099/5000000000) := imul_px (-1977817179/10000000000) (-972060099/5000000000) hp20 hc20 (by norm_num)
  have hi20 : (-380378847/5000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-180947763/2500000000) := imul_px (-380378847/5000000000) (-180947763/2500000000) hp20 hs20 (by norm_num)
  have hS20 : (-2145679823/1000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-2079328891/1000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (14978929637/5000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (7662976703/2500000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (852237/4194304) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3449737/16777216) := rpow_mid 21 (by norm_num) rp116 rp117 h1 h2
  have hx21 : (1862949/524288) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1870555/524288) := imul_nn (1862949/524288) (1870555/524288) hT hL21 (by norm_num)
  have hd21 := dtrig _ (1823/512) (3803/524288) (by norm_num) hx21
  have hc21 : (-1145582113/1250000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-2276350033/2500000000) := cos_encl2 _ (1823/512) (isub (-1145582113/1250000000) (-2276350033/2500000000) (imul_py (-9135148681/10000000000) (-1826981671/2000000000) pt141.1 hd21.1 (by norm_num)) (imul_nx (-29508223/10000000000) (29508223/10000000000) pt141.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-4134316557/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-250105203/625000000) := sin_encl2 _ (1823/512) (iadd (-4134316557/10000000000) (-250105203/625000000) (imul_py (-2034026707/5000000000) (-4067946391/10000000000) pt141.2 hd21.1 (by norm_num)) (imul_nx (-66263143/10000000000) (66263143/10000000000) pt141.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-1884439947/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-462529593/2500000000) := imul_px (-1884439947/10000000000) (-462529593/2500000000) hp21 hc21 (by norm_num)
  have hi21 : (-212524903/2500000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-203274639/2500000000) := imul_px (-212524903/2500000000) (-203274639/2500000000) hp21 hs21 (by norm_num)
  have hS21 : (-23341238177/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-11321703641/5000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (14553879831/5000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (466231379/156250000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (1663471/8388608) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3367361/16777216) := rpow_mid 22 (by norm_num) rp118 rp119 h1 h2
  have hx22 : (3783079/1048576) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (3798617/1048576) := imul_nn (3783079/1048576) (3798617/1048576) hT hL22 (by norm_num)
  have hd22 := dtrig _ (1851/512) (7769/1048576) (by norm_num) hx22
  have hc22 : (-446646303/500000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-1773018313/2000000000) := cos_encl2 _ (1851/512) (isub (-446646303/500000000) (-1773018313/2000000000) (imul_py (-4449565471/5000000000) (-8898886683/10000000000) pt142.1 hd22.1 (by norm_num)) (imul_nx (-16897559/5000000000) (16897559/5000000000) pt142.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-4627235699/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-2247620737/5000000000) := sin_encl2 _ (1851/512) (iadd (-4627235699/10000000000) (-2247620737/5000000000) (imul_py (-912260237/2000000000) (-1140293997/2500000000) pt142.2 hd22.1 (by norm_num)) (imul_nx (-32967257/5000000000) (32967257/5000000000) pt142.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-448232693/2500000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-87897913/500000000) := imul_px (-448232693/2500000000) (-87897913/500000000) hp22 hc22 (by norm_num)
  have hi22 : (-464367063/5000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-891411761/10000000000) := imul_px (-464367063/5000000000) (-891411761/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-25134168949/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-12200682771/5000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (220148637/78125000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (5789479299/2000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3250425/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1645243/8388608) := rpow_mid 23 (by norm_num) rp120 rp121 h1 h2
  have hx23 : (119917/32768) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (120403/32768) := imul_nn (119917/32768) (120403/32768) hT hL23 (by norm_num)
  have hd23 := dtrig _ (3755/1024) (243/32768) (by norm_num) hx23
  have hc23 : (-8688430657/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-215345097/250000000) := cos_encl2 _ (3755/1024) (isub (-8688430657/10000000000) (-215345097/250000000) (imul_py (-865123621/1000000000) (-8650998327/10000000000) pt143.1 hd23.1 (by norm_num)) (imul_nx (-37194447/10000000000) (37194447/10000000000) pt143.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-5079742501/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-990258681/2000000000) := sin_encl2 _ (3755/1024) (iadd (-5079742501/10000000000) (-990258681/2000000000) (imul_py (-501558691/1000000000) (-1253862249/2500000000) pt143.2 hd23.1 (by norm_num)) (imul_nx (-64155591/10000000000) (64155591/10000000000) pt143.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-1704046693/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-834421023/5000000000) := imul_px (-1704046693/10000000000) (-834421023/5000000000) hp23 hc23 (by norm_num)
  have hi23 : (-996281003/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-9592657/100000000) := imul_px (-996281003/10000000000) (-9592657/100000000) hp23 hs23 (by norm_num)
  have hS23 : (-13419107821/5000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-6517551897/2500000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (27182744533/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (5597626159/2000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3178815/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (3218529/16777216) := rpow_mid 24 (by norm_num) rp154 rp155 h1 h2
  have hx24 : (3889495/1048576) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (3905193/1048576) := imul_nn (3889495/1048576) (3905193/1048576) hT hL24 (by norm_num)
  have hd24 := dtrig _ (1903/512) (7849/1048576) (by norm_num) hx24
  have hc24 : (-1686306641/2000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (-4174928083/5000000000) := cos_encl2 _ (1903/512) (isub (-1686306641/2000000000) (-4174928083/5000000000) (imul_py (-8390812223/10000000000) (-2097644287/2500000000) pt144.1 hd24.1 (by norm_num)) (imul_nx (-20360491/5000000000) (20360491/5000000000) pt144.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24 : (-687858763/1250000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (-672137587/1250000000) := sin_encl2 _ (1903/512) (iadd (-687858763/1250000000) (-672137587/1250000000) (imul_py (-1360015401/2500000000) (-1359977299/2500000000) pt144.2 hd24.1 (by norm_num)) (imul_nx (-125617/20000000) (125617/20000000) pt144.1 hd24.2 (by norm_num)) (by norm_num))
  have hr24 : (-1617499241/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (-1582065107/10000000000) := imul_px (-1617499241/10000000000) (-1582065107/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (-1055666627/10000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (-1018810769/10000000000) := imul_px (-1055666627/10000000000) (-1018810769/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (-28455714883/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (-5530454539/2000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (13063538953/5000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (13484660013/5000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have e1 := imul_nx (6589018103/5000000000) (13672081761/10000000000) hM hS24 (by norm_num)
  have e2 := imul_nn (30495198743/10000000000) (15802335953/5000000000) hT hI24 (by norm_num)
  have e3 := icmul (-4852497723/1250000000) (-4746195321/1250000000) (((24:ℕ)):ℝ) (by positivity) hr24 (by norm_num)
  have hPR : (970650633/2000000000) ≤ PRe 24 σ t ∧ PRe 24 σ t ≤ (7307191099/10000000000) := iadd (970650633/2000000000) (7307191099/10000000000) (iadd (43673234949/10000000000) (45276753667/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-33346540879/10000000000) (-8068846759/2500000000) hT hS24 (by norm_num)
  have f2 := imul_py (-6478957741/5000000000) (-3112796391/2500000000) hM hI24 (by norm_num)
  have f3 := icmul (-3166999881/1250000000) (-3056432307/1250000000) (((24:ℕ)):ℝ) (by positivity) hi24 (by norm_num)
  have hPI : (3556103141/10000000000) ≤ PIm 24 σ t ∧ PIm 24 σ t ≤ (3009263747/5000000000) := isub (3556103141/10000000000) (3009263747/5000000000) (isub (-4179071063/2000000000) (-9658735777/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (970650633/2000000000)^2 ≤ PRe 24 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3556103141/10000000000)^2 ≤ PIm 24 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 24 σ t (133/256) (67/128) (75/64) (3218529/16777216) (970650633/2000000000) (3556103141/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp24.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx4 (σ t : ℝ) (h1 : (67/128) ≤ σ) (h2 : σ ≤ (135/256)) (h3 : (93/80) ≤ t) (h4 : t ≤ (747/640)) : ZC σ t := by
  refine ⟨19, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (93/80) ≤ t ∧ t ≤ (747/640) := ⟨h3, h4⟩
  have hM : (-61/128) ≤ σ - 1 ∧ σ - 1 ≤ (-121/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5820275/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2918029/4194304) := rpow_mid 2 (by norm_num) rp156 rp157 h1 h2
  have hx2 : (844925/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (848771/1048576) := imul_nn (844925/1048576) (848771/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (827/1024) (1923/1048576) (by norm_num) hx2
  have hc2 : (6898958871/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3462737897/5000000000) := cos_encl2 _ (827/1024) (isub (6898958871/10000000000) (3462737897/5000000000) (imul_nn (21600661/31250000) (1382444629/2000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-13252649/10000000000) (13252649/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3606866577/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3619549089/5000000000) := sin_encl2 _ (827/1024) (iadd (3606866577/5000000000) (3619549089/5000000000) (imul_nn (7226409589/10000000000) (7226421743/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-2535287/2000000000) (2535287/2000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4786710481/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4818138887/10000000000) := imul_nn (4786710481/10000000000) (4818138887/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (5005110589/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2518164923/5000000000) := imul_nn (5005110589/10000000000) (2518164923/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (14786710481/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14818138887/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (5005110589/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2518164923/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (2349919/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4720053/8388608) := rpow_mid 3 (by norm_num) rp158 rp159 h1 h2
  have hx3 : (669587/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (672365/524288) := imul_nn (669587/524288) (672365/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2621/2048) (1389/524288) (by norm_num) hx3
  have hc3 : (568764209/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (144729471/500000000) := cos_encl2 _ (2621/2048) (isub (568764209/2000000000) (144729471/500000000) (imul_nn (2869200197/10000000000) (717302567/2500000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-1586197/625000000) (1586197/625000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9571907353/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9587143813/10000000000) := sin_encl2 _ (2621/2048) (iadd (9571907353/10000000000) (9587143813/10000000000) (imul_nn (9579508773/10000000000) (9579542393/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-380071/500000000) (380071/500000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (796645773/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (325742137/2000000000) := imul_nn (796645773/5000000000) (325742137/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (5362798441/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2697219069/5000000000) := imul_nn (5362798441/10000000000) (2697219069/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (16380002027/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (4111712393/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1036790903/1000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (651922999/625000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (4038287/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4060217/8388608) := rpow_mid 4 (by norm_num) rp160 rp161 h1 h2
  have hx4 : (1689703/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1696665/1048576) := imul_nn (1689703/1048576) (1696665/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3307/2048) (3481/1048576) (by norm_num) hx4
  have hc4 : (-472521543/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-203094213/5000000000) := cos_encl2 _ (3307/2048) (isub (-472521543/10000000000) (-203094213/5000000000) (imul_py (-109839049/2500000000) (-439353773/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-33165347/10000000000) (33165347/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (2497207511/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4995901097/5000000000) := sin_encl2 _ (3307/2048) (iadd (2497207511/2500000000) (4995901097/5000000000) (imul_nn (9990288593/10000000000) (1998068729/2000000000) pt6.2 hd4.1 (by norm_num)) (imul_nx (-1458549/10000000000) (1458549/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-228707791/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-97769823/5000000000) := imul_px (-228707791/10000000000) (-97769823/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (4808636011/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (193447519/400000000) := imul_nn (4808636011/10000000000) (193447519/400000000) hp4 hs4 (by norm_num)
  have hS4 : (4037823559/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (8125654963/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (15176545041/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (15266955959/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1794991/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7225251/16777216) := rpow_mid 5 (by norm_num) rp162 rp163 h1 h2
  have hx5 : (1961369/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1969767/1048576) := imul_nn (1961369/1048576) (1969767/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3839/2048) (4199/1048576) (by norm_num) hx5
  have hc5 : (-94652753/312500000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2952440091/10000000000) := cos_encl2 _ (3839/2048) (isub (-94652753/312500000) (-2952440091/10000000000) (imul_py (-747669021/2500000000) (-2990652103/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-9553003/2500000000) (9553003/2500000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2382566659/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9554295343/10000000000) := sin_encl2 _ (3839/2048) (iadd (2382566659/2500000000) (9554295343/10000000000) (imul_nn (4771121367/5000000000) (1908463849/2000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-5988049/5000000000) (5988049/5000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-1304416463/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-126352391/1000000000) := imul_px (-1304416463/10000000000) (-126352391/1000000000) hp5 hc5 (by norm_num)
  have hi5 : (101964133/250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2057319343/5000000000) := imul_nn (101964133/250000000) (2057319343/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (14846877773/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (468368313/312500000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (19255110361/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (3876318929/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3260893/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6567597/16777216) := rpow_mid 6 (by norm_num) rp164 rp165 h1 h2
  have hx6 : (545917/262144) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (548227/262144) := imul_nn (545917/262144) (548227/262144) hT hL6 (by norm_num)
  have hd6 := dtrig _ (2137/1024) (1155/262144) (by norm_num) hx6
  have hc6 : (-1243348397/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4896704479/10000000000) := cos_encl2 _ (2137/1024) (isub (-1243348397/2500000000) (-4896704479/10000000000) (imul_py (-987014597/2000000000) (-2467512541/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-38320603/10000000000) (38320603/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (8675588319/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (217979009/250000000) := sin_encl2 _ (2137/1024) (iadd (8675588319/10000000000) (217979009/250000000) (imul_nn (8697332129/10000000000) (173948331/200000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-2174381/1000000000) (2174381/1000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-389376221/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1903489751/10000000000) := imul_px (-389376221/2000000000) (-1903489751/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (3372450497/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3413196291/10000000000) := imul_nn (3372450497/10000000000) (3413196291/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (3224999167/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2616859253/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (11313780429/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (2849348867/1250000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6012603/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6058485/16777216) := rpow_mid 7 (by norm_num) rp166 rp167 h1 h2
  have hx7 : (1185919/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1190785/524288) := imul_nn (1185919/524288) (1190785/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2321/1024) (2433/524288) (by norm_num) hx7
  have hc7 : (-3222827581/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-6374349741/10000000000) := cos_encl2 _ (2321/1024) (isub (-3222827581/5000000000) (-6374349741/10000000000) (imul_py (-3205018481/5000000000) (-6409967941/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-178091/50000000) (178091/50000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (3822774493/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (3852562101/5000000000) := sin_encl2 _ (2321/1024) (iadd (3822774493/5000000000) (3852562101/5000000000) (imul_nn (7675295271/10000000000) (7675377917/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-5949257/2000000000) (5949257/2000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-72737979/312500000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1142216753/5000000000) := imul_px (-72737979/312500000) (-1142216753/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (85625147/312500000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2782427037/10000000000) := imul_nn (85625147/312500000) (2782427037/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (528619067/500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (10799862759/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (12683782781/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (25577217973/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5603777/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2824743/8388608) := rpow_mid 8 (by norm_num) rp168 rp169 h1 h2
  have hx8 : (316847/131072) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (318161/131072) := imul_nn (316847/131072) (318161/131072) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4961/2048) (657/131072) (by norm_num) hx8
  have hc8 : (-7556159147/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7490019261/10000000000) := cos_encl2 _ (4961/2048) (isub (-7556159147/10000000000) (-7490019261/10000000000) (imul_py (-376156823/500000000) (-1880760487/2500000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-33022687/10000000000) (33022687/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (6550258561/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (3312880477/5000000000) := sin_encl2 _ (4961/2048) (iadd (6550258561/10000000000) (3312880477/5000000000) (imul_nn (52703747/80000000) (329402557/500000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-18854907/5000000000) (18854907/5000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2544427831/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2501749853/10000000000) := imul_px (-2544427831/10000000000) (-2501749853/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (136741207/625000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (69722801/312500000) := imul_nn (136741207/625000000) (69722801/312500000) hp8 hs8 (by norm_num)
  have hS8 : (8027953509/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (4149056453/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (13777712437/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (5561669521/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5266303/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5311703/16777216) := rpow_mid 9 (by norm_num) rp170 rp171 h1 h2
  have hx9 : (2678349/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2689459/1048576) := imul_nn (2678349/1048576) (2689459/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (2621/1024) (5555/1048576) (by norm_num) hx9
  have hc9 : (-1676529699/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-416214363/500000000) := cos_encl2 _ (2621/1024) (isub (-1676529699/2000000000) (-416214363/500000000) (imul_py (-8353526489/10000000000) (-4176704633/5000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-14561003/5000000000) (14561003/5000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (2726406493/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (5541398429/10000000000) := sin_encl2 _ (2621/1024) (iadd (2726406493/5000000000) (5541398429/10000000000) (imul_nn (5497067137/10000000000) (2748572139/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-44254151/10000000000) (44254151/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-663491177/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2612961469/10000000000) := imul_px (-663491177/2500000000) (-2612961469/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (1711616837/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1754418771/10000000000) := imul_nn (1711616837/10000000000) (1754418771/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (5373988801/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (5685151437/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (29267041711/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (3695345797/1250000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4981681/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (628337/2097152) := rpow_mid 10 (by norm_num) rp172 rp173 h1 h2
  have hx10 : (2806733/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2818099/1048576) := imul_nn (2806733/1048576) (2818099/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5493/2048) (5683/1048576) (by norm_num) hx10
  have hc10 : (-8986939119/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-4469368993/5000000000) := cos_encl2 _ (5493/2048) (isub (-8986939119/10000000000) (-4469368993/5000000000) (imul_py (-8962904371/10000000000) (-4481386367/5000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-6008687/2500000000) (6008687/2500000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (4386033663/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (4483251859/10000000000) := sin_encl2 _ (5493/2048) (iadd (4386033663/10000000000) (4483251859/10000000000) (imul_nn (886922039/2000000000) (4434675327/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-12144133/2500000000) (12144133/2500000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2692616637/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-1327095663/5000000000) := imul_px (-2692616637/10000000000) (-1327095663/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (1302350793/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (335811737/2500000000) := imul_nn (1302350793/10000000000) (335811737/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (670343041/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3030960111/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (3821174063/1250000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (7726503331/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1184371/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (597759/2097152) := rpow_mid 11 (by norm_num) rp174 rp175 h1 h2
  have hx11 : (730633/262144) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (733687/262144) := imul_nn (730633/262144) (733687/262144) hT hL11 (by norm_num)
  have hd11 := dtrig _ (715/256) (1527/262144) (by norm_num) hx11
  have hc11 : (-1883667093/2000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-234459469/250000000) := cos_encl2 _ (715/256) (isub (-1883667093/2000000000) (-234459469/250000000) (imul_py (-4699218419/5000000000) (-9398277387/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-19898627/10000000000) (19898627/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (13129859/39062500) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (694158891/2000000000) := sin_encl2 _ (715/256) (iadd (13129859/39062500) (694158891/2000000000) (imul_nn (3415990201/10000000000) (1708024079/5000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-54746297/10000000000) (54746297/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2684543033/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1324114779/5000000000) := imul_px (-2684543033/10000000000) (-1324114779/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (949134779/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (247323349/2500000000) := imul_nn (949134779/10000000000) (247323349/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (-3170869/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (382730553/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (31518527283/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (199345667/62500000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4525017/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2284579/8388608) := rpow_mid 12 (by norm_num) rp176 rp177 h1 h2
  have hx12 : (3029025/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (3041247/1048576) := imul_nn (3029025/1048576) (3041247/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (741/256) (6111/1048576) (by norm_num) hx12
  have hc12 : (-4855302523/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9681935441/10000000000) := cos_encl2 _ (741/256) (isub (-4855302523/5000000000) (-9681935441/10000000000) (imul_py (-9696352577/10000000000) (-969618791/1000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-14252469/10000000000) (14252469/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (2389005583/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (156379121/625000000) := sin_encl2 _ (741/256) (iadd (2389005583/10000000000) (156379121/625000000) (imul_nn (2445514993/10000000000) (1222778263/5000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-5650941/1000000000) (5650941/1000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-1322307847/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-261133447/1000000000) := imul_px (-1322307847/5000000000) (-261133447/1000000000) hp12 hc12 (by norm_num)
  have hi12 : (644343547/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (681420243/10000000000) := imul_nn (644343547/10000000000) (681420243/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-2647786563/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-2228603917/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3216287083/1000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (32576726963/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (2168995/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2190839/8388608) := rpow_mid 13 (by norm_num) rp178 rp179 h1 h2
  have hx13 : (3126595/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3139261/1048576) := imul_nn (3126595/1048576) (3139261/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (6119/2048) (6333/1048576) (by norm_num) hx13
  have hc13 : (-9891213577/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1974505733/2000000000) := cos_encl2 _ (6119/2048) (isub (-9891213577/10000000000) (-1974505733/2000000000) (imul_py (-4940980619/5000000000) (-2470445251/2500000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-9252339/10000000000) (9252339/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (368057351/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (795811959/5000000000) := sin_encl2 _ (6119/2048) (iadd (368057351/2500000000) (795811959/5000000000) (imul_nn (153191269/1000000000) (191492579/1250000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-29841643/5000000000) (29841643/5000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-645818009/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1276341993/5000000000) := imul_px (-645818009/2500000000) (-1276341993/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (380666043/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (41568181/1000000000) := imul_nn (380666043/10000000000) (41568181/1000000000) hp13 hs13 (by norm_num)
  have hS13 : (-5231058599/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-4781287903/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (32543536873/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (32992408773/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2085865/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4214963/16777216) := rpow_mid 14 (by norm_num) rp180 rp181 h1 h2
  have hx14 : (1608465/524288) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1615087/524288) := imul_nn (1608465/524288) (1615087/524288) hT hL14 (by norm_num)
  have hd14 := dtrig _ (787/256) (3311/524288) (by norm_num) hx14
  have hc14 : (-998156397/1000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-997286181/1000000000) := cos_encl2 _ (787/256) (isub (-998156397/1000000000) (-997286181/1000000000) (imul_py (-997731237/1000000000) (-997711341/1000000000) pt36.1 hd14.1 (by norm_num)) (imul_px (-10629/25000000) (10629/25000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (610206979/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (736238477/10000000000) := sin_encl2 _ (787/256) (iadd (610206979/10000000000) (736238477/10000000000) (imul_nn (134643203/2000000000) (673229441/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-15752259/2500000000) (15752259/2500000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-501536403/2000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-1239898407/5000000000) := imul_px (-501536403/2000000000) (-1239898407/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (151730701/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (184966203/10000000000) := imul_nn (151730701/10000000000) (184966203/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-3869370307/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-7261084717/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (16347633787/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (129599121/39062500) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (2011339/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2032731/8388608) := rpow_mid 15 (by norm_num) rp182 rp183 h1 h2
  have hx15 : (1650349/524288) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1657171/524288) := imul_nn (1650349/524288) (1657171/524288) hT hL15 (by norm_num)
  have hd15 := dtrig _ (1615/512) (3411/524288) (by norm_num) hx15
  have hc15 : (-625001221/625000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-2499538723/2500000000) := cos_encl2 _ (1615/512) (isub (-625001221/625000000) (-2499538723/2500000000) (imul_py (-399967721/400000000) (-9998981403/10000000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-826511/10000000000) (826511/10000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (-192093209/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-12396339/2000000000) := sin_encl2 _ (1615/512) (iadd (-192093209/10000000000) (-12396339/2000000000) (imul_py (-127038797/10000000000) (-127036107/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_nx (-16263603/2500000000) (16263603/2500000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-1211604459/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-239726053/1000000000) := imul_px (-1211604459/5000000000) (-239726053/1000000000) hp15 hc15 (by norm_num)
  have hi15 : (-46548107/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-14861369/10000000000) := imul_px (-46548107/10000000000) (-14861369/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (-2540487383/2500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-9658345247/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (32648719467/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (33162513607/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (1944037/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3930417/16777216) := rpow_mid 16 (by norm_num) rp184 rp185 h1 h2
  have hx16 : (1689703/524288) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (1696665/524288) := imul_nn (1689703/524288) (1696665/524288) hT hL16 (by norm_num)
  have hd16 := dtrig _ (3307/1024) (3481/524288) (by norm_num) hx16
  have hc16 : (-2491805447/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-4977672551/5000000000) := cos_encl2 _ (3307/1024) (isub (-2491805447/2500000000) (-4977672551/5000000000) (imul_py (-9961393227/10000000000) (-9961173663/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_nx (-5828561/10000000000) (5828561/10000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-944002353/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-12682907/156250000) := sin_encl2 _ (3307/1024) (iadd (-944002353/10000000000) (-12682907/156250000) (imul_py (-219465969/2500000000) (-35113781/400000000) pt42.2 hd16.1 (by norm_num)) (imul_nx (-66138477/10000000000) (66138477/10000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-2335032103/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-461424809/2000000000) := imul_px (-2335032103/10000000000) (-461424809/2000000000) hp16 hc16 (by norm_num)
  have hi16 : (-221152479/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-9405533/500000000) := imul_px (-221152479/10000000000) (-9405533/500000000) hp16 hs16 (by norm_num)
  have hS16 : (-2499396327/2000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-2991367323/2500000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (8106891747/2500000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (32974402947/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (1882869/8388608) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1903825/8388608) := rpow_mid 17 (by norm_num) rp186 rp187 h1 h2
  have hx17 : (107925/32768) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (108363/32768) := imul_nn (107925/32768) (108363/32768) hT hL17 (by norm_num)
  have hd17 := dtrig _ (6759/2048) (219/32768) (by norm_num) hx17
  have hc17 : (-9884897161/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-1232944071/1250000000) := cos_encl2 _ (6759/2048) (isub (-9884897161/10000000000) (-1232944071/1250000000) (imul_py (-987433513/1000000000) (-9874114599/10000000000) pt45.1 hd17.1 (by norm_num)) (imul_nx (-10562031/10000000000) (10562031/10000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-329268703/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-1514320951/10000000000) := sin_encl2 _ (6759/2048) (iadd (-329268703/2000000000) (-1514320951/10000000000) (imul_py (-1580349881/10000000000) (-316062917/2000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-32996817/5000000000) (32996817/5000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-2243413251/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-34592631/156250000) := imul_px (-2243413251/10000000000) (-34592631/156250000) hp17 hc17 (by norm_num)
  have hi17 : (-37364363/1000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-339897629/10000000000) := imul_px (-37364363/1000000000) (-339897629/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (-7370197443/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-3544849419/2500000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (16026961679/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (16317252659/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (913481/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3695417/16777216) := rpow_mid 18 (by norm_num) rp188 rp189 h1 h2
  have hx18 : (3522997/1048576) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (3537483/1048576) := imul_nn (3522997/1048576) (3537483/1048576) hT hL18 (by norm_num)
  have hd18 := dtrig _ (6895/2048) (7243/1048576) (by norm_num) hx18
  have hc18 : (-9763121427/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9732052549/10000000000) := cos_encl2 _ (6895/2048) (isub (-9763121427/10000000000) (-9732052549/10000000000) (imul_py (-4873851631/5000000000) (-4873735357/5000000000) pt48.1 hd18.1 (by norm_num)) (imul_nx (-3083633/2000000000) (3083633/2000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-2299434301/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-2164717247/10000000000) := sin_encl2 _ (6895/2048) (iadd (-2299434301/10000000000) (-2164717247/10000000000) (imul_py (-174383/781250) (-558012287/2500000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-67331901/10000000000) (67331901/10000000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-43009287/200000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-2119551919/10000000000) := imul_px (-43009287/200000000) (-2119551919/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (-253241319/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-58931949/1250000000) := imul_px (-253241319/5000000000) (-58931949/1250000000) hp18 hs18 (by norm_num)
  have hS18 : (-4222714809/2500000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-3259789919/2000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (394343009/125000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (16081524863/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1775607/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (898075/4194304) := rpow_mid 19 (by norm_num) rp190 rp191 h1 h2
  have hx19 : (3588921/1048576) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (3603655/1048576) := imul_nn (3588921/1048576) (3603655/1048576) hT hL19 (by norm_num)
  have hd19 := dtrig _ (439/128) (7367/1048576) (by norm_num) hx19
  have hc19 : (-2401957773/2500000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-74747427/78125000) := cos_encl2 _ (439/128) (isub (-2401957773/2500000000) (-74747427/78125000) (imul_py (-9587869191/10000000000) (-9587632557/10000000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-19961901/10000000000) (19961901/10000000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-363577841/1250000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2773829259/10000000000) := sin_encl2 _ (439/128) (iadd (-363577841/1250000000) (-2773829259/10000000000) (imul_py (-2774669/9765625) (-2841190931/10000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-8420209/1250000000) (8420209/1250000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-82288293/400000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-405035567/2000000000) := imul_px (-82288293/400000000) (-405035567/2000000000) hp19 hc19 (by norm_num)
  have hi19 : (-622787799/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-293566623/5000000000) := imul_px (-622787799/10000000000) (-293566623/5000000000) hp19 hs19 (by norm_num)
  have hS19 : (-18948066561/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-1832412743/1000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (30924652921/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (98674739/31250000) := SI_step 18 hI18 hi19 (by norm_num)
  have e1 := imul_nx (1732202671/2000000000) (9029937971/10000000000) hM hS19 (by norm_num)
  have e2 := imul_nn (1797495451/500000000) (36855015017/10000000000) hT hI19 (by norm_num)
  have e3 := icmul (-1563477567/400000000) (-7695675773/2000000000) (((19:ℕ)):ℝ) (by positivity) hr19 (by norm_num)
  have hPR : (6904979/12500000) ≤ PRe 19 σ t ∧ PRe 19 σ t ≤ (7406574123/10000000000) := iadd (6904979/12500000) (7406574123/10000000000) (iadd (356887379/80000000) (11471238247/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-552898661/250000000) (-21301798137/10000000000) hT hS19 (by norm_num)
  have f2 := imul_py (-7523948849/5000000000) (-7308365241/5000000000) hM hI19 (by norm_num)
  have f3 := icmul (-11832968181/10000000000) (-5577765837/5000000000) (((19:ℕ)):ℝ) (by positivity) hi19 (by norm_num)
  have hPI : (914078929/2500000000) ≤ PIm 19 σ t ∧ PIm 19 σ t ≤ (2789533871/5000000000) := isub (914078929/2500000000) (2789533871/5000000000) (isub (-3749607979/5000000000) (-6253900439/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6904979/12500000)^2 ≤ PRe 19 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (914078929/2500000000)^2 ≤ PIm 19 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 19 σ t (67/128) (135/256) (747/640) (898075/4194304) (6904979/12500000) (914078929/2500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp19.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx5 (σ t : ℝ) (h1 : (135/256) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (93/80) ≤ t) (h4 : t ≤ (747/640)) : ZC σ t := by
  refine ⟨16, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (93/80) ≤ t ∧ t ≤ (747/640) := ⟨h3, h4⟩
  have hM : (-121/256) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11640555/16777216) := rpow_mid 2 (by norm_num) rp192 rp193 h1 h2
  have hx2 : (844925/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (848771/1048576) := imul_nn (844925/1048576) (848771/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (827/1024) (1923/1048576) (by norm_num) hx2
  have hc2 : (6898958871/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3462737897/5000000000) := cos_encl2 _ (827/1024) (isub (6898958871/10000000000) (3462737897/5000000000) (imul_nn (21600661/31250000) (1382444629/2000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-13252649/10000000000) (13252649/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3606866577/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3619549089/5000000000) := sin_encl2 _ (827/1024) (iadd (3606866577/5000000000) (3619549089/5000000000) (imul_nn (7226409589/10000000000) (7226421743/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-2535287/2000000000) (2535287/2000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4773767647/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2402555403/5000000000) := imul_nn (4773767647/10000000000) (2402555403/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (249578861/500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (627838973/1250000000) := imul_nn (249578861/500000000) (627838973/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (14773767647/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7402555403/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (249578861/500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (627838973/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9399681/16777216) := rpow_mid 3 (by norm_num) rp194 rp195 h1 h2
  have hx3 : (669587/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (672365/524288) := imul_nn (669587/524288) (672365/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2621/2048) (1389/524288) (by norm_num) hx3
  have hc3 : (568764209/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (144729471/500000000) := cos_encl2 _ (2621/2048) (isub (568764209/2000000000) (144729471/500000000) (imul_nn (2869200197/10000000000) (717302567/2500000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-1586197/625000000) (1586197/625000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9571907353/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9587143813/10000000000) := sin_encl2 _ (2621/2048) (iadd (9571907353/10000000000) (9587143813/10000000000) (imul_nn (9579508773/10000000000) (9579542393/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-380071/500000000) (380071/500000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1586468633/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (40543403/250000000) := imul_nn (1586468633/10000000000) (40543403/250000000) hp3 hc3 (by norm_num)
  have hi3 : (2669916731/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1074267549/2000000000) := imul_nn (2669916731/5000000000) (1074267549/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (409005907/250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8213423463/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (5165705341/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10394049529/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8076579/16777216) := rpow_mid 4 (by norm_num) rp196 rp197 h1 h2
  have hx4 : (1689703/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1696665/1048576) := imul_nn (1689703/1048576) (1696665/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3307/2048) (3481/1048576) (by norm_num) hx4
  have hc4 : (-472521543/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-203094213/5000000000) := cos_encl2 _ (3307/2048) (isub (-472521543/10000000000) (-203094213/5000000000) (imul_py (-109839049/2500000000) (-439353773/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-33165347/10000000000) (33165347/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (2497207511/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4995901097/5000000000) := sin_encl2 _ (3307/2048) (iadd (2497207511/2500000000) (4995901097/5000000000) (imul_nn (9990288593/10000000000) (1998068729/2000000000) pt6.2 hd4.1 (by norm_num)) (imul_nx (-1458549/10000000000) (1458549/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-113736319/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-194483623/10000000000) := imul_px (-113736319/5000000000) (-194483623/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4782666697/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2405034893/5000000000) := imul_nn (4782666697/10000000000) (2405034893/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (8066381821/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (16232363303/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (15114077379/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3040823863/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7179969/16777216) := rpow_mid 5 (by norm_num) rp198 rp199 h1 h2
  have hx5 : (1961369/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1969767/1048576) := imul_nn (1961369/1048576) (1969767/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3839/2048) (4199/1048576) (by norm_num) hx5
  have hc5 : (-94652753/312500000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2952440091/10000000000) := cos_encl2 _ (3839/2048) (isub (-94652753/312500000) (-2952440091/10000000000) (imul_py (-747669021/2500000000) (-2990652103/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-9553003/2500000000) (9553003/2500000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2382566659/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9554295343/10000000000) := sin_encl2 _ (3839/2048) (iadd (2382566659/2500000000) (9554295343/10000000000) (imul_nn (4771121367/5000000000) (1908463849/2000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-5988049/5000000000) (5988049/5000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-1296241441/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3139013/25000000) := imul_px (-1296241441/10000000000) (-3139013/25000000) hp5 hc5 (by norm_num)
  have hi5 : (4053004289/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (163554059/400000000) := imul_nn (4053004289/10000000000) (163554059/400000000) hp5 hs5 (by norm_num)
  have hS5 : (14836522201/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (14976758103/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (4791770417/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1929297079/1000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6521791/16777216) := rpow_mid 6 (by norm_num) rp200 rp201 h1 h2
  have hx6 : (545917/262144) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (548227/262144) := imul_nn (545917/262144) (548227/262144) hT hL6 (by norm_num)
  have hd6 := dtrig _ (2137/1024) (1155/262144) (by norm_num) hx6
  have hc6 : (-1243348397/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4896704479/10000000000) := cos_encl2 _ (2137/1024) (isub (-1243348397/2500000000) (-4896704479/10000000000) (imul_py (-987014597/2000000000) (-2467512541/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-38320603/10000000000) (38320603/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (8675588319/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (217979009/250000000) := sin_encl2 _ (2137/1024) (iadd (8675588319/10000000000) (217979009/250000000) (imul_nn (8697332129/10000000000) (173948331/200000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-2174381/1000000000) (2174381/1000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-386660499/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1890213627/10000000000) := imul_px (-386660499/2000000000) (-1890213627/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (133957157/400000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3389390801/10000000000) := imul_nn (133957157/400000000) (3389390801/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (6451609853/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3271636119/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (22516010593/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22682361591/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (93947/262144) := rpow_mid 7 (by norm_num) rp202 rp203 h1 h2
  have hx7 : (1185919/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1190785/524288) := imul_nn (1185919/524288) (1190785/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2321/1024) (2433/524288) (by norm_num) hx7
  have hc7 : (-3222827581/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-6374349741/10000000000) := cos_encl2 _ (2321/1024) (isub (-3222827581/5000000000) (-6374349741/10000000000) (imul_py (-3205018481/5000000000) (-6409967941/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-178091/50000000) (178091/50000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (3822774493/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (3852562101/5000000000) := sin_encl2 _ (2321/1024) (iadd (3822774493/5000000000) (3852562101/5000000000) (imul_nn (7675295271/10000000000) (7675377917/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-5949257/2000000000) (5949257/2000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1154994899/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-2267134799/10000000000) := imul_px (-1154994899/5000000000) (-2267134799/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2719256217/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (345169689/1250000000) := imul_nn (2719256217/10000000000) (345169689/1250000000) hp7 hs7 (by norm_num)
  have hS7 : (2648307477/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (10819409677/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2523526681/1000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (25443719103/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2801891/8388608) := rpow_mid 8 (by norm_num) rp204 rp205 h1 h2
  have hx8 : (316847/131072) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (318161/131072) := imul_nn (316847/131072) (318161/131072) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4961/2048) (657/131072) (by norm_num) hx8
  have hc8 : (-7556159147/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7490019261/10000000000) := cos_encl2 _ (4961/2048) (isub (-7556159147/10000000000) (-7490019261/10000000000) (imul_py (-376156823/500000000) (-1880760487/2500000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-33022687/10000000000) (33022687/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (6550258561/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (3312880477/5000000000) := sin_encl2 _ (4961/2048) (iadd (6550258561/10000000000) (3312880477/5000000000) (imul_nn (52703747/80000000) (329402557/500000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-18854907/5000000000) (18854907/5000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-630960891/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-496302189/2000000000) := imul_px (-630960891/2500000000) (-496302189/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (2170159747/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (276634991/1250000000) := imul_nn (2170159747/10000000000) (276634991/1250000000) hp8 hs8 (by norm_num)
  have hS8 : (1008673293/1250000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (2084474683/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (27405426557/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (27656799031/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (1316577/4194304) := rpow_mid 9 (by norm_num) rp206 rp207 h1 h2
  have hx9 : (2678349/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2689459/1048576) := imul_nn (2678349/1048576) (2689459/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (2621/1024) (5555/1048576) (by norm_num) hx9
  have hc9 : (-1676529699/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-416214363/500000000) := cos_encl2 _ (2621/1024) (isub (-1676529699/2000000000) (-416214363/500000000) (imul_py (-8353526489/10000000000) (-4176704633/5000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-14561003/5000000000) (14561003/5000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (2726406493/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (5541398429/10000000000) := sin_encl2 _ (2621/1024) (iadd (2726406493/5000000000) (5541398429/10000000000) (imul_nn (5497067137/10000000000) (2748572139/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-44254151/10000000000) (44254151/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2631283333/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2590630517/10000000000) := imul_px (-2631283333/10000000000) (-2590630517/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (1696988977/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (434856279/2500000000) := imul_nn (1696988977/10000000000) (434856279/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (5438103011/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1149453643/2000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (14551207767/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (29396224147/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2490843/8388608) := rpow_mid 10 (by norm_num) rp208 rp209 h1 h2
  have hx10 : (2806733/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2818099/1048576) := imul_nn (2806733/1048576) (2818099/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5493/2048) (5683/1048576) (by norm_num) hx10
  have hc10 : (-8986939119/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-4469368993/5000000000) := cos_encl2 _ (5493/2048) (isub (-8986939119/10000000000) (-4469368993/5000000000) (imul_py (-8962904371/10000000000) (-4481386367/5000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-6008687/2500000000) (6008687/2500000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (4386033663/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (4483251859/10000000000) := sin_encl2 _ (5493/2048) (iadd (4386033663/10000000000) (4483251859/10000000000) (imul_nn (886922039/2000000000) (4434675327/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-12144133/2500000000) (12144133/2500000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-41695413/156250000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2630425149/10000000000) := imul_px (-41695413/156250000) (-2630425149/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (51627571/400000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (665609629/5000000000) := imul_nn (51627571/400000000) (665609629/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (2769596579/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1558421533/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (30393104809/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (6145488681/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4737489/16777216) := rpow_mid 11 (by norm_num) rp210 rp211 h1 h2
  have hx11 : (730633/262144) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (733687/262144) := imul_nn (730633/262144) (733687/262144) hT hL11 (by norm_num)
  have hd11 := dtrig _ (715/256) (1527/262144) (by norm_num) hx11
  have hc11 : (-1883667093/2000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-234459469/250000000) := cos_encl2 _ (715/256) (isub (-1883667093/2000000000) (-234459469/250000000) (imul_py (-4699218419/5000000000) (-9398277387/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-19898627/10000000000) (19898627/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (13129859/39062500) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (694158891/2000000000) := sin_encl2 _ (715/256) (iadd (13129859/39062500) (694158891/2000000000) (imul_nn (3415990201/10000000000) (1708024079/5000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-54746297/10000000000) (54746297/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2659515183/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-262353987/1000000000) := imul_px (-2659515183/10000000000) (-262353987/1000000000) hp11 hc11 (by norm_num)
  have hi11 : (235071477/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (980070267/10000000000) := imul_nn (235071477/2500000000) (980070267/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (27520349/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (123325799/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (31333390717/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3963439209/1250000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2262511/8388608) := rpow_mid 12 (by norm_num) rp212 rp213 h1 h2
  have hx12 : (3029025/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (3041247/1048576) := imul_nn (3029025/1048576) (3041247/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (741/256) (6111/1048576) (by norm_num) hx12
  have hc12 : (-4855302523/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9681935441/10000000000) := cos_encl2 _ (741/256) (isub (-4855302523/5000000000) (-9681935441/10000000000) (imul_py (-9696352577/10000000000) (-969618791/1000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-14252469/10000000000) (14252469/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (2389005583/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (156379121/625000000) := sin_encl2 _ (741/256) (iadd (2389005583/10000000000) (156379121/625000000) (imul_nn (2445514993/10000000000) (1222778263/5000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-5650941/1000000000) (5650941/1000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2619069903/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2586109363/10000000000) := imul_px (-2619069903/10000000000) (-2586109363/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (638119283/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (674838031/10000000000) := imul_nn (638119283/10000000000) (674838031/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-2508988507/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-2092806167/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3197151/1000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (32382351703/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4337995/16777216) := rpow_mid 13 (by norm_num) rp214 rp215 h1 h2
  have hx13 : (3126595/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3139261/1048576) := imul_nn (3126595/1048576) (3139261/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (6119/2048) (6333/1048576) (by norm_num) hx13
  have hc13 : (-9891213577/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1974505733/2000000000) := cos_encl2 _ (6119/2048) (isub (-9891213577/10000000000) (-1974505733/2000000000) (imul_py (-4940980619/5000000000) (-2470445251/2500000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-9252339/10000000000) (9252339/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (368057351/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (795811959/5000000000) := sin_encl2 _ (6119/2048) (iadd (368057351/2500000000) (795811959/5000000000) (imul_nn (153191269/1000000000) (191492579/1250000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-29841643/5000000000) (29841643/5000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2557518187/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-126361797/500000000) := imul_px (-2557518187/10000000000) (-126361797/500000000) hp13 hc13 (by norm_num)
  have hi13 : (94217783/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (411537683/10000000000) := imul_nn (94217783/2500000000) (411537683/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-2533253347/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-4620042107/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (8087095283/2500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (16396944693/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4171735/16777216) := rpow_mid 14 (by norm_num) rp216 rp217 h1 h2
  have hx14 : (1608465/524288) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1615087/524288) := imul_nn (1608465/524288) (1615087/524288) hT hL14 (by norm_num)
  have hd14 := dtrig _ (787/256) (3311/524288) (by norm_num) hx14
  have hc14 : (-998156397/1000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-997286181/1000000000) := cos_encl2 _ (787/256) (isub (-998156397/1000000000) (-997286181/1000000000) (imul_py (-997731237/1000000000) (-997711341/1000000000) pt36.1 hd14.1 (by norm_num)) (imul_px (-10629/25000000) (10629/25000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (610206979/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (736238477/10000000000) := sin_encl2 _ (787/256) (iadd (610206979/10000000000) (736238477/10000000000) (imul_nn (134643203/2000000000) (673229441/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-15752259/2500000000) (15752259/2500000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-2481963621/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-1227182087/5000000000) := imul_px (-2481963621/10000000000) (-1227182087/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (150174561/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (183069219/10000000000) := imul_nn (150174561/10000000000) (183069219/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-1509694063/2000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-7074406281/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (32498555693/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (6595391721/2000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3980349/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4022683/16777216) := rpow_mid 15 (by norm_num) rp218 rp219 h1 h2
  have hx15 : (1650349/524288) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1657171/524288) := imul_nn (1650349/524288) (1657171/524288) hT hL15 (by norm_num)
  have hd15 := dtrig _ (1615/512) (3411/524288) (by norm_num) hx15
  have hc15 : (-625001221/625000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-2499538723/2500000000) := cos_encl2 _ (1615/512) (isub (-625001221/625000000) (-2499538723/2500000000) (imul_py (-399967721/400000000) (-9998981403/10000000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-826511/10000000000) (826511/10000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (-192093209/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-12396339/2000000000) := sin_encl2 _ (1615/512) (iadd (-192093209/10000000000) (-12396339/2000000000) (imul_py (-127038797/10000000000) (-127036107/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_nx (-16263603/2500000000) (16263603/2500000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-2397710597/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-474407027/2000000000) := imul_px (-2397710597/10000000000) (-474407027/2000000000) hp15 hc15 (by norm_num)
  have hi15 : (-46058303/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-14704989/10000000000) := imul_px (-46058303/10000000000) (-14704989/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (-621636307/625000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-1180805177/1250000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (3245249739/1000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (2060140851/625000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3846191/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3888079/16777216) := rpow_mid 16 (by norm_num) rp220 rp221 h1 h2
  have hx16 : (1689703/524288) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (1696665/524288) := imul_nn (1689703/524288) (1696665/524288) hT hL16 (by norm_num)
  have hd16 := dtrig _ (3307/1024) (3481/524288) (by norm_num) hx16
  have hc16 : (-2491805447/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-4977672551/5000000000) := cos_encl2 _ (3307/1024) (isub (-2491805447/2500000000) (-4977672551/5000000000) (imul_py (-9961393227/10000000000) (-9961173663/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_nx (-5828561/10000000000) (5828561/10000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-944002353/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-12682907/156250000) := sin_encl2 _ (3307/1024) (iadd (-944002353/10000000000) (-12682907/156250000) (imul_py (-219465969/2500000000) (-35113781/400000000) pt42.2 hd16.1 (by norm_num)) (imul_nx (-66138477/10000000000) (66138477/10000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-1154939703/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-2282271309/10000000000) := imul_px (-1154939703/5000000000) (-2282271309/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (-875081/40000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-1860843/100000000) := imul_px (-875081/40000000) (-1860843/100000000) hp16 hs16 (by norm_num)
  have hS16 : (-6128030159/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-469148509/400000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (1611686357/500000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (8194042329/2500000000) := SI_step 15 hI15 hi16 (by norm_num)
  have e1 := imul_nx (5497834089/10000000000) (579290351/1000000000) hM hS16 (by norm_num)
  have e2 := imul_nn (187358539/50000000) (9563983781/2500000000) hT hI16 (by norm_num)
  have e3 := icmul (-1154939703/312500000) (-2282271309/625000000) (((16:ℕ)):ℝ) (by positivity) hr16 (by norm_num)
  have hPR : (6011471393/10000000000) ≤ PRe 16 σ t ∧ PRe 16 σ t ≤ (753249769/1000000000) := iadd (6011471393/10000000000) (753249769/1000000000) (iadd (42969541889/10000000000) (22024419317/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-14305120403/10000000000) (-6817314271/5000000000) hT hS16 (by norm_num)
  have f2 := imul_py (-15491861279/10000000000) (-3777389899/2500000000) hM hI16 (by norm_num)
  have f3 := icmul (-875081/2500000) (-1860843/6250000) (((16:ℕ)):ℝ) (by positivity) hi16 (by norm_num)
  have hPI : (3781787993/10000000000) ≤ PIm 16 σ t ∧ PIm 16 σ t ≤ (5357556737/10000000000) := isub (3781787993/10000000000) (5357556737/10000000000) (isub (804439193/10000000000) (1857232737/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6011471393/10000000000)^2 ≤ PRe 16 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3781787993/10000000000)^2 ≤ PIm 16 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 16 σ t (135/256) (17/32) (747/640) (3888079/16777216) (6011471393/10000000000) (3781787993/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp16.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx6 (σ t : ℝ) (h1 : (67/128) ≤ σ) (h2 : σ ≤ (135/256)) (h3 : (747/640) ≤ t) (h4 : t ≤ (75/64)) : ZC σ t := by
  refine ⟨21, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (747/640) ≤ t ∧ t ≤ (75/64) := ⟨h3, h4⟩
  have hM : (-61/128) ≤ σ - 1 ∧ σ - 1 ≤ (-121/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5820275/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2918029/4194304) := rpow_mid 2 (by norm_num) rp156 rp157 h1 h2
  have hx2 : (212025/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (212935/262144) := imul_nn (212025/262144) (212935/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (415/512) (455/262144) (by norm_num) hx2
  have hc2 : (6878434069/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3451800129/5000000000) := cos_encl2 _ (415/512) (isub (6878434069/10000000000) (3451800129/5000000000) (imul_nn (6891011973/10000000000) (3445511177/5000000000) pt122.1 hd2.1 (by norm_num)) (imul_px (-786119/625000000) (786119/625000000) pt122.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3617334889/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1451720403/2000000000) := sin_encl2 _ (415/512) (iadd (3617334889/5000000000) (1451720403/2000000000) (imul_nn (3623315219/5000000000) (1449328271/2000000000) pt122.2 hd2.1 (by norm_num)) (imul_px (-598033/500000000) (598033/500000000) pt122.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4772469741/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4802919807/10000000000) := imul_nn (4772469741/10000000000) (4802919807/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (1003927413/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2524949453/5000000000) := imul_nn (1003927413/2000000000) (2524949453/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (14772469741/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14802919807/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1003927413/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2524949453/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (2349919/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4720053/8388608) := rpow_mid 3 (by norm_num) rp158 rp159 h1 h2
  have hx3 : (1344169/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1349975/1048576) := imul_nn (1344169/1048576) (1349975/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2631/2048) (2903/1048576) (by norm_num) hx3
  have hc3 : (2795830731/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2848960733/10000000000) := cos_encl2 _ (2631/2048) (isub (2795830731/10000000000) (2848960733/10000000000) (imul_nn (2822390323/10000000000) (2822401141/10000000000) pt123.1 hd3.1 (by norm_num)) (imul_px (-3319949/1250000000) (3319949/1250000000) pt123.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (2396396831/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9601251821/10000000000) := sin_encl2 _ (2631/2048) (iadd (2396396831/2500000000) (9601251821/10000000000) (imul_nn (9593401189/10000000000) (2398359489/2500000000) pt123.2 hd3.1 (by norm_num)) (imul_px (-1562773/2000000000) (1562773/2000000000) pt123.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (391601071/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1603036601/10000000000) := imul_nn (391601071/2500000000) (1603036601/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (5370462841/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (108047527/200000000) := imul_nn (5370462841/10000000000) (108047527/200000000) hp3 hs3 (by norm_num)
  have hS3 : (653554961/400000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (2050744551/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (5195049953/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1306534407/1250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (4038287/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4060217/8388608) := rpow_mid 4 (by norm_num) rp160 rp161 h1 h2
  have hx4 : (1696201/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1703479/1048576) := imul_nn (1696201/1048576) (1703479/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (415/256) (3639/1048576) (by norm_num) hx4
  have hc4 : (-268711253/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-468098837/10000000000) := cos_encl2 _ (415/256) (isub (-268711253/5000000000) (-468098837/10000000000) (imul_py (-251381093/5000000000) (-502759157/10000000000) pt124.1 hd4.1 (by norm_num)) (imul_px (-216627/62500000) (216627/62500000) pt124.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (2496387143/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (998909831/1000000000) := sin_encl2 _ (415/256) (iadd (2496387143/2500000000) (998909831/1000000000) (imul_nn (9987293369/10000000000) (9987353513/10000000000) pt124.2 hd4.1 (by norm_num)) (imul_nx (-1744797/10000000000) (1744797/10000000000) pt124.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-260120869/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-1126717/50000000) := imul_px (-260120869/10000000000) (-1126717/50000000) hp4 hc4 (by norm_num)
  have hi4 : (2403528153/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4834879253/10000000000) := imul_nn (2403528153/5000000000) (4834879253/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (4019688289/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1011288313/625000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3799289053/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (15287154509/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1794991/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7225251/16777216) := rpow_mid 5 (by norm_num) rp162 rp163 h1 h2
  have hx5 : (984883/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (988877/524288) := imul_nn (984883/524288) (988877/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3855/2048) (1997/524288) (by norm_num) hx5
  have hc5 : (-3101389781/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-3028854837/10000000000) := cos_encl2 _ (3855/2048) (isub (-3101389781/10000000000) (-3028854837/10000000000) (imul_py (-3065133427/10000000000) (-3065111191/10000000000) pt125.1 hd5.1 (by norm_num)) (imul_px (-18128177/5000000000) (18128177/5000000000) pt125.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (190138391/200000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9530338637/10000000000) := sin_encl2 _ (3855/2048) (iadd (190138391/200000000) (9530338637/10000000000) (imul_nn (1189824321/1250000000) (9518663619/10000000000) pt125.2 hd5.1 (by norm_num)) (imul_nx (-5837509/5000000000) (5837509/5000000000) pt125.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-1335639931/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1265846/9765625) := imul_px (-1335639931/10000000000) (-1265846/9765625) hp5 hc5 (by norm_num)
  have hi5 : (101714343/250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2052160763/5000000000) := imul_nn (101714343/250000000) (2052160763/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (589724529/400000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (930274169/625000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (4816432483/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (3878295207/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3260893/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6567597/16777216) := rpow_mid 6 (by norm_num) rp164 rp165 h1 h2
  have hx6 : (2192907/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2202101/1048576) := imul_nn (2192907/1048576) (2202101/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1073/512) (4597/1048576) (by norm_num) hx6
  have hc6 : (-5049261731/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-994667433/2000000000) := cos_encl2 _ (1073/512) (isub (-5049261731/10000000000) (-994667433/2000000000) (imul_py (-626415441/1250000000) (-626409421/1250000000) pt126.1 hd6.1 (by norm_num)) (imul_px (-37938203/10000000000) (37938203/10000000000) pt126.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (8631653509/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4337838183/5000000000) := sin_encl2 _ (1073/512) (iadd (8631653509/10000000000) (4337838183/5000000000) (imul_nn (2163405839/2500000000) (8653706519/10000000000) pt126.2 hd6.1 (by norm_num)) (imul_nx (-21969847/10000000000) (21969847/10000000000) pt126.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-988290197/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-966639539/5000000000) := imul_px (-988290197/5000000000) (-966639539/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (3355371773/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1698087039/5000000000) := imul_nn (3355371773/10000000000) (1698087039/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (12766532831/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (6475553813/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (4524220341/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22787650113/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6012603/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6058485/16777216) := rpow_mid 7 (by norm_num) rp166 rp167 h1 h2
  have hx7 : (2381569/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2391295/1048576) := imul_nn (2381569/1048576) (2391295/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4661/2048) (4863/1048576) (by norm_num) hx7
  have hc7 : (-1629071531/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-6445578593/10000000000) := cos_encl2 _ (4661/2048) (isub (-1629071531/2500000000) (-6445578593/10000000000) (imul_py (-810120901/1250000000) (-6480897509/10000000000) pt127.1 hd7.1 (by norm_num)) (imul_px (-8829729/2500000000) (8829729/2500000000) pt127.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (1896360387/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (7645637249/10000000000) := sin_encl2 _ (4661/2048) (iadd (1896360387/2500000000) (7645637249/10000000000) (imul_nn (475968653/625000000) (7615580349/10000000000) pt127.2 hd7.1 (by norm_num)) (imul_nx (-300569/100000000) (300569/100000000) pt127.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1176560573/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-461992087/2000000000) := imul_px (-1176560573/5000000000) (-461992087/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (2718463457/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (110437819/400000000) := imul_nn (2718463457/10000000000) (110437819/400000000) hp7 hs7 (by norm_num)
  have hS7 : (2082682337/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (10641147191/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (12669782581/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (6387148897/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5603777/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2824743/8388608) := rpow_mid 8 (by norm_num) rp168 rp169 h1 h2
  have hx8 : (636249/262144) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (638887/262144) := imul_nn (636249/262144) (638887/262144) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4981/2048) (1319/262144) (by norm_num) hx8
  have hc8 : (-3809945127/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1888559999/2500000000) := cos_encl2 _ (4981/2048) (isub (-3809945127/5000000000) (-1888559999/2500000000) (imul_py (-3793556573/5000000000) (-474188569/625000000) pt128.1 hd8.1 (by norm_num)) (imul_px (-8194277/2500000000) (8194277/2500000000) pt128.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3238006183/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (102381957/156250000) := sin_encl2 _ (4981/2048) (iadd (3238006183/5000000000) (102381957/156250000) (imul_nn (814273447/1250000000) (3257135019/5000000000) pt128.2 hd8.1 (by norm_num)) (imul_nx (-3817521/1000000000) (3817521/1000000000) pt128.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-641472091/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2523200293/10000000000) := imul_px (-641472091/2500000000) (-2523200293/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (67595633/312500000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2206441623/10000000000) := imul_nn (67595633/312500000) (2206441623/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (7847523321/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (4058973449/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (13751312709/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (27755037211/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5266303/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5311703/16777216) := rpow_mid 9 (by norm_num) rp170 rp171 h1 h2
  have hx9 : (2689149/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2700163/1048576) := imul_nn (2689149/1048576) (2700163/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5263/2048) (5507/1048576) (by norm_num) hx9
  have hc9 : (-8437872551/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4190459287/5000000000) := cos_encl2 _ (5263/2048) (isub (-8437872551/10000000000) (-4190459287/5000000000) (imul_py (-8409453551/10000000000) (-4204668787/5000000000) pt129.1 hd9.1 (by norm_num)) (imul_px (-28419/10000000) (28419/10000000) pt129.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (1073392081/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (5455365991/10000000000) := sin_encl2 _ (5263/2048) (iadd (1073392081/2000000000) (5455365991/10000000000) (imul_nn (1352781471/2500000000) (10568751/19531250) pt129.2 hd9.1 (by norm_num)) (imul_nx (-44165479/10000000000) (44165479/10000000000) pt129.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-667862191/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2630737819/10000000000) := imul_px (-667862191/2500000000) (-2630737819/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (336933609/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (863590357/5000000000) := imul_nn (336933609/2000000000) (863590357/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (5176074557/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (5487209079/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (29187293463/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (1179288717/400000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4981681/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (628337/2097152) := rpow_mid 10 (by norm_num) rp172 rp173 h1 h2
  have hx10 : (2817943/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2829417/1048576) := imul_nn (2817943/1048576) (2829417/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5515/2048) (5737/1048576) (by norm_num) hx10
  have hc10 : (-9033759399/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8986154621/10000000000) := cos_encl2 _ (5515/2048) (isub (-9033759399/10000000000) (-8986154621/10000000000) (imul_py (-4505012219/5000000000) (-4504944791/5000000000) pt130.1 hd10.1 (by norm_num)) (imul_px (-23734961/10000000000) (23734961/10000000000) pt130.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (428877927/1000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (175497441/400000000) := sin_encl2 _ (5515/2048) (iadd (428877927/1000000000) (175497441/400000000) (imul_nn (2169037591/5000000000) (4338140113/10000000000) pt130.2 hd10.1 (by norm_num)) (imul_nx (-6161989/1250000000) (6161989/1250000000) pt130.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2706644669/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-266827081/1000000000) := imul_px (-2706644669/10000000000) (-266827081/1000000000) hp10 hc10 (by norm_num)
  have hi10 : (1273472917/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (657269571/5000000000) := imul_nn (1273472917/10000000000) (657269571/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (19292421/78125000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2818938269/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (1523038319/500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (30796757067/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1184371/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (597759/2097152) := rpow_mid 11 (by norm_num) rp174 rp175 h1 h2
  have hx11 : (1467149/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1473267/524288) := imul_nn (1467149/524288) (1473267/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5743/2048) (3059/524288) (by norm_num) hx11
  have hc11 : (-4727760653/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-9416732433/10000000000) := cos_encl2 _ (5743/2048) (isub (-4727760653/5000000000) (-9416732433/10000000000) (imul_py (-4718103589/5000000000) (-9436046561/10000000000) pt131.1 hd11.1 (by norm_num)) (imul_px (-1207133/625000000) (1207133/625000000) pt131.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (3255173459/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (3365342407/10000000000) := sin_encl2 _ (5743/2048) (iadd (3255173459/10000000000) (3365342407/10000000000) (imul_nn (2586117/7812500) (1655143053/5000000000) pt131.2 hd11.1 (by norm_num)) (imul_nx (-55056301/10000000000) (55056301/10000000000) pt131.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2695142251/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2659059717/10000000000) := imul_px (-2695142251/10000000000) (-2659059717/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (459591513/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (119904501/1250000000) := imul_nn (459591513/5000000000) (119904501/1250000000) hp11 hs11 (by norm_num)
  have hS11 : (-225712363/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (19984819/1250000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (15689974703/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1270239723/400000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4525017/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2284579/8388608) := rpow_mid 12 (by norm_num) rp176 rp177 h1 h2
  have hx12 : (3041239/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (3053609/1048576) := imul_nn (3041239/1048576) (3053609/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (93/32) (6185/1048576) (by norm_num) hx12
  have hc12 : (-243452471/250000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-971042199/1000000000) := cos_encl2 _ (93/32) (isub (-243452471/250000000) (-971042199/1000000000) (imul_py (-4862172499/5000000000) (-1215521979/1250000000) pt132.1 hd12.1 (by norm_num)) (imul_px (-6876921/5000000000) (6876921/5000000000) pt132.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (284295337/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (2389120887/10000000000) := sin_encl2 _ (93/32) (iadd (284295337/1250000000) (2389120887/10000000000) (imul_nn (2331721509/10000000000) (1165881037/5000000000) pt132.2 hd12.1 (by norm_num)) (imul_nx (-57358813/10000000000) (57358813/10000000000) pt132.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-1326051719/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-523803527/2000000000) := imul_px (-1326051719/5000000000) (-523803527/2000000000) hp12 hc12 (by norm_num)
  have hi12 : (613422981/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (130132089/2000000000) := imul_nn (613422981/10000000000) (130132089/2000000000) hp12 hs12 (by norm_num)
  have hS12 : (-2877815801/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-2459139083/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (31993372387/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (405083169/125000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (2168995/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2190839/8388608) := rpow_mid 13 (by norm_num) rp178 rp179 h1 h2
  have hx13 : (1569601/524288) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1576127/524288) := imul_nn (1569601/524288) (1576127/524288) hT hL13 (by norm_num)
  have hd13 := dtrig _ (3) (3263/524288) (by norm_num) hx13
  have hc13 : (-9908707823/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9890950377/10000000000) := cos_encl2 _ (3) (isub (-9908707823/10000000000) (-9890950377/10000000000) (imul_py (-9899924967/10000000000) (-9899733233/10000000000) pt133.1 hd13.1 (by norm_num)) (imul_px (-1097857/1250000000) (1097857/1250000000) pt133.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (1349558797/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (1472814033/10000000000) := sin_encl2 _ (3) (iadd (1349558797/10000000000) (1472814033/10000000000) (imul_nn (1411172749/10000000000) (1411200081/10000000000) pt133.2 hd13.1 (by norm_num)) (imul_nx (-481359/78125000) (481359/78125000) pt133.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2587840979/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-159840449/625000000) := imul_px (-2587840979/10000000000) (-159840449/625000000) hp13 hc13 (by norm_num)
  have hi13 : (348947797/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (384652427/10000000000) := imul_nn (348947797/10000000000) (384652427/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-273282839/500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-5016586267/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (4042790023/1250000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (32791305947/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2085865/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4214963/16777216) := rpow_mid 14 (by norm_num) rp180 rp181 h1 h2
  have hx14 : (1614915/524288) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1621437/524288) := imul_nn (1614915/524288) (1621437/524288) hT hL14 (by norm_num)
  have hd14 := dtrig _ (6321/2048) (3261/524288) (by norm_num) hx14
  have hc14 : (-1997643301/2000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-4990582117/5000000000) := cos_encl2 _ (6321/2048) (isub (-1997643301/2000000000) (-4990582117/5000000000) (imul_py (-499239347/500000000) (-9984593799/10000000000) pt134.1 hd14.1 (by norm_num)) (imul_px (-685913/2000000000) (685913/2000000000) pt134.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (24463713/500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (613492959/10000000000) := sin_encl2 _ (6321/2048) (iadd (24463713/500000000) (613492959/10000000000) (imul_nn (137844569/2500000000) (551388943/10000000000) pt134.2 hd14.1 (by norm_num)) (imul_nx (-3881501/625000000) (3881501/625000000) pt134.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-125467667/500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-2481861249/10000000000) := imul_px (-125467667/500000000) (-2481861249/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (121660239/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (154128679/10000000000) := imul_nn (121660239/10000000000) (154128679/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-199375253/250000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-1874611879/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (32463980423/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (16472717313/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (2011339/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2032731/8388608) := rpow_mid 15 (by norm_num) rp182 rp183 h1 h2
  have hx15 : (3314011/1048576) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (3327653/1048576) := imul_nn (3314011/1048576) (3327653/1048576) hT hL15 (by norm_num)
  have hd15 := dtrig _ (3243/1024) (6821/1048576) (by norm_num) hx15
  have hc15 : (-4999213279/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-9994910917/10000000000) := cos_encl2 _ (3243/1024) (isub (-4999213279/5000000000) (-9994910917/10000000000) (imul_py (-2499193623/2500000000) (-9996562983/10000000000) pt135.1 hd15.1 (by norm_num)) (imul_nx (-826033/5000000000) (826033/5000000000) pt135.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (-159498587/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-188933511/10000000000) := sin_encl2 _ (3243/1024) (iadd (-159498587/5000000000) (-188933511/10000000000) (imul_py (-25396803/1000000000) (-50792531/2000000000) pt135.2 hd15.1 (by norm_num)) (imul_nx (-8128643/1250000000) (8128643/1250000000) pt135.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-2422822907/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-2396482721/10000000000) := imul_px (-2422822907/10000000000) (-2396482721/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-77299529/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-45300643/10000000000) := imul_px (-77299529/10000000000) (-45300643/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (-10397833027/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-9894930237/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (16193340447/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (32900133983/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (1944037/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3930417/16777216) := rpow_mid 16 (by norm_num) rp184 rp185 h1 h2
  have hx16 : (3393329/1048576) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3407055/1048576) := imul_nn (3393329/1048576) (3407055/1048576) hT hL16 (by norm_num)
  have hd16 := dtrig _ (6641/2048) (6863/1048576) (by norm_num) hx16
  have hc16 : (-1244444899/1250000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-4971068349/5000000000) := cos_encl2 _ (6641/2048) (isub (-1244444899/1250000000) (-4971068349/5000000000) (imul_py (-4974477247/5000000000) (-2487185349/2500000000) pt136.1 hd16.1 (by norm_num)) (imul_nx (-3302349/5000000000) (3302349/5000000000) pt136.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-537113659/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-235993139/2500000000) := sin_encl2 _ (6641/2048) (iadd (-537113659/5000000000) (-235993139/2500000000) (imul_py (-201822149/2000000000) (-1009089129/10000000000) pt136.2 hd16.1 (by norm_num)) (imul_nx (-65116573/10000000000) (65116573/10000000000) pt136.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-1166149947/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-1152031517/5000000000) := imul_px (-1166149947/5000000000) (-1152031517/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (-125830213/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-109381531/5000000000) := imul_px (-125830213/5000000000) (-109381531/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (-12730132921/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-12198993271/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (8033755117/2500000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (32681370921/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (1882869/8388608) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1903825/8388608) := rpow_mid 17 (by norm_num) rp186 rp187 h1 h2
  have hx17 : (3467411/1048576) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (3481453/1048576) := imul_nn (3467411/1048576) (3481453/1048576) hT hL17 (by norm_num)
  have hd17 := dtrig _ (3393/1024) (7021/1048576) (by norm_num) hx17
  have hc17 : (-4932047633/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-9840969751/10000000000) := cos_encl2 _ (3393/1024) (isub (-4932047633/5000000000) (-9840969751/10000000000) (imul_py (-492632147/500000000) (-9852422077/10000000000) pt137.1 hd17.1 (by norm_num)) (imul_nx (-5726163/5000000000) (5726163/5000000000) pt137.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-888179403/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-822189423/5000000000) := sin_encl2 _ (3393/1024) (iadd (-888179403/5000000000) (-822189423/5000000000) (imul_py (-1710387997/10000000000) (-342069931/2000000000) pt137.2 hd17.1 (by norm_num)) (imul_nx (-65970809/10000000000) (65970809/10000000000) pt137.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-447738437/2000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-2208859547/10000000000) := imul_px (-447738437/2000000000) (-2208859547/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (-12598471/312500000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-92272459/2500000000) := imul_px (-12598471/312500000) (-92272459/2500000000) hp17 hs17 (by norm_num)
  have hS17 : (-7484412553/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-7203926409/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (7932967349/2500000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (6462456217/2000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (913481/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3695417/16777216) := rpow_mid 18 (by norm_num) rp188 rp189 h1 h2
  have hx18 : (3537463/1048576) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (3551689/1048576) := imul_nn (3537463/1048576) (3551689/1048576) hT hL18 (by norm_num)
  have hd18 := dtrig _ (6923/2048) (7113/1048576) (by norm_num) hx18
  have hc18 : (-9732320203/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9700008607/10000000000) := cos_encl2 _ (6923/2048) (isub (-9732320203/10000000000) (-9700008607/10000000000) (imul_py (-9716276181/10000000000) (-9716052629/10000000000) pt138.1 hd18.1 (by norm_num)) (imul_nx (-8022011/5000000000) (8022011/5000000000) pt138.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-1215534619/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-2299194383/10000000000) := sin_encl2 _ (6923/2048) (iadd (-1215534619/5000000000) (-2299194383/10000000000) (imul_py (-118257951/500000000) (-2365104601/10000000000) pt138.2 hd18.1 (by norm_num)) (imul_nx (-32955109/5000000000) (32955109/5000000000) pt138.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-2143679949/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1056286521/5000000000) := imul_px (-2143679949/10000000000) (-1056286521/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (-267738539/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-12518587/250000000) := imul_px (-267738539/5000000000) (-12518587/250000000) hp18 hs18 (by norm_num)
  have hS18 : (-3422501011/2000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-826021293/500000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (15598196159/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (6362307521/2000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1775607/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (898075/4194304) := rpow_mid 19 (by norm_num) rp190 rp191 h1 h2
  have hx19 : (1801827/524288) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (1809309/524288) := imul_nn (1801827/524288) (1809309/524288) hT hL19 (by norm_num)
  have hd19 := dtrig _ (7053/2048) (3741/524288) (by norm_num) hx19
  have hc19 : (-1913583361/2000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9525193403/10000000000) := cos_encl2 _ (7053/2048) (isub (-1913583361/2000000000) (-9525193403/10000000000) (imul_py (-9546676619/10000000000) (-9546433589/10000000000) pt139.1 hd19.1 (by norm_num)) (imul_nx (-10620093/5000000000) (10620093/5000000000) pt139.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-3044856671/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-581708469/2000000000) := sin_encl2 _ (7053/2048) (iadd (-3044856671/10000000000) (-581708469/2000000000) (imul_py (-1488368699/5000000000) (-1488330809/5000000000) pt139.2 hd19.1 (by norm_num)) (imul_nx (-68119273/10000000000) (68119273/10000000000) pt139.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-2048660967/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-504046681/2500000000) := imul_px (-2048660967/10000000000) (-504046681/2500000000) hp19 hc19 (by norm_num)
  have hi19 : (-651957907/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-61564781/1000000000) := imul_px (-651957907/10000000000) (-61564781/1000000000) hp19 hs19 (by norm_num)
  have hS19 : (-9580583011/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-2317076573/1250000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (30544434411/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (6239177959/2000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (864111/4194304) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1748567/8388608) := rpow_mid 20 (by norm_num) rp222 rp223 h1 h2
  have hx20 : (916511/262144) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (920289/262144) := imul_nn (916511/262144) (920289/262144) hT hL20 (by norm_num)
  have hd20 := dtrig _ (7175/2048) (1889/262144) (by norm_num) hx20
  have hc20 : (-1172253793/1250000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-1865354381/2000000000) := cos_encl2 _ (7175/2048) (isub (-1172253793/1250000000) (-1865354381/2000000000) (imul_py (-1870504507/2000000000) (-4676139857/5000000000) pt140.1 hd20.1 (by norm_num)) (imul_nx (-25507809/10000000000) (25507809/10000000000) pt140.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-721442691/2000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-3472333683/10000000000) := sin_encl2 _ (7175/2048) (iadd (-721442691/2000000000) (-3472333683/10000000000) (imul_py (-1769909761/5000000000) (-13827061/39062500) pt140.2 hd20.1 (by norm_num)) (imul_nx (-67393933/10000000000) (67393933/10000000000) pt140.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-977403783/5000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1921502637/10000000000) := imul_px (-977403783/5000000000) (-1921502637/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-18797679/250000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-71537059/1000000000) := imul_px (-18797679/250000000) (-71537059/1000000000) hp20 hs20 (by norm_num)
  have hS20 : (-5278993397/2500000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-20458115221/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (29792527251/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (6096103841/2000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3368647/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3408953/16777216) := rpow_mid 21 (by norm_num) rp224 rp225 h1 h2
  have hx21 : (1862949/524288) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1870555/524288) := imul_nn (1862949/524288) (1870555/524288) hT hL21 (by norm_num)
  have hd21 := dtrig _ (1823/512) (3803/524288) (by norm_num) hx21
  have hc21 : (-1145582113/1250000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-2276350033/2500000000) := cos_encl2 _ (1823/512) (isub (-1145582113/1250000000) (-2276350033/2500000000) (imul_py (-9135148681/10000000000) (-1826981671/2000000000) pt141.1 hd21.1 (by norm_num)) (imul_nx (-29508223/10000000000) (29508223/10000000000) pt141.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-4134316557/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-250105203/625000000) := sin_encl2 _ (1823/512) (iadd (-4134316557/10000000000) (-250105203/625000000) (imul_py (-2034026707/5000000000) (-4067946391/10000000000) pt141.2 hd21.1 (by norm_num)) (imul_nx (-66263143/10000000000) (66263143/10000000000) pt141.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-1862161437/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-1828246047/10000000000) := imul_px (-1862161437/10000000000) (-1828246047/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-210012359/2500000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-160697201/2000000000) := imul_px (-210012359/2500000000) (-160697201/2000000000) hp21 hs21 (by norm_num)
  have hS21 : (-919125401/400000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-5571590317/2500000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (5790495563/2000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (74192583/25000000) := SI_step 20 hI20 hi21 (by norm_num)
  have e1 := imul_nx (10533787943/10000000000) (10950517473/10000000000) hM hS21 (by norm_num)
  have e2 := imul_nn (33792970199/10000000000) (17388886641/5000000000) hT hI21 (by norm_num)
  have e3 := icmul (-39105390177/10000000000) (-38393166987/10000000000) (((21:ℕ)):ℝ) (by positivity) hr21 (by norm_num)
  have hPR : (1044273593/2000000000) ≤ PRe 21 σ t ∧ PRe 21 σ t ≤ (916890471/1250000000) := iadd (1044273593/2000000000) (916890471/1250000000) (iadd (22163379071/5000000000) (9145658151/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-26927501983/10000000000) (-6503090573/2500000000) hT hS21 (by norm_num)
  have f2 := imul_py (-2828592227/2000000000) (-1710571199/1250000000) hM hI21 (by norm_num)
  have f3 := icmul (-4410259539/2500000000) (-3374641221/2000000000) (((21:ℕ)):ℝ) (by positivity) hi21 (by norm_num)
  have hPI : (1815136857/5000000000) ≤ PIm 21 σ t ∧ PIm 21 σ t ≤ (5771636999/10000000000) := isub (1815136857/5000000000) (5771636999/10000000000) (isub (-13242932391/10000000000) (-11869401157/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1044273593/2000000000)^2 ≤ PRe 21 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1815136857/5000000000)^2 ≤ PIm 21 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 21 σ t (67/128) (135/256) (75/64) (3408953/16777216) (1044273593/2000000000) (1815136857/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp21.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx7 (σ t : ℝ) (h1 : (135/256) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (747/640) ≤ t) (h4 : t ≤ (75/64)) : ZC σ t := by
  refine ⟨17, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (747/640) ≤ t ∧ t ≤ (75/64) := ⟨h3, h4⟩
  have hM : (-121/256) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11640555/16777216) := rpow_mid 2 (by norm_num) rp192 rp193 h1 h2
  have hx2 : (212025/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (212935/262144) := imul_nn (212025/262144) (212935/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (415/512) (455/262144) (by norm_num) hx2
  have hc2 : (6878434069/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3451800129/5000000000) := cos_encl2 _ (415/512) (isub (6878434069/10000000000) (3451800129/5000000000) (imul_nn (6891011973/10000000000) (3445511177/5000000000) pt122.1 hd2.1 (by norm_num)) (imul_px (-786119/625000000) (786119/625000000) pt122.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3617334889/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1451720403/2000000000) := sin_encl2 _ (415/512) (iadd (3617334889/5000000000) (1451720403/2000000000) (imul_nn (3623315219/5000000000) (1449328271/2000000000) pt122.2 hd2.1 (by norm_num)) (imul_px (-598033/500000000) (598033/500000000) pt122.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1189891353/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4789932877/10000000000) := imul_nn (1189891353/2500000000) (4789932877/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (2503032209/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (5036244153/10000000000) := imul_nn (2503032209/5000000000) (5036244153/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3689891353/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14789932877/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2503032209/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (5036244153/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9399681/16777216) := rpow_mid 3 (by norm_num) rp194 rp195 h1 h2
  have hx3 : (1344169/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1349975/1048576) := imul_nn (1344169/1048576) (1349975/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2631/2048) (2903/1048576) (by norm_num) hx3
  have hc3 : (2795830731/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2848960733/10000000000) := cos_encl2 _ (2631/2048) (isub (2795830731/10000000000) (2848960733/10000000000) (imul_nn (2822390323/10000000000) (2822401141/10000000000) pt123.1 hd3.1 (by norm_num)) (imul_px (-3319949/1250000000) (3319949/1250000000) pt123.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (2396396831/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9601251821/10000000000) := sin_encl2 _ (2631/2048) (iadd (2396396831/2500000000) (9601251821/10000000000) (imul_nn (9593401189/10000000000) (2398359489/2500000000) pt123.2 hd3.1 (by norm_num)) (imul_px (-1562773/2000000000) (1562773/2000000000) pt123.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (155969651/1000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (79808599/500000000) := imul_nn (155969651/1000000000) (79808599/500000000) hp3 hc3 (by norm_num)
  have hi3 : (5347465041/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5379241963/10000000000) := imul_nn (5347465041/10000000000) (5379241963/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (8159630961/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16386104857/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (10353529459/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2603871529/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8076579/16777216) := rpow_mid 4 (by norm_num) rp196 rp197 h1 h2
  have hx4 : (1696201/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1703479/1048576) := imul_nn (1696201/1048576) (1703479/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (415/256) (3639/1048576) (by norm_num) hx4
  have hc4 : (-268711253/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-468098837/10000000000) := cos_encl2 _ (415/256) (isub (-268711253/5000000000) (-468098837/10000000000) (imul_py (-251381093/5000000000) (-502759157/10000000000) pt124.1 hd4.1 (by norm_num)) (imul_px (-216627/62500000) (216627/62500000) pt124.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (2496387143/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (998909831/1000000000) := sin_encl2 _ (415/256) (iadd (2496387143/2500000000) (998909831/1000000000) (imul_nn (9987293369/10000000000) (9987353513/10000000000) pt124.2 hd4.1 (by norm_num)) (imul_nx (-1744797/10000000000) (1744797/10000000000) pt124.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-258716067/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-11206321/500000000) := imul_px (-258716067/10000000000) (-11206321/500000000) hp4 hc4 (by norm_num)
  have hi4 : (4781095523/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1202192033/2500000000) := imul_nn (4781095523/10000000000) (1202192033/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (3212109171/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (16161978437/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (7567312491/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1903031781/1250000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7179969/16777216) := rpow_mid 5 (by norm_num) rp198 rp199 h1 h2
  have hx5 : (984883/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (988877/524288) := imul_nn (984883/524288) (988877/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3855/2048) (1997/524288) (by norm_num) hx5
  have hc5 : (-3101389781/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-3028854837/10000000000) := cos_encl2 _ (3855/2048) (isub (-3101389781/10000000000) (-3028854837/10000000000) (imul_py (-3065133427/10000000000) (-3065111191/10000000000) pt125.1 hd5.1 (by norm_num)) (imul_px (-18128177/5000000000) (18128177/5000000000) pt125.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (190138391/200000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9530338637/10000000000) := sin_encl2 _ (3855/2048) (iadd (190138391/200000000) (9530338637/10000000000) (imul_nn (1189824321/1250000000) (9518663619/10000000000) pt125.2 hd5.1 (by norm_num)) (imul_nx (-5837509/5000000000) (5837509/5000000000) pt125.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-663634613/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1288102643/10000000000) := imul_px (-663634613/5000000000) (-1288102643/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (1010768827/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (163143959/400000000) := imul_nn (1010768827/2500000000) (163143959/400000000) hp5 hs5 (by norm_num)
  have hS5 : (14733276629/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (7436937897/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1917770029/1000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19302853223/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6521791/16777216) := rpow_mid 6 (by norm_num) rp200 rp201 h1 h2
  have hx6 : (2192907/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2202101/1048576) := imul_nn (2192907/1048576) (2202101/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1073/512) (4597/1048576) (by norm_num) hx6
  have hc6 : (-5049261731/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-994667433/2000000000) := cos_encl2 _ (1073/512) (isub (-5049261731/10000000000) (-994667433/2000000000) (imul_py (-626415441/1250000000) (-626409421/1250000000) pt126.1 hd6.1 (by norm_num)) (imul_px (-37938203/10000000000) (37938203/10000000000) pt126.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (8631653509/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4337838183/5000000000) := sin_encl2 _ (1073/512) (iadd (8631653509/10000000000) (4337838183/5000000000) (imul_nn (2163405839/2500000000) (8653706519/10000000000) pt126.2 hd6.1 (by norm_num)) (imul_nx (-21969847/10000000000) (21969847/10000000000) pt126.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-392558929/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-383959037/2000000000) := imul_px (-392558929/2000000000) (-383959037/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (83299233/250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (337248731/1000000000) := imul_nn (83299233/250000000) (337248731/1000000000) hp6 hs6 (by norm_num)
  have hS6 : (199538781/156250000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (12954080609/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (2250966961/1000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22675340533/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (93947/262144) := rpow_mid 7 (by norm_num) rp202 rp203 h1 h2
  have hx7 : (2381569/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2391295/1048576) := imul_nn (2381569/1048576) (2391295/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4661/2048) (4863/1048576) (by norm_num) hx7
  have hc7 : (-1629071531/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-6445578593/10000000000) := cos_encl2 _ (4661/2048) (isub (-1629071531/2500000000) (-6445578593/10000000000) (imul_py (-810120901/1250000000) (-6480897509/10000000000) pt127.1 hd7.1 (by norm_num)) (imul_px (-8829729/2500000000) (8829729/2500000000) pt127.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (1896360387/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (7645637249/10000000000) := sin_encl2 _ (4661/2048) (iadd (1896360387/2500000000) (7645637249/10000000000) (imul_nn (475968653/625000000) (7615580349/10000000000) pt127.2 hd7.1 (by norm_num)) (imul_nx (-300569/100000000) (300569/100000000) pt127.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-2335302477/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-573117107/2500000000) := imul_px (-2335302477/10000000000) (-573117107/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (2697878089/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (548007723/2000000000) := imul_nn (2697878089/10000000000) (548007723/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (10435179507/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (10661612181/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (25207547699/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (6353844787/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2801891/8388608) := rpow_mid 8 (by norm_num) rp204 rp205 h1 h2
  have hx8 : (636249/262144) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (638887/262144) := imul_nn (636249/262144) (638887/262144) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4981/2048) (1319/262144) (by norm_num) hx8
  have hc8 : (-3809945127/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1888559999/2500000000) := cos_encl2 _ (4981/2048) (isub (-3809945127/5000000000) (-1888559999/2500000000) (imul_py (-3793556573/5000000000) (-474188569/625000000) pt128.1 hd8.1 (by norm_num)) (imul_px (-8194277/2500000000) (8194277/2500000000) pt128.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3238006183/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (102381957/156250000) := sin_encl2 _ (4981/2048) (iadd (3238006183/5000000000) (102381957/156250000) (imul_nn (814273447/1250000000) (3257135019/5000000000) pt128.2 hd8.1 (by norm_num)) (imul_nx (-3817521/1000000000) (3817521/1000000000) pt128.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2545130483/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2502787853/10000000000) := imul_px (-2545130483/10000000000) (-2502787853/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (2145561313/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (547147911/2500000000) := imul_nn (2145561313/10000000000) (547147911/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (7705126/9765625) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1019853041/1250000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (6838277253/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (3450496349/1250000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (1316577/4194304) := rpow_mid 9 (by norm_num) rp206 rp207 h1 h2
  have hx9 : (2689149/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2700163/1048576) := imul_nn (2689149/1048576) (2700163/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5263/2048) (5507/1048576) (by norm_num) hx9
  have hc9 : (-8437872551/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4190459287/5000000000) := cos_encl2 _ (5263/2048) (isub (-8437872551/10000000000) (-4190459287/5000000000) (imul_py (-8409453551/10000000000) (-4204668787/5000000000) pt129.1 hd9.1 (by norm_num)) (imul_px (-28419/10000000) (28419/10000000) pt129.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (1073392081/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (5455365991/10000000000) := sin_encl2 _ (5263/2048) (iadd (1073392081/2000000000) (5455365991/10000000000) (imul_nn (1352781471/2500000000) (10568751/19531250) pt129.2 hd9.1 (by norm_num)) (imul_nx (-44165479/10000000000) (44165479/10000000000) pt129.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2648617967/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1304127473/5000000000) := imul_px (-2648617967/10000000000) (-1304127473/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (52195953/312500000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (856209921/5000000000) := imul_nn (52195953/312500000) (856209921/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (5241431057/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2775284691/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (7255844877/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (14658195317/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2490843/8388608) := rpow_mid 10 (by norm_num) rp208 rp209 h1 h2
  have hx10 : (2817943/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2829417/1048576) := imul_nn (2817943/1048576) (2829417/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5515/2048) (5737/1048576) (by norm_num) hx10
  have hc10 : (-9033759399/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8986154621/10000000000) := cos_encl2 _ (5515/2048) (isub (-9033759399/10000000000) (-8986154621/10000000000) (imul_py (-4505012219/5000000000) (-4504944791/5000000000) pt130.1 hd10.1 (by norm_num)) (imul_px (-23734961/10000000000) (23734961/10000000000) pt130.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (428877927/1000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (175497441/400000000) := sin_encl2 _ (5515/2048) (iadd (428877927/1000000000) (175497441/400000000) (imul_nn (2169037591/5000000000) (4338140113/10000000000) pt130.2 hd10.1 (by norm_num)) (imul_nx (-6161989/1250000000) (6161989/1250000000) pt130.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2682408853/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2644378563/10000000000) := imul_px (-2682408853/10000000000) (-2644378563/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1262069977/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (651384253/5000000000) := imul_nn (1262069977/10000000000) (651384253/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (639755551/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2906190819/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (6057089897/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1530957957/500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4737489/16777216) := rpow_mid 11 (by norm_num) rp210 rp211 h1 h2
  have hx11 : (1467149/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1473267/524288) := imul_nn (1467149/524288) (1473267/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5743/2048) (3059/524288) (by norm_num) hx11
  have hc11 : (-4727760653/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-9416732433/10000000000) := cos_encl2 _ (5743/2048) (isub (-4727760653/5000000000) (-9416732433/10000000000) (imul_py (-4718103589/5000000000) (-9436046561/10000000000) pt131.1 hd11.1 (by norm_num)) (imul_px (-1207133/625000000) (1207133/625000000) pt131.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (3255173459/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (3365342407/10000000000) := sin_encl2 _ (5743/2048) (iadd (3255173459/10000000000) (3365342407/10000000000) (imul_nn (2586117/7812500) (1655143053/5000000000) pt131.2 hd11.1 (by norm_num)) (imul_nx (-55056301/10000000000) (55056301/10000000000) pt131.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-534003117/2000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1317134529/5000000000) := imul_px (-534003117/2000000000) (-1317134529/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (455306699/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (475146551/5000000000) := imul_nn (455306699/5000000000) (475146551/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (-110993381/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (271921761/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (31196062883/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (15784726121/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2262511/8388608) := rpow_mid 12 (by norm_num) rp212 rp213 h1 h2
  have hx12 : (3041239/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (3053609/1048576) := imul_nn (3041239/1048576) (3053609/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (93/32) (6185/1048576) (by norm_num) hx12
  have hc12 : (-243452471/250000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-971042199/1000000000) := cos_encl2 _ (93/32) (isub (-243452471/250000000) (-971042199/1000000000) (imul_py (-4862172499/5000000000) (-1215521979/1250000000) pt132.1 hd12.1 (by norm_num)) (imul_px (-6876921/5000000000) (6876921/5000000000) pt132.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (284295337/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (2389120887/10000000000) := sin_encl2 _ (93/32) (iadd (284295337/1250000000) (2389120887/10000000000) (imul_nn (2331721509/10000000000) (1165881037/5000000000) pt132.2 hd12.1 (by norm_num)) (imul_nx (-57358813/10000000000) (57358813/10000000000) pt132.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-1313242659/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2593718309/10000000000) := imul_px (-1313242659/5000000000) (-2593718309/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (121499481/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (644375359/10000000000) := imul_nn (121499481/2000000000) (644375359/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-2737478699/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-580449137/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (993861259/312500000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (32213827601/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4337995/16777216) := rpow_mid 13 (by norm_num) rp214 rp215 h1 h2
  have hx13 : (1569601/524288) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1576127/524288) := imul_nn (1569601/524288) (1576127/524288) hT hL13 (by norm_num)
  have hd13 := dtrig _ (3) (3263/524288) (by norm_num) hx13
  have hc13 : (-9908707823/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9890950377/10000000000) := cos_encl2 _ (3) (isub (-9908707823/10000000000) (-9890950377/10000000000) (imul_py (-9899924967/10000000000) (-9899733233/10000000000) pt133.1 hd13.1 (by norm_num)) (imul_px (-1097857/1250000000) (1097857/1250000000) pt133.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (1349558797/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (1472814033/10000000000) := sin_encl2 _ (3) (iadd (1349558797/10000000000) (1472814033/10000000000) (imul_nn (1411172749/10000000000) (1411200081/10000000000) pt133.2 hd13.1 (by norm_num)) (imul_nx (-481359/78125000) (481359/78125000) pt133.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2562041581/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2531951653/10000000000) := imul_px (-2562041581/10000000000) (-2531951653/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (34546909/1000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (380817647/10000000000) := imul_nn (34546909/1000000000) (380817647/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-132488007/250000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-4853748201/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (16074514689/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (127322833/39062500) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4171735/16777216) := rpow_mid 14 (by norm_num) rp216 rp217 h1 h2
  have hx14 : (1614915/524288) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1621437/524288) := imul_nn (1614915/524288) (1621437/524288) hT hL14 (by norm_num)
  have hd14 := dtrig _ (6321/2048) (3261/524288) (by norm_num) hx14
  have hc14 : (-1997643301/2000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-4990582117/5000000000) := cos_encl2 _ (6321/2048) (isub (-1997643301/2000000000) (-4990582117/5000000000) (imul_py (-499239347/500000000) (-9984593799/10000000000) pt134.1 hd14.1 (by norm_num)) (imul_px (-685913/2000000000) (685913/2000000000) pt134.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (24463713/500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (613492959/10000000000) := sin_encl2 _ (6321/2048) (iadd (24463713/500000000) (613492959/10000000000) (imul_nn (137844569/2500000000) (551388943/10000000000) pt134.2 hd14.1 (by norm_num)) (imul_nx (-3881501/625000000) (3881501/625000000) pt134.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-1241808903/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-2456407437/10000000000) := imul_px (-1241808903/5000000000) (-2456407437/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (120412499/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (152547959/10000000000) := imul_nn (120412499/10000000000) (152547959/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-3891569043/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-3655077819/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (32269441877/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (32747193207/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3980349/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4022683/16777216) := rpow_mid 15 (by norm_num) rp218 rp219 h1 h2
  have hx15 : (3314011/1048576) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (3327653/1048576) := imul_nn (3314011/1048576) (3327653/1048576) hT hL15 (by norm_num)
  have hd15 := dtrig _ (3243/1024) (6821/1048576) (by norm_num) hx15
  have hc15 : (-4999213279/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-9994910917/10000000000) := cos_encl2 _ (3243/1024) (isub (-4999213279/5000000000) (-9994910917/10000000000) (imul_py (-2499193623/2500000000) (-9996562983/10000000000) pt135.1 hd15.1 (by norm_num)) (imul_nx (-826033/5000000000) (826033/5000000000) pt135.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (-159498587/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-188933511/10000000000) := sin_encl2 _ (3243/1024) (iadd (-159498587/5000000000) (-188933511/10000000000) (imul_py (-25396803/1000000000) (-50792531/2000000000) pt135.2 hd15.1 (by norm_num)) (imul_nx (-8128643/1250000000) (8128643/1250000000) pt135.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-299666081/1250000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-2371265511/10000000000) := imul_px (-299666081/1250000000) (-2371265511/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-38243071/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-44823963/10000000000) := imul_px (-38243071/5000000000) (-44823963/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (-5090233367/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-9681421149/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (6438591147/2000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (8175592311/2500000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3846191/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3888079/16777216) := rpow_mid 16 (by norm_num) rp220 rp221 h1 h2
  have hx16 : (3393329/1048576) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3407055/1048576) := imul_nn (3393329/1048576) (3407055/1048576) hT hL16 (by norm_num)
  have hd16 := dtrig _ (6641/2048) (6863/1048576) (by norm_num) hx16
  have hc16 : (-1244444899/1250000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-4971068349/5000000000) := cos_encl2 _ (6641/2048) (isub (-1244444899/1250000000) (-4971068349/5000000000) (imul_py (-4974477247/5000000000) (-2487185349/2500000000) pt136.1 hd16.1 (by norm_num)) (imul_nx (-3302349/5000000000) (3302349/5000000000) pt136.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-537113659/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-235993139/2500000000) := sin_encl2 _ (6641/2048) (iadd (-537113659/5000000000) (-235993139/2500000000) (imul_py (-201822149/2000000000) (-1009089129/10000000000) pt136.2 hd16.1 (by norm_num)) (imul_nx (-65116573/10000000000) (65116573/10000000000) pt136.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-576794157/2500000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-2279243271/10000000000) := imul_px (-576794157/2500000000) (-2279243271/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (-248949569/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-216406509/10000000000) := imul_px (-248949569/10000000000) (-216406509/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (-6243821681/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-598033221/500000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (15972003083/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (6497192547/2000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3724291/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3765743/16777216) := rpow_mid 17 (by norm_num) rp226 rp227 h1 h2
  have hx17 : (3467411/1048576) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (3481453/1048576) := imul_nn (3467411/1048576) (3481453/1048576) hT hL17 (by norm_num)
  have hd17 := dtrig _ (3393/1024) (7021/1048576) (by norm_num) hx17
  have hc17 : (-4932047633/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-9840969751/10000000000) := cos_encl2 _ (3393/1024) (isub (-4932047633/5000000000) (-9840969751/10000000000) (imul_py (-492632147/500000000) (-9852422077/10000000000) pt137.1 hd17.1 (by norm_num)) (imul_nx (-5726163/5000000000) (5726163/5000000000) pt137.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-888179403/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-822189423/5000000000) := sin_encl2 _ (3393/1024) (iadd (-888179403/5000000000) (-822189423/5000000000) (imul_py (-1710387997/10000000000) (-342069931/2000000000) pt137.2 hd17.1 (by norm_num)) (imul_nx (-65970809/10000000000) (65970809/10000000000) pt137.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-2214053137/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-546137021/2500000000) := imul_px (-2214053137/10000000000) (-546137021/2500000000) hp17 hc17 (by norm_num)
  have hi17 : (-398713991/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-365027507/10000000000) := imul_px (-398713991/10000000000) (-365027507/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (-14701696499/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-1768151563/1250000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1261811687/400000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (8030233807/2500000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_nx (6630568361/10000000000) (217151523/312500000) hM hS17 (by norm_num)
  have e2 := imul_nn (3681927071/1000000000) (37641720971/10000000000) hT hI17 (by norm_num)
  have e3 := icmul (-37638903329/10000000000) (-9284329357/2500000000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (2905467871/5000000000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (7453252279/10000000000) := iadd (2905467871/5000000000) (7453252279/10000000000) (iadd (43449839071/10000000000) (44590569707/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-3445710117/2000000000) (-16510115219/10000000000) hT hS17 (by norm_num)
  have f2 := imul_py (-1897770099/1250000000) (-14786855707/10000000000) hM hI17 (by norm_num)
  have f3 := icmul (-6778137847/10000000000) (-6205467619/10000000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (3763772741/10000000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (272509171/500000000) := isub (3763772741/10000000000) (272509171/500000000) (isub (-1220847439/5000000000) (-1327954427/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (2905467871/5000000000)^2 ≤ PRe 17 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3763772741/10000000000)^2 ≤ PIm 17 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 17 σ t (135/256) (17/32) (75/64) (3765743/16777216) (2905467871/5000000000) (3763772741/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

theorem cover (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (93/80) ≤ t) (h4 : t ≤ (75/64)) : ZC σ t := by
  rcases le_total σ (67/128) with g1 | g1
  · 
    rcases le_total t (747/640) with g2 | g2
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
    rcases le_total t (747/640) with g5 | g5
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

theorem zeta_ne_zero_rect (s : ℂ) : (33/64) ≤ s.re → s.re ≤ (17/32) → (93/80) ≤ |s.im| → |s.im| ≤ (75/64) → riemannZeta s ≠ 0 := by
  intro h1 h2 h0 h3
  exact zeta_of_ZC s (by linarith) (by linarith) (cover s.re |s.im| h1 h2 h0 h3)

end RB_T120_c75
end EM

#print axioms EM.RB_T120_c75.zeta_ne_zero_rect
