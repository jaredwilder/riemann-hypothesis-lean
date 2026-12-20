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

namespace RB_T120_c77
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

theorem pt0 : ((6819926909/10000000000) ≤ Real.cos (105/128) ∧ Real.cos (105/128) ≤ (681992691/1000000000)) ∧ ((7313589881/10000000000) ≤ Real.sin (105/128) ∧ Real.sin (105/128) ≤ (3656794941/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (11831203/16777216) ≤ (((2:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (129/256) 129 256 (11831203/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 128 256 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((2672165247/10000000000) ≤ Real.cos (2663/2048) ∧ Real.cos (2663/2048) ≤ (20876291/78125000)) ∧ ((1204545641/1250000000) ≤ Real.sin (2663/2048) ∧ Real.sin (2663/2048) ≤ (9636365129/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (602803/1048576) ≤ (((3:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (129/256) 129 256 (602803/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 128 256 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((-697719391/10000000000) ≤ Real.cos (105/64) ∧ Real.cos (105/64) ≤ (-69771939/1000000000)) ∧ ((4987814843/5000000000) ≤ Real.sin (105/64) ∧ Real.sin (105/64) ≤ (9975629687/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (4171651/8388608) ≤ (((4:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (129/256) 129 256 (4171651/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 128 256 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-3278140421/10000000000) ≤ Real.cos (3901/2048) ∧ Real.cos (3901/2048) ≤ (-163907021/500000000)) ∧ ((2361855671/2500000000) ≤ Real.sin (3901/2048) ∧ Real.sin (3901/2048) ≤ (1889484537/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (3727987/8388608) ≤ (((5:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (129/256) 129 256 (3727987/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 128 256 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((-5225245083/10000000000) ≤ Real.cos (4343/2048) ∧ Real.cos (4343/2048) ≤ (-2612622541/5000000000)) ∧ ((1705248531/2000000000) ≤ Real.sin (4343/2048) ∧ Real.sin (4343/2048) ≤ (266445083/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (850187/2097152) ≤ (((6:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (129/256) 129 256 (850187/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 128 256 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-6686757089/10000000000) ≤ Real.cos (4717/2048) ∧ Real.cos (4717/2048) ≤ (-208961159/312500000)) ∧ ((148710833/200000000) ≤ Real.sin (4717/2048) ∧ Real.sin (4717/2048) ≤ (7435541651/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (6293171/16777216) ≤ (((7:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (129/256) 129 256 (6293171/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 128 256 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-3887338899/5000000000) ≤ Real.cos (5041/2048) ∧ Real.cos (5041/2048) ≤ (-7774677797/10000000000)) ∧ ((3144613853/5000000000) ≤ Real.sin (5041/2048) ∧ Real.sin (5041/2048) ≤ (6289227707/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (5883653/16777216) ≤ (((8:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (129/256) 129 256 (5883653/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 8 (by norm_num) (1/2) 128 256 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((-8571906579/10000000000) ≤ Real.cos (2663/1024) ∧ Real.cos (2663/1024) ≤ (-4285953289/5000000000)) ∧ ((5149992001/10000000000) ≤ Real.sin (2663/1024) ∧ Real.sin (2663/1024) ≤ (2574996001/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (5544609/16777216) ≤ (((9:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (129/256) 129 256 (5544609/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (699051/2097152) :=
  rpow_hi 9 (by norm_num) (1/2) 128 256 (699051/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((-4572562651/5000000000) ≤ Real.cos (5581/2048) ∧ Real.cos (5581/2048) ≤ (-9145125301/10000000000)) ∧ ((4045575757/10000000000) ≤ Real.sin (5581/2048) ∧ Real.sin (5581/2048) ≤ (2022787879/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (2628957/8388608) ≤ (((10:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (129/256) 129 256 (2628957/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (331589/1048576) :=
  rpow_hi 10 (by norm_num) (1/2) 128 256 (331589/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-954235921/1000000000) ≤ Real.cos (1453/512) ∧ Real.cos (1453/512) ≤ (-9542359209/10000000000)) ∧ ((598109713/2000000000) ≤ Real.sin (1453/512) ∧ Real.sin (1453/512) ≤ (1495274283/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (2505679/8388608) ≤ (((11:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (129/256) 129 256 (2505679/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5058523/16777216) :=
  rpow_hi 11 (by norm_num) (1/2) 128 256 (5058523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-9799323157/10000000000) ≤ Real.cos (6023/2048) ∧ Real.cos (6023/2048) ≤ (-2449830789/2500000000)) ∧ ((398661043/2000000000) ≤ Real.sin (6023/2048) ∧ Real.sin (6023/2048) ≤ (15572697/78125000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (4796379/16777216) ≤ (((12:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (129/256) 129 256 (4796379/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (151349/524288) :=
  rpow_hi 12 (by norm_num) (1/2) 128 256 (151349/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-4971963729/5000000000) ≤ Real.cos (6217/2048) ∧ Real.cos (6217/2048) ≤ (-9943927457/10000000000)) ∧ ((1057500221/10000000000) ≤ Real.sin (6217/2048) ∧ Real.sin (6217/2048) ≤ (528750111/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (4606771/16777216) ≤ (((13:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (129/256) 129 256 (4606771/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4653165/16777216) :=
  rpow_hi 13 (by norm_num) (1/2) 128 256 (4653165/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((-9998369679/10000000000) ≤ Real.cos (6397/2048) ∧ Real.cos (6397/2048) ≤ (-4999184839/5000000000)) ∧ ((4514129/250000000) ≤ Real.sin (6397/2048) ∧ Real.sin (6397/2048) ≤ (180565161/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (4437911/16777216) ≤ (((14:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 14 (by norm_num) (129/256) 129 256 (4437911/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2241951/8388608) :=
  rpow_hi 14 (by norm_num) (1/2) 128 256 (2241951/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((-9979854743/10000000000) ≤ Real.cos (1641/512) ∧ Real.cos (1641/512) ≤ (-4989927371/5000000000)) ∧ ((-634428347/10000000000) ≤ Real.sin (1641/512) ∧ Real.sin (1641/512) ≤ (-317214173/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (2143137/8388608) ≤ (((15:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 15 (by norm_num) (129/256) 129 256 (2143137/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4331861/16777216) :=
  rpow_hi 15 (by norm_num) (1/2) 128 256 (4331861/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((-2475489161/2500000000) ≤ Real.cos (6721/2048) ∧ Real.cos (6721/2048) ≤ (-9901956643/10000000000)) ∧ ((-1396873161/10000000000) ≤ Real.sin (6721/2048) ∧ Real.sin (6721/2048) ≤ (-34921829/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (4149121/16777216) ≤ (((16:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 16 (by norm_num) (129/256) 129 256 (4149121/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((16:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2097153/8388608) :=
  rpow_hi 16 (by norm_num) (1/2) 128 256 (2097153/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((-9776282443/10000000000) ≤ Real.cos (1717/512) ∧ Real.cos (1717/512) ≤ (-4888141221/5000000000)) ∧ ((-525850597/2500000000) ≤ Real.sin (1717/512) ∧ Real.sin (1717/512) ≤ (-2103402387/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (4024285/16777216) ≤ (((17:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 17 (by norm_num) (129/256) 129 256 (4024285/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((17:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4069075/16777216) :=
  rpow_hi 17 (by norm_num) (1/2) 128 256 (4069075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((-9612470573/10000000000) ≤ Real.cos (3503/1024) ∧ Real.cos (3503/1024) ≤ (-2403117643/2500000000)) ∧ ((-2756884019/10000000000) ≤ Real.sin (3503/1024) ∧ Real.sin (3503/1024) ≤ (-1378442009/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (3910029/16777216) ≤ (((18:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 18 (by norm_num) (129/256) 129 256 (3910029/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((18:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1977215/8388608) :=
  rpow_hi 18 (by norm_num) (1/2) 128 256 (1977215/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((-9416589131/10000000000) ≤ Real.cos (7137/2048) ∧ Real.cos (7137/2048) ≤ (-941658913/1000000000)) ∧ ((-134627481/400000000) ≤ Real.sin (7137/2048) ∧ Real.sin (7137/2048) ≤ (-210355439/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (3804939/16777216) ≤ (((19:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 19 (by norm_num) (129/256) 129 256 (3804939/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((19:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (15035/65536) :=
  rpow_hi 19 (by norm_num) (1/2) 128 256 (15035/65536) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((-9193757099/10000000000) ≤ Real.cos (3631/1024) ∧ Real.cos (3631/1024) ≤ (-4596878549/5000000000)) ∧ ((-3933806099/10000000000) ≤ Real.sin (3631/1024) ∧ Real.sin (3631/1024) ≤ (-1966903049/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (3707853/16777216) ≤ (((20:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 20 (by norm_num) (129/256) 129 256 (3707853/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((20:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1875751/8388608) :=
  rpow_hi 20 (by norm_num) (1/2) 128 256 (1875751/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((-8951971419/10000000000) ≤ Real.cos (1845/512) ∧ Real.cos (1845/512) ≤ (-4475985709/5000000000)) ∧ ((-891340737/2000000000) ≤ Real.sin (1845/512) ∧ Real.sin (1845/512) ≤ (-1114175921/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp58 : (904451/4194304) ≤ (((21:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 21 (by norm_num) (129/256) 129 256 (904451/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((21:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3661091/16777216) :=
  rpow_hi 21 (by norm_num) (1/2) 128 256 (3661091/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt60 : ((-271642843/312500000) ≤ Real.cos (7493/2048) ∧ Real.cos (7493/2048) ≤ (-347702839/400000000)) ∧ ((-2471801461/5000000000) ≤ Real.sin (7493/2048) ∧ Real.sin (7493/2048) ≤ (-4943602921/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp61 : (3533983/16777216) ≤ (((22:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 22 (by norm_num) (129/256) 129 256 (3533983/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((22:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3576917/16777216) :=
  rpow_hi 22 (by norm_num) (1/2) 128 256 (3576917/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt63 : ((-2105635841/2500000000) ≤ Real.cos (475/128) ∧ Real.cos (475/128) ≤ (-8422543363/10000000000)) ∧ ((-2695401793/5000000000) ≤ Real.sin (475/128) ∧ Real.sin (475/128) ≤ (-1078160717/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp64 : (3455703/16777216) ≤ (((23:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 23 (by norm_num) (129/256) 129 256 (3455703/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((23:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1749147/8388608) :=
  rpow_hi 23 (by norm_num) (1/2) 128 256 (1749147/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt66 : ((-4069025919/5000000000) ≤ Real.cos (963/256) ∧ Real.cos (963/256) ≤ (-8138051837/10000000000)) ∧ ((-5811377831/10000000000) ≤ Real.sin (963/256) ∧ Real.sin (963/256) ≤ (-581137783/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp67 : (3382381/16777216) ≤ (((24:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 24 (by norm_num) (129/256) 129 256 (3382381/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((24:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3424637/16777216) :=
  rpow_hi 24 (by norm_num) (1/2) 128 256 (3424637/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt69 : ((-7847733729/10000000000) ≤ Real.cos (7803/2048) ∧ Real.cos (7803/2048) ≤ (-245241679/312500000)) ∧ ((-247913131/400000000) ≤ Real.sin (7803/2048) ∧ Real.sin (7803/2048) ≤ (-3098914137/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp70 : (1656757/8388608) ≤ (((25:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 25 (by norm_num) (129/256) 129 256 (1656757/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (((25:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1677723/8388608) :=
  rpow_hi 25 (by norm_num) (1/2) 128 256 (1677723/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt72 : ((-1887974581/2500000000) ≤ Real.cos (3949/1024) ∧ Real.cos (3949/1024) ≤ (-7551898323/10000000000)) ∧ ((-3277530767/5000000000) ≤ Real.sin (3949/1024) ∧ Real.sin (3949/1024) ≤ (-6555061533/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp73 : (1624335/8388608) ≤ (((26:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 26 (by norm_num) (129/256) 129 256 (1624335/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((26:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3290285/16777216) :=
  rpow_hi 26 (by norm_num) (1/2) 128 256 (3290285/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt75 : ((-362663771/500000000) ≤ Real.cos (7989/2048) ∧ Real.cos (7989/2048) ≤ (-7253275419/10000000000)) ∧ ((-6884039199/10000000000) ≤ Real.sin (7989/2048) ∧ Real.sin (7989/2048) ≤ (-3442019599/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp76 : (199217/1048576) ≤ (((27:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 27 (by norm_num) (129/256) 129 256 (199217/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (((27:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3228779/16777216) :=
  rpow_hi 27 (by norm_num) (1/2) 128 256 (3228779/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt78 : ((-1390174599/2000000000) ≤ Real.cos (8077/2048) ∧ Real.cos (8077/2048) ≤ (-3475436497/5000000000)) ∧ ((-1797313353/2500000000) ≤ Real.sin (8077/2048) ∧ Real.sin (8077/2048) ≤ (-7189253411/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp79 : (3129591/16777216) ≤ (((28:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 28 (by norm_num) (129/256) 129 256 (3129591/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (((28:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1585299/8388608) :=
  rpow_hi 28 (by norm_num) (1/2) 128 256 (1585299/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt81 : ((-3323295357/5000000000) ≤ Real.cos (4081/1024) ∧ Real.cos (4081/1024) ≤ (-6646590713/10000000000)) ∧ ((-3735733927/5000000000) ≤ Real.sin (4081/1024) ∧ Real.sin (4081/1024) ≤ (-7471467853/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp82 : (1537369/8388608) ≤ (((29:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 29 (by norm_num) (129/256) 129 256 (1537369/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (((29:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3115453/16777216) :=
  rpow_hi 29 (by norm_num) (1/2) 128 256 (3115453/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt84 : ((-6338417199/10000000000) ≤ Real.cos (8245/2048) ∧ Real.cos (8245/2048) ≤ (-3169208599/5000000000)) ∧ ((-3867313907/5000000000) ≤ Real.sin (8245/2048) ∧ Real.sin (8245/2048) ≤ (-7734627813/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp85 : (3022657/16777216) ≤ (((30:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 30 (by norm_num) (129/256) 129 256 (3022657/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (((30:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3063089/16777216) :=
  rpow_hi 30 (by norm_num) (1/2) 128 256 (3063089/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt87 : ((-754427357/1250000000) ≤ Real.cos (2081/512) ∧ Real.cos (2081/512) ≤ (-1207083771/2000000000)) ∧ ((-398665647/500000000) ≤ Real.sin (2081/512) ∧ Real.sin (2081/512) ≤ (-7973312939/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp88 : (743281/4194304) ≤ (((31:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 31 (by norm_num) (129/256) 129 256 (743281/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (((31:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3013279/16777216) :=
  rpow_hi 31 (by norm_num) (1/2) 128 256 (3013279/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt90 : ((-1432861579/2500000000) ≤ Real.cos (8401/2048) ∧ Real.cos (8401/2048) ≤ (-1146289263/2000000000)) ∧ ((-8194542277/10000000000) ≤ Real.sin (8401/2048) ∧ Real.sin (8401/2048) ≤ (-2048635569/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp91 : (2925937/16777216) ≤ (((32:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 32 (by norm_num) (129/256) 129 256 (2925937/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (((32:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2965823/16777216) :=
  rpow_hi 32 (by norm_num) (1/2) 128 256 (2965823/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt93 : ((-2713788741/5000000000) ≤ Real.cos (2119/512) ∧ Real.cos (2119/512) ≤ (-5427577481/10000000000)) ∧ ((-524930809/625000000) ≤ Real.sin (2119/512) ∧ Real.sin (2119/512) ≤ (-8398892943/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp94 : (1440459/8388608) ≤ (((33:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 33 (by norm_num) (129/256) 129 256 (1440459/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (((33:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2920541/16777216) :=
  rpow_hi 33 (by norm_num) (1/2) 128 256 (2920541/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt96 : ((-5129010929/10000000000) ≤ Real.cos (2137/512) ∧ Real.cos (2137/512) ≤ (-320563183/625000000)) ∧ ((-858447709/1000000000) ≤ Real.sin (2137/512) ∧ Real.sin (2137/512) ≤ (-8584477089/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp97 : (177369/1048576) ≤ (((34:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 34 (by norm_num) (129/256) 129 256 (177369/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (((34:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2877271/16777216) :=
  rpow_hi 34 (by norm_num) (1/2) 128 256 (2877271/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt99 : ((-4832657617/10000000000) ≤ Real.cos (4309/1024) ∧ Real.cos (4309/1024) ≤ (-302041101/625000000)) ∧ ((-350189481/400000000) ≤ Real.sin (4309/1024) ∧ Real.sin (4309/1024) ≤ (-68396383/78125000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp100 : (174797/1048576) ≤ (((35:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 35 (by norm_num) (129/256) 129 256 (174797/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (((35:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1417935/8388608) :=
  rpow_hi 35 (by norm_num) (1/2) 128 256 (1417935/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt102 : ((-2269681383/5000000000) ≤ Real.cos (4343/1024) ∧ Real.cos (4343/1024) ≤ (-907872553/2000000000)) ∧ ((-8910341503/10000000000) ≤ Real.sin (4343/1024) ∧ Real.sin (4343/1024) ≤ (-4455170751/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp103 : (2757331/16777216) ≤ (((36:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 36 (by norm_num) (129/256) 129 256 (2757331/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (((36:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2796205/16777216) :=
  rpow_hi 36 (by norm_num) (1/2) 128 256 (2796205/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt105 : ((-849097079/2000000000) ≤ Real.cos (8753/2048) ∧ Real.cos (8753/2048) ≤ (-2122742697/5000000000)) ∧ ((-9054051787/10000000000) ≤ Real.sin (8753/2048) ∧ Real.sin (8753/2048) ≤ (-4527025893/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp106 : (679881/4194304) ≤ (((37:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 37 (by norm_num) (129/256) 129 256 (679881/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp107 : (((37:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (172385/1048576) :=
  rpow_hi 37 (by norm_num) (1/2) 128 256 (172385/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt108 : ((-494504437/1250000000) ≤ Real.cos (4409/1024) ∧ Real.cos (4409/1024) ≤ (-791207099/2000000000)) ∧ ((-4592106901/5000000000) ≤ Real.sin (4409/1024) ∧ Real.sin (4409/1024) ≤ (-9184213801/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp109 : (1341611/8388608) ≤ (((38:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 38 (by norm_num) (129/256) 129 256 (1341611/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (((38:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1360813/8388608) :=
  rpow_hi 38 (by norm_num) (1/2) 128 256 (1360813/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt111 : ((-919056891/2500000000) ≤ Real.cos (555/128) ∧ Real.cos (555/128) ≤ (-3676227563/10000000000)) ∧ ((-4649875023/5000000000) ≤ Real.sin (555/128) ∧ Real.sin (555/128) ≤ (-1859950009/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp112 : (1324165/8388608) ≤ (((39:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 39 (by norm_num) (129/256) 129 256 (1324165/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (((39:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2686507/16777216) :=
  rpow_hi 39 (by norm_num) (1/2) 128 256 (2686507/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt114 : ((-424131337/1250000000) ≤ Real.cos (4471/1024) ∧ Real.cos (4471/1024) ≤ (-678610139/2000000000)) ∧ ((-1175845487/1250000000) ≤ Real.sin (4471/1024) ∧ Real.sin (4471/1024) ≤ (-1881352779/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp115 : (1307379/8388608) ≤ (((40:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 40 (by norm_num) (129/256) 129 256 (1307379/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp116 : (((40:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2652713/16777216) :=
  rpow_hi 40 (by norm_num) (1/2) 128 256 (2652713/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt117 : ((-194752831/625000000) ≤ Real.cos (4501/1024) ∧ Real.cos (4501/1024) ≤ (-623209059/2000000000)) ∧ ((-4751059401/5000000000) ≤ Real.sin (4501/1024) ∧ Real.sin (4501/1024) ≤ (-9502118801/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp118 : (322803/2097152) ≤ (((41:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 41 (by norm_num) (129/256) 129 256 (322803/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp119 : (((41:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2620163/16777216) :=
  rpow_hi 41 (by norm_num) (1/2) 128 256 (2620163/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt120 : ((-142286439/500000000) ≤ Real.cos (2265/512) ∧ Real.cos (2265/512) ≤ (-2845728779/10000000000)) ∧ ((-9586544097/10000000000) ≤ Real.sin (2265/512) ∧ Real.sin (2265/512) ≤ (-299579503/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp121 : (318907/2097152) ≤ (((42:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 42 (by norm_num) (129/256) 129 256 (318907/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp122 : (((42:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2588783/16777216) :=
  rpow_hi 42 (by norm_num) (1/2) 128 256 (2588783/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt123 : ((-2577848119/10000000000) ≤ Real.cos (9117/2048) ∧ Real.cos (9117/2048) ≤ (-1288924059/5000000000)) ∧ ((-193240471/200000000) ≤ Real.sin (9117/2048) ∧ Real.sin (9117/2048) ≤ (-9662023549/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp124 : (78787/524288) ≤ (((43:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 43 (by norm_num) (129/256) 129 256 (78787/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp125 : (((43:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (319813/2097152) :=
  rpow_hi 43 (by norm_num) (1/2) 128 256 (319813/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt126 : ((-2312721441/10000000000) ≤ Real.cos (9173/2048) ∧ Real.cos (9173/2048) ≤ (-14454509/62500000)) ∧ ((-2432222743/2500000000) ≤ Real.sin (9173/2048) ∧ Real.sin (9173/2048) ≤ (-9728890971/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp127 : (2492145/16777216) ≤ (((44:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 44 (by norm_num) (129/256) 129 256 (2492145/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp128 : (((44:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2529263/16777216) :=
  rpow_hi 44 (by norm_num) (1/2) 128 256 (2529263/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt129 : ((-1027711891/5000000000) ≤ Real.cos (9227/2048) ∧ Real.cos (9227/2048) ≤ (-2055423781/10000000000)) ∧ ((-9786482161/10000000000) ≤ Real.sin (9227/2048) ∧ Real.sin (9227/2048) ≤ (-122331027/125000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp130 : (2464083/16777216) ≤ (((45:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 45 (by norm_num) (129/256) 129 256 (2464083/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp131 : (((45:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1250501/8388608) :=
  rpow_hi 45 (by norm_num) (1/2) 128 256 (1250501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt132 : ((-898348609/5000000000) ≤ Real.cos (9281/2048) ∧ Real.cos (9281/2048) ≤ (-1796697217/10000000000)) ∧ ((-4918634951/5000000000) ≤ Real.sin (9281/2048) ∧ Real.sin (9281/2048) ≤ (-9837269901/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp133 : (2436943/16777216) ≤ (((46:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 46 (by norm_num) (129/256) 129 256 (2436943/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp134 : (((46:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (618417/4194304) :=
  rpow_hi 46 (by norm_num) (1/2) 128 256 (618417/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt135 : ((-193296313/1250000000) ≤ Real.cos (9333/2048) ∧ Real.cos (9333/2048) ≤ (-1546370503/10000000000)) ∧ ((-9879713471/10000000000) ≤ Real.sin (9333/2048) ∧ Real.sin (9333/2048) ≤ (-987971347/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp136 : (602669/4194304) ≤ (((47:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 47 (by norm_num) (129/256) 129 256 (602669/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp137 : (((47:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2447211/16777216) :=
  rpow_hi 47 (by norm_num) (1/2) 128 256 (2447211/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt138 : ((-649944231/5000000000) ≤ Real.cos (1173/256) ∧ Real.cos (1173/256) ≤ (-1299888461/10000000000)) ∧ ((-4957577281/5000000000) ≤ Real.sin (1173/256) ∧ Real.sin (1173/256) ≤ (-9915154561/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp139 : (2385237/16777216) ≤ (((48:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 48 (by norm_num) (129/256) 129 256 (2385237/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp140 : (((48:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2421585/16777216) :=
  rpow_hi 48 (by norm_num) (1/2) 128 256 (2421585/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt141 : ((-132181991/1250000000) ≤ Real.cos (4717/1024) ∧ Real.cos (4717/1024) ≤ (-1057455927/10000000000)) ∧ ((-9943932169/10000000000) ≤ Real.sin (4717/1024) ∧ Real.sin (4717/1024) ≤ (-1242991521/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp142 : (1180291/8388608) ≤ (((49:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 49 (by norm_num) (129/256) 129 256 (1180291/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp143 : (((49:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (599187/4194304) :=
  rpow_hi 49 (by norm_num) (1/2) 128 256 (599187/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt144 : ((-204814907/2500000000) ≤ Real.cos (9483/2048) ∧ Real.cos (9483/2048) ≤ (-819259627/10000000000)) ∧ ((-4983192091/5000000000) ≤ Real.sin (9483/2048) ∧ Real.sin (9483/2048) ≤ (-9966384181/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp145 : (73021/524288) ≤ (((50:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 50 (by norm_num) (129/256) 129 256 (73021/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp146 : (((50:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2372659/16777216) :=
  rpow_hi 50 (by norm_num) (1/2) 128 256 (2372659/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt147 : ((-292734439/5000000000) ≤ Real.cos (9531/2048) ∧ Real.cos (9531/2048) ≤ (-585468877/10000000000)) ∧ ((-4991423299/5000000000) ≤ Real.sin (9531/2048) ∧ Real.sin (9531/2048) ≤ (-9982846597/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp148 : (2313471/16777216) ≤ (((51:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 51 (by norm_num) (129/256) 129 256 (2313471/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp149 : (((51:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2349283/16777216) :=
  rpow_hi 51 (by norm_num) (1/2) 128 256 (2349283/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt150 : ((-35623629/1000000000) ≤ Real.cos (4789/1024) ∧ Real.cos (4789/1024) ≤ (-356236289/10000000000)) ∧ ((-9993652771/10000000000) ≤ Real.sin (4789/1024) ∧ Real.sin (4789/1024) ≤ (-999365277/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp151 : (2290945/16777216) ≤ (((52:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 52 (by norm_num) (129/256) 129 256 (2290945/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp152 : (((52:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (290823/2097152) :=
  rpow_hi 52 (by norm_num) (1/2) 128 256 (290823/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt153 : ((-131698497/10000000000) ≤ Real.cos (1203/256) ∧ Real.cos (1203/256) ≤ (-2057789/156250000)) ∧ ((-4999566369/5000000000) ≤ Real.sin (1203/256) ∧ Real.sin (1203/256) ≤ (-9999132737/10000000000)) :=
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

theorem rp244 : (4689/32768) ≤ (((46:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 46 (by norm_num) (65/128) 130 256 (4689/32768) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp245 : (((46:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (609237/4194304) :=
  rpow_hi 46 (by norm_num) (129/256) 129 256 (609237/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp246 : (593673/4194304) ≤ (((47:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 47 (by norm_num) (65/128) 130 256 (593673/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp247 : (((47:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2410681/16777216) :=
  rpow_hi 47 (by norm_num) (129/256) 129 256 (2410681/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt248 : ((6794889499/10000000000) ≤ Real.cos (1687/2048) ∧ Real.cos (1687/2048) ≤ (13589779/20000000)) ∧ ((1834214353/2500000000) ≤ Real.sin (1687/2048) ∧ Real.sin (1687/2048) ≤ (7336857413/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt249 : ((2620369131/10000000000) ≤ Real.cos (1337/1024) ∧ Real.cos (1337/1024) ≤ (655092283/2500000000)) ∧ ((9650578511/10000000000) ≤ Real.sin (1337/1024) ∧ Real.sin (1337/1024) ≤ (603161157/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt250 : ((-765895339/10000000000) ≤ Real.cos (1687/1024) ∧ Real.cos (1687/1024) ≤ (-382947669/5000000000)) ∧ ((4985313539/5000000000) ≤ Real.sin (1687/1024) ∧ Real.sin (1687/1024) ≤ (9970627079/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt251 : ((-167592381/500000000) ≤ Real.cos (3917/2048) ∧ Real.cos (3917/2048) ≤ (-3351847619/10000000000)) ∧ ((4710762081/5000000000) ≤ Real.sin (3917/2048) ∧ Real.sin (3917/2048) ≤ (9421524163/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt252 : ((-5295838729/10000000000) ≤ Real.cos (545/256) ∧ Real.cos (545/256) ≤ (-661979841/1250000000)) ∧ ((8482575797/10000000000) ≤ Real.sin (545/256) ∧ Real.sin (545/256) ≤ (4241287899/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt253 : ((-422215651/625000000) ≤ Real.cos (37/16) ∧ Real.cos (37/16) ≤ (-1351090083/2000000000)) ∧ ((7373187213/10000000000) ≤ Real.sin (37/16) ∧ Real.sin (37/16) ≤ (3686593607/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt254 : ((-7835724339/10000000000) ≤ Real.cos (5061/2048) ∧ Real.cos (5061/2048) ≤ (-3917862169/5000000000)) ∧ ((6213004433/10000000000) ≤ Real.sin (5061/2048) ∧ Real.sin (5061/2048) ≤ (3106502217/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt255 : ((-2156065639/2500000000) ≤ Real.cos (5347/2048) ∧ Real.cos (5347/2048) ≤ (-1724852511/2000000000)) ∧ ((202473091/400000000) ≤ Real.sin (5347/2048) ∧ Real.sin (5347/2048) ≤ (1265456819/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt256 : ((-4594990679/5000000000) ≤ Real.cos (1401/512) ∧ Real.cos (1401/512) ≤ (-9189981357/10000000000)) ∧ ((1971309377/5000000000) ≤ Real.sin (1401/512) ∧ Real.sin (1401/512) ≤ (788523751/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt257 : ((-2394187171/2500000000) ≤ Real.cos (1459/512) ∧ Real.cos (1459/512) ≤ (-9576748683/10000000000)) ∧ ((143926063/500000000) ≤ Real.sin (1459/512) ∧ Real.sin (1459/512) ≤ (2878521261/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt258 : ((-9822008809/10000000000) ≤ Real.cos (6047/2048) ∧ Real.cos (6047/2048) ≤ (-1227751101/1250000000)) ∧ ((939167579/5000000000) ≤ Real.sin (6047/2048) ∧ Real.sin (6047/2048) ≤ (1878335159/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt259 : ((-1991219041/2000000000) ≤ Real.cos (3121/1024) ∧ Real.cos (3121/1024) ≤ (-2489023801/2500000000)) ∧ ((468019307/5000000000) ≤ Real.sin (3121/1024) ∧ Real.sin (3121/1024) ≤ (187207723/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt260 : ((-9999828861/10000000000) ≤ Real.cos (3211/1024) ∧ Real.cos (3211/1024) ≤ (-499991443/500000000)) ∧ ((58504327/10000000000) ≤ Real.sin (3211/1024) ∧ Real.sin (3211/1024) ≤ (7313041/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt261 : ((-1246374559/1250000000) ≤ Real.cos (3295/1024) ∧ Real.cos (3295/1024) ≤ (-9970996471/10000000000)) ∧ ((-761071193/10000000000) ≤ Real.sin (3295/1024) ∧ Real.sin (3295/1024) ≤ (-95133899/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt262 : ((-2470856359/2500000000) ≤ Real.cos (6747/2048) ∧ Real.cos (6747/2048) ≤ (-1976685087/2000000000)) ∧ ((-380616413/2500000000) ≤ Real.sin (6747/2048) ∧ Real.sin (6747/2048) ≤ (-1522465651/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt263 : ((-4873851631/5000000000) ≤ Real.cos (6895/2048) ∧ Real.cos (6895/2048) ≤ (-9747703261/10000000000)) ∧ ((-174383/781250) ≤ Real.sin (6895/2048) ∧ Real.sin (6895/2048) ≤ (-2232102399/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt264 : ((-1914776321/2000000000) ≤ Real.cos (3517/1024) ∧ Real.cos (3517/1024) ≤ (-2393470401/2500000000)) ∧ ((-2888042767/10000000000) ≤ Real.sin (3517/1024) ∧ Real.sin (3517/1024) ≤ (-1444021383/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt265 : ((-374719521/400000000) ≤ Real.cos (3583/1024) ∧ Real.cos (3583/1024) ≤ (-1170998503/1250000000)) ∧ ((-3498685521/10000000000) ≤ Real.sin (3583/1024) ∧ Real.sin (3583/1024) ≤ (-43733569/125000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt266 : ((-9139117033/10000000000) ≤ Real.cos (3645/1024) ∧ Real.cos (3645/1024) ≤ (-1142389629/1250000000)) ∧ ((-63423913/156250000) ≤ Real.sin (3645/1024) ∧ Real.sin (3645/1024) ≤ (-4059130431/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt267 : ((-4443984221/5000000000) ≤ Real.cos (7409/2048) ∧ Real.cos (7409/2048) ≤ (-8887968441/10000000000)) ∧ ((-4583013963/10000000000) ≤ Real.sin (7409/2048) ∧ Real.sin (7409/2048) ≤ (-2291506981/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt268 : ((-4310849833/5000000000) ≤ Real.cos (3761/1024) ∧ Real.cos (3761/1024) ≤ (-1724339933/2000000000)) ∧ ((-5066191359/10000000000) ≤ Real.sin (3761/1024) ∧ Real.sin (3761/1024) ≤ (-2533095679/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt269 : ((-8339982533/10000000000) ≤ Real.cos (7631/2048) ∧ Real.cos (7631/2048) ≤ (-2084995633/2500000000)) ∧ ((-1379417707/2500000000) ≤ Real.sin (7631/2048) ∧ Real.sin (7631/2048) ≤ (-5517670827/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt270 : ((-322082167/400000000) ≤ Real.cos (3867/1024) ∧ Real.cos (3867/1024) ≤ (-4026027087/5000000000)) ∧ ((-592995983/1000000000) ≤ Real.sin (3867/1024) ∧ Real.sin (3867/1024) ≤ (-5929959829/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt271 : ((-193902663/250000000) ≤ Real.cos (7833/2048) ∧ Real.cos (7833/2048) ≤ (-7756106519/10000000000)) ∧ ((-3156058129/5000000000) ≤ Real.sin (7833/2048) ∧ Real.sin (7833/2048) ≤ (-6312116257/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt272 : ((-7451814861/10000000000) ≤ Real.cos (7929/2048) ∧ Real.cos (7929/2048) ≤ (-372590743/500000000)) ∧ ((-1333723439/2000000000) ≤ Real.sin (7929/2048) ∧ Real.sin (7929/2048) ≤ (-3334308597/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt273 : ((-1786207823/2500000000) ≤ Real.cos (8021/2048) ∧ Real.cos (8021/2048) ≤ (-7144831291/10000000000)) ∧ ((-6996526697/10000000000) ≤ Real.sin (8021/2048) ∧ Real.sin (8021/2048) ≤ (-874565837/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt274 : ((-6837697003/10000000000) ≤ Real.cos (8109/2048) ∧ Real.cos (8109/2048) ≤ (-3418848501/5000000000)) ∧ ((-7296978807/10000000000) ≤ Real.sin (8109/2048) ∧ Real.sin (8109/2048) ≤ (-3648489403/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt275 : ((-3262671613/5000000000) ≤ Real.cos (8195/2048) ∧ Real.cos (8195/2048) ≤ (-261013729/400000000)) ∧ ((-947198961/1250000000) ≤ Real.sin (8195/2048) ∧ Real.sin (8195/2048) ≤ (-7577591687/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt276 : ((-6216794841/10000000000) ≤ Real.cos (8277/2048) ∧ Real.cos (8277/2048) ≤ (-155419871/250000000)) ∧ ((-1958179351/2500000000) ≤ Real.sin (8277/2048) ∧ Real.sin (8277/2048) ≤ (-7832717403/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt277 : ((-5906164687/10000000000) ≤ Real.cos (8357/2048) ∧ Real.cos (8357/2048) ≤ (-2953082343/5000000000)) ∧ ((-8069524069/10000000000) ≤ Real.sin (8357/2048) ∧ Real.sin (8357/2048) ≤ (-2017381017/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt278 : ((-699833379/1250000000) ≤ Real.cos (4217/1024) ∧ Real.cos (4217/1024) ≤ (-5598667031/10000000000)) ∧ ((-1035728363/1250000000) ≤ Real.sin (4217/1024) ∧ Real.sin (4217/1024) ≤ (-8285826903/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt279 : ((-5291545027/10000000000) ≤ Real.cos (8509/2048) ∧ Real.cos (8509/2048) ≤ (-2645772513/5000000000)) ∧ ((-8485254931/10000000000) ≤ Real.sin (8509/2048) ∧ Real.sin (8509/2048) ≤ (-848525493/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt280 : ((-99715899/200000000) ≤ Real.cos (4291/1024) ∧ Real.cos (4291/1024) ≤ (-4985794949/10000000000)) ∧ ((-8668439809/10000000000) ≤ Real.sin (4291/1024) ∧ Real.sin (4291/1024) ≤ (-33861093/39062500)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt281 : ((-2343328013/5000000000) ≤ Real.cos (2163/512) ∧ Real.cos (2163/512) ≤ (-187466241/400000000)) ∧ ((-441687829/500000000) ≤ Real.sin (2163/512) ∧ Real.sin (2163/512) ≤ (-8833756579/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt282 : ((-4386430961/10000000000) ≤ Real.cos (8721/2048) ∧ Real.cos (8721/2048) ≤ (-54830387/125000000)) ∧ ((-8986613569/10000000000) ≤ Real.sin (8721/2048) ∧ Real.sin (8721/2048) ≤ (-140415837/156250000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt283 : ((-2045070319/5000000000) ≤ Real.cos (2197/512) ∧ Real.cos (2197/512) ≤ (-4090140637/10000000000)) ∧ ((-4562640397/5000000000) ≤ Real.sin (2197/512) ∧ Real.sin (2197/512) ≤ (-9125280793/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt284 : ((-475378131/1250000000) ≤ Real.cos (2213/512) ∧ Real.cos (2213/512) ≤ (-3803025047/10000000000)) ∧ ((-4624310773/5000000000) ≤ Real.sin (2213/512) ∧ Real.sin (2213/512) ≤ (-1849724309/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt285 : ((-3512195869/10000000000) ≤ Real.cos (2229/512) ∧ Real.cos (2229/512) ≤ (-878048967/2500000000)) ∧ ((-374517247/400000000) ≤ Real.sin (2229/512) ∧ Real.sin (2229/512) ≤ (-4681465587/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt286 : ((-807950729/2500000000) ≤ Real.cos (8977/2048) ∧ Real.cos (8977/2048) ≤ (-646360583/2000000000)) ∧ ((-946337413/1000000000) ≤ Real.sin (8977/2048) ∧ Real.sin (8977/2048) ≤ (-9463374129/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt287 : ((-1476604223/5000000000) ≤ Real.cos (9037/2048) ∧ Real.cos (9037/2048) ≤ (-590641689/2000000000)) ∧ ((-9553981363/10000000000) ≤ Real.sin (9037/2048) ∧ Real.sin (9037/2048) ≤ (-4776990681/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt288 : ((-2676784347/10000000000) ≤ Real.cos (1137/256) ∧ Real.cos (1137/256) ≤ (-1338392173/5000000000)) ∧ ((-481754153/500000000) ≤ Real.sin (1137/256) ∧ Real.sin (1137/256) ≤ (-9635083059/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt289 : ((-2407618353/10000000000) ≤ Real.cos (9153/2048) ∧ Real.cos (9153/2048) ≤ (-150476147/625000000)) ∧ ((-1941168451/2000000000) ≤ Real.sin (9153/2048) ∧ Real.sin (9153/2048) ≤ (-4852921127/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt290 : ((-2141357291/10000000000) ≤ Real.cos (9209/2048) ∧ Real.cos (9209/2048) ≤ (-214135729/1000000000)) ∧ ((-9768039157/10000000000) ≤ Real.sin (9209/2048) ∧ Real.sin (9209/2048) ≤ (-2442009789/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt291 : ((-1878291407/10000000000) ≤ Real.cos (579/128) ∧ Real.cos (579/128) ≤ (-939145703/5000000000)) ∧ ((-1227752147/1250000000) ≤ Real.sin (579/128) ∧ Real.sin (579/128) ≤ (-392880687/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt292 : ((-1623507789/10000000000) ≤ Real.cos (9317/2048) ∧ Real.cos (9317/2048) ≤ (-405876947/2500000000)) ∧ ((-9867331071/10000000000) ≤ Real.sin (9317/2048) ∧ Real.sin (9317/2048) ≤ (-986733107/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt293 : ((-1367636939/10000000000) ≤ Real.cos (4685/1024) ∧ Real.cos (4685/1024) ≤ (-683818469/5000000000)) ∧ ((-9906037009/10000000000) ≤ Real.sin (4685/1024) ∧ Real.sin (4685/1024) ≤ (-619127313/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt294 : ((-1120554863/10000000000) ≤ Real.cos (9421/2048) ∧ Real.cos (9421/2048) ≤ (-560277431/5000000000)) ∧ ((-9937019513/10000000000) ≤ Real.sin (9421/2048) ∧ Real.sin (9421/2048) ≤ (-1242127439/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt295 : ((-877642013/10000000000) ≤ Real.cos (9471/2048) ∧ Real.cos (9471/2048) ≤ (-219410503/2500000000)) ∧ ((-9961412777/10000000000) ≤ Real.sin (9471/2048) ∧ Real.sin (9471/2048) ≤ (-1245176597/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt296 : ((-31953949/500000000) ≤ Real.cos (595/128) ∧ Real.cos (595/128) ≤ (-639078979/10000000000)) ∧ ((-997955801/1000000000) ≤ Real.sin (595/128) ∧ Real.sin (595/128) ≤ (-9979558009/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt297 : ((-202514491/5000000000) ≤ Real.cos (299/64) ∧ Real.cos (299/64) ≤ (-405028981/10000000000)) ∧ ((-999179421/1000000000) ≤ Real.sin (299/64) ∧ Real.sin (299/64) ≤ (-9991794209/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt298 : ((-34151301/2000000000) ≤ Real.cos (601/128) ∧ Real.cos (601/128) ≤ (-21344563/1250000000)) ∧ ((-1999708401/2000000000) ≤ Real.sin (601/128) ∧ Real.sin (601/128) ≤ (-2499635501/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt299 : ((5384431/1000000000) ≤ Real.cos (4831/1024) ∧ Real.cos (4831/1024) ≤ (53844311/10000000000)) ∧ ((-9999855039/10000000000) ≤ Real.sin (4831/1024) ∧ Real.sin (4831/1024) ≤ (-4999927519/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp300 : (2349439/16777216) ≤ (((48:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 48 (by norm_num) (65/128) 130 256 (2349439/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp301 : (((48:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (1192621/8388608) :=
  rpow_hi 48 (by norm_num) (129/256) 129 256 (1192621/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp302 : (2941827/4194304) ≤ (((2:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (131/256) 131 256 (2941827/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp303 : (((2:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (11799217/16777216) :=
  rpow_hi 2 (by norm_num) (65/128) 130 256 (11799217/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp304 : (4781211/8388608) ≤ (((3:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (131/256) 131 256 (4781211/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp305 : (((3:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (300111/524288) :=
  rpow_hi 3 (by norm_num) (65/128) 130 256 (300111/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp306 : (2063357/4194304) ≤ (((4:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (131/256) 131 256 (2063357/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp307 : (((4:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (8298249/16777216) :=
  rpow_hi 4 (by norm_num) (65/128) 130 256 (8298249/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp308 : (1840703/4194304) ≤ (((5:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (131/256) 131 256 (1840703/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp309 : (((5:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1852313/4194304) :=
  rpow_hi 5 (by norm_num) (65/128) 130 256 (1852313/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp310 : (6706951/16777216) ≤ (((6:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (131/256) 131 256 (6706951/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp311 : (((6:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (6754063/16777216) :=
  rpow_hi 6 (by norm_num) (65/128) 130 256 (6754063/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp312 : (6198223/16777216) ≤ (((7:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (131/256) 131 256 (6198223/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp313 : (((7:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3122761/8388608) :=
  rpow_hi 7 (by norm_num) (65/128) 130 256 (3122761/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp314 : (5788841/16777216) ≤ (((8:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (131/256) 131 256 (5788841/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp315 : (((8:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (5836059/16777216) :=
  rpow_hi 8 (by norm_num) (65/128) 130 256 (5836059/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp316 : (1362561/4194304) ≤ (((9:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (131/256) 131 256 (1362561/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp317 : (((9:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (5497229/16777216) :=
  rpow_hi 9 (by norm_num) (65/128) 130 256 (5497229/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp318 : (5164175/16777216) ≤ (((10:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (131/256) 131 256 (5164175/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp319 : (((10:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2605419/8388608) :=
  rpow_hi 10 (by norm_num) (65/128) 130 256 (2605419/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp320 : (4918351/16777216) ≤ (((11:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (131/256) 131 256 (4918351/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp321 : (((11:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4964641/16777216) :=
  rpow_hi 11 (by norm_num) (65/128) 130 256 (4964641/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp322 : (4704163/16777216) ≤ (((12:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (131/256) 131 256 (4704163/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp323 : (((12:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1187513/4194304) :=
  rpow_hi 12 (by norm_num) (65/128) 130 256 (1187513/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp324 : (282211/1048576) ≤ (((13:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (131/256) 131 256 (282211/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp325 : (((13:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2280425/8388608) :=
  rpow_hi 13 (by norm_num) (65/128) 130 256 (2280425/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp326 : (1086837/4194304) ≤ (((14:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 14 (by norm_num) (131/256) 131 256 (1086837/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp327 : (((14:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4392401/16777216) :=
  rpow_hi 14 (by norm_num) (65/128) 130 256 (4392401/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp328 : (4196543/16777216) ≤ (((15:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 15 (by norm_num) (131/256) 131 256 (4196543/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp329 : (((15:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (530147/2097152) :=
  rpow_hi 15 (by norm_num) (65/128) 130 256 (530147/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp330 : (4060213/16777216) ≤ (((16:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 16 (by norm_num) (131/256) 131 256 (4060213/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp331 : (((16:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4104431/16777216) :=
  rpow_hi 16 (by norm_num) (65/128) 130 256 (4104431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp332 : (984047/4194304) ≤ (((17:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 17 (by norm_num) (131/256) 131 256 (984047/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp333 : (((17:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1989999/8388608) :=
  rpow_hi 17 (by norm_num) (65/128) 130 256 (1989999/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp334 : (1911363/8388608) ≤ (((18:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 18 (by norm_num) (131/256) 131 256 (1911363/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp335 : (((18:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (483267/2097152) :=
  rpow_hi 18 (by norm_num) (65/128) 130 256 (483267/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp336 : (3718411/16777216) ≤ (((19:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 19 (by norm_num) (131/256) 131 256 (3718411/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp337 : (((19:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3761431/16777216) :=
  rpow_hi 19 (by norm_num) (65/128) 130 256 (3761431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp338 : (3622081/16777216) ≤ (((20:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 20 (by norm_num) (131/256) 131 256 (3622081/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp339 : (((20:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3664721/16777216) :=
  rpow_hi 20 (by norm_num) (65/128) 130 256 (3664721/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp340 : (3532769/16777216) ≤ (((21:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 21 (by norm_num) (131/256) 131 256 (3532769/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp341 : (((21:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1787519/8388608) :=
  rpow_hi 21 (by norm_num) (65/128) 130 256 (1787519/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp342 : (3449663/16777216) ≤ (((22:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 22 (by norm_num) (131/256) 131 256 (3449663/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp343 : (((22:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1745787/8388608) :=
  rpow_hi 22 (by norm_num) (65/128) 130 256 (1745787/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp344 : (210755/1048576) ≤ (((23:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 23 (by norm_num) (131/256) 131 256 (210755/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp345 : (((23:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3413641/16777216) :=
  rpow_hi 23 (by norm_num) (65/128) 130 256 (3413641/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp346 : (3299435/16777216) ≤ (((24:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 24 (by norm_num) (131/256) 131 256 (3299435/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp347 : (((24:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (208791/1048576) :=
  rpow_hi 24 (by norm_num) (65/128) 130 256 (208791/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp348 : (3231227/16777216) ≤ (((25:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 25 (by norm_num) (131/256) 131 256 (3231227/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp349 : (((25:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3272117/16777216) :=
  rpow_hi 25 (by norm_num) (65/128) 130 256 (3272117/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp350 : (3167023/16777216) ≤ (((26:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 26 (by norm_num) (131/256) 131 256 (3167023/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp351 : (((26:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (400949/2097152) :=
  rpow_hi 26 (by norm_num) (65/128) 130 256 (400949/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp352 : (1553223/8388608) ≤ (((27:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 27 (by norm_num) (131/256) 131 256 (1553223/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp353 : (((27:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (196669/1048576) :=
  rpow_hi 27 (by norm_num) (65/128) 130 256 (196669/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp354 : (1524585/8388608) ≤ (((28:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 28 (by norm_num) (131/256) 131 256 (1524585/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp355 : (((28:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (772281/4194304) :=
  rpow_hi 28 (by norm_num) (65/128) 130 256 (772281/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp356 : (2994905/16777216) ≤ (((29:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 29 (by norm_num) (131/256) 131 256 (2994905/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp357 : (((29:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (758641/4194304) :=
  rpow_hi 29 (by norm_num) (65/128) 130 256 (758641/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp358 : (2943397/16777216) ≤ (((30:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 30 (by norm_num) (131/256) 131 256 (2943397/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp359 : (((30:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2982769/16777216) :=
  rpow_hi 30 (by norm_num) (65/128) 130 256 (2982769/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp360 : (1447211/8388608) ≤ (((31:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 31 (by norm_num) (131/256) 131 256 (1447211/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp361 : (((31:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1466757/8388608) :=
  rpow_hi 31 (by norm_num) (65/128) 130 256 (1466757/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp362 : (2847777/16777216) ≤ (((32:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 32 (by norm_num) (131/256) 131 256 (2847777/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp363 : (((32:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1443299/8388608) :=
  rpow_hi 32 (by norm_num) (65/128) 130 256 (1443299/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp364 : (1401643/8388608) ≤ (((33:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 33 (by norm_num) (131/256) 131 256 (1401643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp365 : (((33:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1420921/8388608) :=
  rpow_hi 33 (by norm_num) (65/128) 130 256 (1420921/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp366 : (690197/4194304) ≤ (((34:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 34 (by norm_num) (131/256) 131 256 (690197/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp367 : (((34:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2799085/16777216) :=
  rpow_hi 34 (by norm_num) (65/128) 130 256 (2799085/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp368 : (1360069/8388608) ≤ (((35:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 35 (by norm_num) (131/256) 131 256 (1360069/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp369 : (((35:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (344773/2097152) :=
  rpow_hi 35 (by norm_num) (65/128) 130 256 (344773/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp370 : (2681207/16777216) ≤ (((36:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 36 (by norm_num) (131/256) 131 256 (2681207/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp371 : (((36:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (84969/524288) :=
  rpow_hi 36 (by norm_num) (65/128) 130 256 (84969/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp372 : (2643877/16777216) ≤ (((37:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 37 (by norm_num) (131/256) 131 256 (2643877/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp373 : (((37:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2681439/16777216) :=
  rpow_hi 37 (by norm_num) (65/128) 130 256 (2681439/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp374 : (1304021/8388608) ≤ (((38:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 38 (by norm_num) (131/256) 131 256 (1304021/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp375 : (((38:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1322685/8388608) :=
  rpow_hi 38 (by norm_num) (65/128) 130 256 (1322685/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp376 : (2573605/16777216) ≤ (((39:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 39 (by norm_num) (131/256) 131 256 (2573605/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp377 : (((39:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2610705/16777216) :=
  rpow_hi 39 (by norm_num) (65/128) 130 256 (2610705/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp378 : (2540477/16777216) ≤ (((40:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 40 (by norm_num) (131/256) 131 256 (2540477/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp379 : (((40:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2577355/16777216) :=
  rpow_hi 40 (by norm_num) (65/128) 130 256 (2577355/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp380 : (2508579/16777216) ≤ (((41:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 41 (by norm_num) (131/256) 131 256 (2508579/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp381 : (((41:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2545239/16777216) :=
  rpow_hi 41 (by norm_num) (65/128) 130 256 (2545239/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp382 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (33/64) 132 256 (5867745/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp383 : (((2:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (11767313/16777216) :=
  rpow_hi 2 (by norm_num) (131/256) 131 256 (11767313/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp384 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (33/64) 132 256 (9521473/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp385 : (((3:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (9562427/16777216) :=
  rpow_hi 3 (by norm_num) (131/256) 131 256 (9562427/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp386 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (33/64) 132 256 (8208855/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp387 : (((4:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (8253433/16777216) :=
  rpow_hi 4 (by norm_num) (131/256) 131 256 (8253433/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp388 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (33/64) 132 256 (1829167/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp389 : (((5:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (7362817/16777216) :=
  rpow_hi 5 (by norm_num) (131/256) 131 256 (7362817/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp390 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (33/64) 132 256 (6660173/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp391 : (((6:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1676739/4194304) :=
  rpow_hi 6 (by norm_num) (131/256) 131 256 (1676739/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp392 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (33/64) 132 256 (768911/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp393 : (((7:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1549557/4194304) :=
  rpow_hi 7 (by norm_num) (131/256) 131 256 (1549557/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp394 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (33/64) 132 256 (2871005/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp395 : (((8:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (2894423/8388608) :=
  rpow_hi 8 (by norm_num) (131/256) 131 256 (2894423/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp396 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (33/64) 132 256 (5403665/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp397 : (((9:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (5450249/16777216) :=
  rpow_hi 9 (by norm_num) (131/256) 131 256 (5450249/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp398 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (33/64) 132 256 (2558967/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp399 : (((10:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1291045/4194304) :=
  rpow_hi 10 (by norm_num) (131/256) 131 256 (1291045/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp400 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (33/64) 132 256 (4872497/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp401 : (((11:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1229589/4194304) :=
  rpow_hi 11 (by norm_num) (131/256) 131 256 (1229589/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp402 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (33/64) 132 256 (2329361/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp403 : (((12:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (588021/2097152) :=
  rpow_hi 12 (by norm_num) (131/256) 131 256 (588021/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp404 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (33/64) 132 256 (4470361/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp405 : (((13:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (4515381/16777216) :=
  rpow_hi 13 (by norm_num) (131/256) 131 256 (4515381/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp406 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (33/64) 132 256 (4302763/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp407 : (((14:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (4347353/16777216) :=
  rpow_hi 14 (by norm_num) (131/256) 131 256 (4347353/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp408 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (33/64) 132 256 (4152385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp409 : (((15:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1049137/4194304) :=
  rpow_hi 15 (by norm_num) (131/256) 131 256 (1049137/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp410 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 16 (by norm_num) (33/64) 132 256 (4016477/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp411 : (((16:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (2030109/8388608) :=
  rpow_hi 16 (by norm_num) (131/256) 131 256 (2030109/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp412 : (3892865/16777216) ≤ (((17:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 17 (by norm_num) (33/64) 132 256 (3892865/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp413 : (((17:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (3936193/16777216) :=
  rpow_hi 17 (by norm_num) (131/256) 131 256 (3936193/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp414 : (118119/524288) ≤ (((18:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 18 (by norm_num) (33/64) 132 256 (118119/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp415 : (((18:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (3822731/16777216) :=
  rpow_hi 18 (by norm_num) (131/256) 131 256 (3822731/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp416 : (229743/1048576) ≤ (((19:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 19 (by norm_num) (33/64) 132 256 (229743/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp417 : (((19:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (232401/1048576) :=
  rpow_hi 19 (by norm_num) (131/256) 131 256 (232401/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp418 : (1789971/8388608) ≤ (((20:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 20 (by norm_num) (33/64) 132 256 (1789971/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp419 : (((20:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1811043/8388608) :=
  rpow_hi 20 (by norm_num) (131/256) 131 256 (1811043/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp420 : (3491003/16777216) ≤ (((21:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 21 (by norm_num) (33/64) 132 256 (3491003/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp421 : (((21:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1766387/8388608) :=
  rpow_hi 21 (by norm_num) (131/256) 131 256 (1766387/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp422 : (3408261/16777216) ≤ (((22:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 22 (by norm_num) (33/64) 132 256 (3408261/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp423 : (((22:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (862417/4194304) :=
  rpow_hi 22 (by norm_num) (131/256) 131 256 (862417/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp424 : (3331031/16777216) ≤ (((23:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 23 (by norm_num) (33/64) 132 256 (3331031/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp425 : (((23:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (3372085/16777216) :=
  rpow_hi 23 (by norm_num) (131/256) 131 256 (3372085/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp426 : (407341/2097152) ≤ (((24:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 24 (by norm_num) (33/64) 132 256 (407341/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp427 : (((24:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (206215/1048576) :=
  rpow_hi 24 (by norm_num) (131/256) 131 256 (206215/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp428 : (3190853/16777216) ≤ (((25:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 25 (by norm_num) (33/64) 132 256 (3190853/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp429 : (((25:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (6311/32768) :=
  rpow_hi 25 (by norm_num) (131/256) 131 256 (6311/32768) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp430 : (3126971/16777216) ≤ (((26:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 26 (by norm_num) (33/64) 132 256 (3126971/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp431 : (((26:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (791757/4194304) :=
  rpow_hi 26 (by norm_num) (131/256) 131 256 (791757/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp432 : (3066709/16777216) ≤ (((27:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 27 (by norm_num) (33/64) 132 256 (3066709/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp433 : (((27:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (3106451/16777216) :=
  rpow_hi 27 (by norm_num) (131/256) 131 256 (3106451/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp434 : (1504869/8388608) ≤ (((28:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 28 (by norm_num) (33/64) 132 256 (1504869/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp435 : (((28:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (3049175/16777216) :=
  rpow_hi 28 (by norm_num) (131/256) 131 256 (3049175/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp436 : (2955769/16777216) ≤ (((29:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 29 (by norm_num) (33/64) 132 256 (2955769/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp437 : (((29:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1497455/8388608) :=
  rpow_hi 29 (by norm_num) (131/256) 131 256 (1497455/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp438 : (1452275/8388608) ≤ (((30:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 30 (by norm_num) (33/64) 132 256 (1452275/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp439 : (((30:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1471701/8388608) :=
  rpow_hi 30 (by norm_num) (131/256) 131 256 (1471701/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp440 : (2855855/16777216) ≤ (((31:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 31 (by norm_num) (33/64) 132 256 (2855855/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp441 : (((31:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (2894427/16777216) :=
  rpow_hi 31 (by norm_num) (131/256) 131 256 (2894427/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp442 : (702371/4194304) ≤ (((32:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 32 (by norm_num) (33/64) 132 256 (702371/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp443 : (((32:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1423891/8388608) :=
  rpow_hi 32 (by norm_num) (131/256) 131 256 (1423891/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp444 : (2765259/16777216) ≤ (((33:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 33 (by norm_num) (33/64) 132 256 (2765259/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp445 : (((33:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (2803291/16777216) :=
  rpow_hi 33 (by norm_num) (131/256) 131 256 (2803291/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp446 : (2723019/16777216) ≤ (((34:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 34 (by norm_num) (33/64) 132 256 (2723019/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp447 : (((34:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (2760793/16777216) :=
  rpow_hi 34 (by norm_num) (131/256) 131 256 (2760793/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp448 : (1341311/8388608) ≤ (((35:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 35 (by norm_num) (33/64) 132 256 (1341311/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp449 : (((35:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (2720143/16777216) :=
  rpow_hi 35 (by norm_num) (131/256) 131 256 (2720143/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp450 : (82623/524288) ≤ (((36:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 36 (by norm_num) (33/64) 132 256 (82623/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp451 : (((36:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (670303/4194304) :=
  rpow_hi 36 (by norm_num) (131/256) 131 256 (670303/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp452 : (2606847/16777216) ≤ (((37:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 37 (by norm_num) (33/64) 132 256 (2606847/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp453 : (((37:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1321941/8388608) :=
  rpow_hi 37 (by norm_num) (131/256) 131 256 (1321941/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp454 : (2477835/16777216) ≤ (((42:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 42 (by norm_num) (131/256) 131 256 (2477835/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp455 : (((42:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1257141/8388608) :=
  rpow_hi 42 (by norm_num) (65/128) 130 256 (1257141/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (129/256)) (h3 : (189/160) ≤ t) (h4 : t ≤ (759/640)) : ZC σ t := by
  refine ⟨53, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (189/160) ≤ t ∧ t ≤ (759/640) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-127/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11831203/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (858359/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (861961/1048576) := imul_nn (858359/1048576) (861961/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (105/128) (1801/1048576) (by norm_num) hx2
  have hc2 : (1361471053/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3416244247/5000000000) := cos_encl2 _ (105/128) (isub (1361471053/2000000000) (3416244247/5000000000) (imul_nn (6819916849/10000000000) (681992691/1000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-785099/625000000) (785099/625000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (114091647/156250000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (7325303567/10000000000) := sin_encl2 _ (105/128) (iadd (114091647/156250000) (7325303567/10000000000) (imul_nn (7313579093/10000000000) (3656794941/5000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-2342737/2000000000) (2342737/2000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4800510527/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2415650043/5000000000) := imul_nn (4800510527/10000000000) (2415650043/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (1029847287/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (647471631/1250000000) := imul_nn (1029847287/2000000000) (647471631/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (14800510527/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7415650043/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1029847287/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (647471631/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (602803/1048576) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1360737/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1366175/1048576) := imul_nn (1360737/1048576) (1366175/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2663/2048) (2719/1048576) (by norm_num) hx3
  have hc3 : (1323584389/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2697152733/10000000000) := cos_encl2 _ (2663/2048) (isub (1323584389/5000000000) (2697152733/10000000000) (imul_nn (2672156263/10000000000) (20876291/78125000) pt3.1 hd3.1 (by norm_num)) (imul_px (-4997497/2000000000) (4997497/2000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4814701849/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4821647081/5000000000) := sin_encl2 _ (2663/2048) (iadd (4814701849/5000000000) (4821647081/5000000000) (imul_nn (9636332731/10000000000) (9636365129/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-6929033/10000000000) (6929033/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1521798401/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1557202311/10000000000) := imul_nn (1521798401/10000000000) (1557202311/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (221429193/400000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1113512021/2000000000) := imul_nn (221429193/400000000) (1113512021/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (255036077/156250000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16388502397/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (534248313/500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10747333153/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (4171651/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1716719/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1723921/1048576) := imul_nn (1716719/1048576) (1723921/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (105/64) (3601/1048576) (by norm_num) hx4
  have hc4 : (-91497189/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-331728577/5000000000) := cos_encl2 _ (105/64) (isub (-91497189/1250000000) (-331728577/5000000000) (imul_py (-697719391/10000000000) (-27908611/400000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-34258121/10000000000) (34258121/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4986587383/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4989012891/5000000000) := sin_encl2 _ (105/64) (iadd (4986587383/5000000000) (4989012891/5000000000) (imul_nn (9975570861/10000000000) (9975629687/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_nx (-479219/2000000000) (479219/2000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-91497211/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-65987389/2000000000) := imul_px (-91497211/2500000000) (-65987389/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (2479827671/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4989014081/10000000000) := imul_nn (2479827671/5000000000) (4989014081/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (3989080021/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4014641363/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (7822310801/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7868173617/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3727987/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (996607/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1000705/524288) := imul_nn (996607/524288) (1000705/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3901/2048) (2049/524288) (by norm_num) hx5
  have hc5 : (-828765609/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-324119337/1000000000) := cos_encl2 _ (3901/2048) (isub (-828765609/2500000000) (-324119337/1000000000) (imul_py (-3278140421/10000000000) (-655623077/2000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-7384403/2000000000) (7384403/2000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4717269523/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4730117087/5000000000) := sin_encl2 _ (3901/2048) (iadd (4717269523/5000000000) (4730117087/5000000000) (imul_nn (1889470107/2000000000) (1889484537/2000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-12811489/10000000000) (12811489/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-1482541567/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-288084191/2000000000) := imul_px (-1482541567/10000000000) (-288084191/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (4192809929/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4230746981/10000000000) := imul_nn (4192809929/10000000000) (4230746981/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (14473778517/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (14618144497/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (19837431531/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (3993418843/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (850187/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (2219097/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2228135/1048576) := imul_nn (2219097/1048576) (2228135/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4343/2048) (4519/1048576) (by norm_num) hx6
  have hc6 : (-5261990241/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-5188451399/10000000000) := cos_encl2 _ (4343/2048) (isub (-5261990241/10000000000) (-5188451399/10000000000) (imul_py (-5225245083/10000000000) (-5225196557/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-18372579/5000000000) (18372579/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (340145779/400000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (1068595207/1250000000) := sin_encl2 _ (4343/2048) (iadd (340145779/400000000) (1068595207/1250000000) (imul_nn (341046539/400000000) (266445083/312500000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-22519/10000000) (22519/10000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1074099613/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-262925263/1250000000) := imul_px (-1074099613/5000000000) (-262925263/1250000000) hp6 hc6 (by norm_num)
  have hi6 : (3447383873/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1745009239/5000000000) := imul_nn (3447383873/10000000000) (1745009239/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (12325579291/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (12514742393/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (5821203851/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (23457112693/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6293171/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (2410263/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2419945/1048576) := imul_nn (2410263/1048576) (2419945/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4717/2048) (4841/1048576) (by norm_num) hx7
  have hc7 : (-840135629/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-6652357883/10000000000) := cos_encl2 _ (4717/2048) (isub (-840135629/1250000000) (-6652357883/10000000000) (imul_py (-6686757089/10000000000) (-3343342913/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-34327943/10000000000) (34327943/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (3702295703/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (7466412653/10000000000) := sin_encl2 _ (4717/2048) (iadd (3702295703/5000000000) (7466412653/10000000000) (imul_nn (929432801/1250000000) (7435541651/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-15435501/5000000000) (15435501/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-2540332323/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-2495314223/10000000000) := imul_px (-2540332323/10000000000) (-2495314223/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2777478689/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (282203979/1000000000) := imul_nn (2777478689/10000000000) (282203979/1000000000) hp7 hs7 (by norm_num)
  have hS7 : (1223155871/1250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1001942817/1000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (26062294093/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (26279152483/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5883653/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (2575659/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2586325/1048576) := imul_nn (2575659/1048576) (2586325/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (5041/2048) (5333/1048576) (by norm_num) hx8
  have hc8 : (-3903332233/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-309703623/400000000) := cos_encl2 _ (5041/2048) (isub (-3903332233/5000000000) (-309703623/400000000) (imul_py (-3887338899/5000000000) (-7774577243/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-7996667/2500000000) (7996667/2500000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (6249604779/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (1582192323/2500000000) := sin_encl2 _ (5041/2048) (iadd (6249604779/10000000000) (1582192323/2500000000) (imul_nn (1572286591/2500000000) (6289227707/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-7908317/2000000000) (7908317/2000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-172504613/625000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-67881817/250000000) := imul_px (-172504613/625000000) (-67881817/250000000) hp8 hc8 (by norm_num)
  have hi8 : (1095846471/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2237558747/10000000000) := imul_nn (1095846471/5000000000) (2237558747/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (175629329/250000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (730415549/1000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (5650797407/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2851671123/1000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5544609/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (2721475/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2732349/1048576) := imul_nn (2721475/1048576) (2732349/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (2663/1024) (5437/1048576) (by norm_num) hx9
  have hc9 : (-8598609943/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8545087983/10000000000) := cos_encl2 _ (2663/1024) (isub (-8598609943/10000000000) (-8545087983/10000000000) (imul_py (-8571906579/10000000000) (-8571791347/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-6675841/2500000000) (6675841/2500000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (5105476343/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (5194438429/10000000000) := sin_encl2 _ (2663/1024) (iadd (5105476343/10000000000) (5194438429/10000000000) (imul_nn (514992277/1000000000) (2574996001/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-44446427/10000000000) (44446427/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-1433102341/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2824018701/10000000000) := imul_px (-1433102341/5000000000) (-2824018701/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (84364027/500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (865740151/5000000000) := imul_nn (84364027/500000000) (865740151/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (2079484239/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (4480136789/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (1197650703/400000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (7562047883/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2628957/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (1425787/524288) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (1431685/524288) := imul_nn (1425787/524288) (1431685/524288) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5581/2048) (2949/524288) (by norm_num) hx10
  have hc10 : (-458394037/500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-2280556299/2500000000) := cos_encl2 _ (5581/2048) (isub (-458394037/500000000) (-2280556299/2500000000) (imul_py (-4572562651/5000000000) (-4572490317/5000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-11377719/5000000000) (11377719/5000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (1997036261/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (819402999/2000000000) := sin_encl2 _ (5581/2048) (iadd (1997036261/5000000000) (819402999/2000000000) (imul_nn (4045511759/10000000000) (2022787879/5000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-51439237/10000000000) (51439237/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2899139793/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-571773953/2000000000) := imul_px (-2899139793/10000000000) (-571773953/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (78232921/625000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (647795251/5000000000) := imul_nn (78232921/625000000) (647795251/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (251965737/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (101329189/625000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (31192994311/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (15771891017/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2505679/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (2969595/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2981893/1048576) := imul_nn (2969595/1048576) (2981893/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (1453/512) (6149/1048576) (by norm_num) hx11
  have hc11 : (-1194987027/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-952465813/1000000000) := cos_encl2 _ (1453/512) (isub (-1194987027/1250000000) (-952465813/1000000000) (imul_py (-954235921/1000000000) (-149096799/156250000) pt27.1 hd11.1 (by norm_num)) (imul_px (-8768503/5000000000) (8768503/5000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (1467269691/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (3046506329/10000000000) := sin_encl2 _ (1453/512) (iadd (1467269691/5000000000) (3046506329/10000000000) (imul_nn (598099429/2000000000) (1495274283/5000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-55957763/10000000000) (55957763/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-360302291/1250000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-355627177/1250000000) := imul_px (-360302291/1250000000) (-355627177/1250000000) hp11 hc11 (by norm_num)
  have hi11 : (876547539/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (918556591/10000000000) := imul_nn (876547539/10000000000) (918556591/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (-1622589643/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (-152968799/1250000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (641390837/200000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (259698709/80000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4796379/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (3077457/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (3090095/1048576) := imul_nn (3077457/1048576) (3090095/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (6023/2048) (6319/1048576) (by norm_num) hx12
  have hc12 : (-9811335349/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2446783257/2500000000) := cos_encl2 _ (6023/2048) (isub (-9811335349/10000000000) (-2446783257/2500000000) (imul_py (-9799323157/10000000000) (-489957261/500000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-375381/312500000) (375381/312500000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (241776959/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (513089641/2500000000) := sin_encl2 _ (6023/2048) (iadd (241776959/1250000000) (513089641/2500000000) (imul_nn (99663451/500000000) (15572697/78125000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-14763337/2500000000) (14763337/2500000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-177018141/625000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1399004439/5000000000) := imul_px (-177018141/625000000) (-1399004439/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (552966083/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (296232621/5000000000) := imul_nn (552966083/10000000000) (296232621/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-4454879899/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-402175927/1000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (32622507933/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (33054803867/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4606771/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (24817/8192) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (24919/8192) := imul_nn (24817/8192) (24919/8192) hT hL13 (by norm_num)
  have hd13 := dtrig _ (6217/2048) (51/8192) (by norm_num) hx13
  have hc13 : (-9950511017/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1987430239/2000000000) := cos_encl2 _ (6217/2048) (isub (-9950511017/10000000000) (-1987430239/2000000000) (imul_py (-4971963729/5000000000) (-4971867377/5000000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-6583559/10000000000) (6583559/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (124446619/1250000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (1119406997/10000000000) := sin_encl2 _ (6217/2048) (iadd (124446619/1250000000) (1119406997/10000000000) (imul_nn (1057479727/10000000000) (528750111/5000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-2476271/400000000) (2476271/400000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-172486043/625000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1364296077/5000000000) := imul_px (-172486043/625000000) (-1364296077/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (68342337/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (9702119/312500000) := imul_nn (68342337/2500000000) (9702119/312500000) hp13 hs13 (by norm_num)
  have hS13 : (-7214656587/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-105474241/156250000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (32895877281/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1334610867/400000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4437911/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14 : (3268739/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3281789/1048576) := imul_nn (3268739/1048576) (3281789/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (6397/2048) (6525/1048576) (by norm_num) hx14
  have hc14 : (-9999493287/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-999705249/1000000000) := cos_encl2 _ (6397/2048) (isub (-9999493287/10000000000) (-999705249/1000000000) (imul_py (-9998369679/10000000000) (-4999088049/5000000000) pt36.1 hd14.1 (by norm_num)) (imul_px (-140451/1250000000) (140451/1250000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (118344559/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (121391133/5000000000) := sin_encl2 _ (6397/2048) (iadd (118344559/10000000000) (121391133/5000000000) (imul_nn (705319/39062500) (180565161/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-12443421/2000000000) (12443421/2000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-534495687/2000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-2644421411/10000000000) := imul_px (-534495687/2000000000) (-2644421411/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (6260903/2000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (2595453/400000000) := imul_nn (6260903/2000000000) (2595453/400000000) hp14 hs14 (by norm_num)
  have hS14 : (-4943567511/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-1878954567/2000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (8231795449/2500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (16715079/5000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (2143137/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4331861/16777216) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15 : (104811/32768) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (105237/32768) := imul_nn (104811/32768) (105237/32768) hT hL15 (by norm_num)
  have hd15 := dtrig _ (1641/512) (213/32768) (by norm_num) hx15
  have hc15 : (-9983978683/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-9975519961/10000000000) := cos_encl2 _ (1641/512) (isub (-9983978683/10000000000) (-9975519961/10000000000) (imul_py (-9979854743/10000000000) (-9979643901/10000000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-206197/500000000) (206197/500000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (-136582/1953125) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-569543449/10000000000) := sin_encl2 _ (1641/512) (iadd (-136582/1953125) (-569543449/10000000000) (imul_py (-634428347/10000000000) (-317207471/5000000000) pt39.2 hd15.1 (by norm_num)) (imul_nx (-64871493/10000000000) (64871493/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-2577853673/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-1274282093/5000000000) := imul_px (-2577853673/10000000000) (-1274282093/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (-36111709/2000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-145508007/10000000000) := imul_px (-36111709/2000000000) (-145508007/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (-2492997739/2000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-11943337021/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (32746623251/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (33284649993/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4149121/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2097153/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16 : (858553/262144) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (862023/262144) := imul_nn (858553/262144) (862023/262144) hT hL16 (by norm_num)
  have hd16 := dtrig _ (6721/2048) (1735/262144) (by norm_num) hx16
  have hc16 : (-9911201849/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-4946247281/5000000000) := cos_encl2 _ (6721/2048) (isub (-9911201849/10000000000) (-4946247281/5000000000) (imul_py (-2475489161/2500000000) (-9901739767/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_nx (-1849041/2000000000) (1849041/2000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-1462409259/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-1331306467/10000000000) := sin_encl2 _ (6721/2048) (iadd (-1462409259/10000000000) (-1331306467/10000000000) (imul_py (-1396873161/10000000000) (-279368513/2000000000) pt42.2 hd16.1 (by norm_num)) (imul_nx (-32768049/5000000000) (32768049/5000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-619450411/2500000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-1223240999/5000000000) := imul_px (-619450411/2500000000) (-1223240999/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (-36560249/1000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-329241253/10000000000) := imul_px (-36560249/1000000000) (-329241253/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (-14942790339/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-14389819019/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (32381020761/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1647770437/500000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (4024285/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (4069075/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17 : (438663/131072) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (440441/131072) := imul_nn (438663/131072) (440441/131072) hT hL17 (by norm_num)
  have hd17 := dtrig _ (1717/512) (889/131072) (by norm_num) hx17
  have hc17 : (-9790548837/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-488089559/500000000) := cos_encl2 _ (1717/512) (isub (-9790548837/10000000000) (-488089559/500000000) (imul_py (-9776282443/10000000000) (-4888028787/5000000000) pt45.1 hd17.1 (by norm_num)) (imul_nx (-7133197/5000000000) (7133197/5000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-1084855167/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-2037046059/10000000000) := sin_encl2 _ (1717/512) (iadd (-1084855167/5000000000) (-2037046059/10000000000) (imul_py (-525850597/2500000000) (-420670801/2000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-33153973/5000000000) (33153973/5000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-2374558301/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-2341522563/10000000000) := imul_px (-2374558301/10000000000) (-2341522563/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (-526232367/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-61077281/1250000000) := imul_px (-526232367/10000000000) (-61077281/1250000000) hp17 hs17 (by norm_num)
  have hS17 : (-108233429/62500000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-8365670791/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (15927394197/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (8116697623/2500000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3910029/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1977215/8388608) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18 : (1789917/524288) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1797155/524288) := imul_nn (1789917/524288) (1797155/524288) hT hL18 (by norm_num)
  have hd18 := dtrig _ (3503/1024) (3619/524288) (by norm_num) hx18
  have hc18 : (-4815750251/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9593211639/10000000000) := cos_encl2 _ (3503/1024) (isub (-4815750251/5000000000) (-9593211639/10000000000) (imul_py (-9612470573/10000000000) (-300382549/312500000) pt48.1 hd18.1 (by norm_num)) (imul_nx (-19029929/10000000000) (19029929/10000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-2823235969/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-2690466389/10000000000) := sin_encl2 _ (3503/1024) (iadd (-2823235969/10000000000) (-2690466389/10000000000) (imul_py (-2756884019/10000000000) (-2756818339/10000000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-1327039/200000000) (1327039/200000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-113508387/500000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-279469309/1250000000) := imul_px (-113508387/500000000) (-279469309/1250000000) hp18 hc18 (by norm_num)
  have hi18 : (-665443481/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-627029037/10000000000) := imul_px (-665443481/10000000000) (-627029037/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (-979375819/500000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-9483548027/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (31189344913/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (6367952291/2000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3804939/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (15035/65536) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19 : (3646743/1048576) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (3661545/1048576) := imul_nn (3646743/1048576) (3661545/1048576) hT hL19 (by norm_num)
  have hd19 := dtrig _ (7137/2048) (7401/1048576) (by norm_num) hx19
  have hc19 : (-4720172317/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-293518721/312500000) := cos_encl2 _ (7137/2048) (isub (-4720172317/5000000000) (-293518721/312500000) (imul_py (-9416589131/10000000000) (-376654183/400000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-23755503/10000000000) (23755503/10000000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-429018833/1250000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-65982791/200000000) := sin_encl2 _ (7137/2048) (iadd (-429018833/1250000000) (-65982791/200000000) (imul_py (-134627481/400000000) (-3365603189/10000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-66463639/10000000000) (66463639/10000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-21657651/100000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-53254167/250000000) := imul_px (-21657651/100000000) (-53254167/250000000) hp19 hc19 (by norm_num)
  have hi19 : (-98423739/1250000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-37410929/500000000) := imul_px (-98423739/1250000000) (-37410929/500000000) hp19 hs19 (by norm_num)
  have hS19 : (-543832037/250000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-10548631367/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (30401955001/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (248732343/80000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3707853/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1875751/8388608) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20 : (3710605/1048576) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (3725683/1048576) := imul_nn (3710605/1048576) (3725683/1048576) hT hL20 (by norm_num)
  have hd20 := dtrig _ (3631/1024) (7539/1048576) (by norm_num) hx20
  have hc20 : (-1844408037/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-9165236387/10000000000) := cos_encl2 _ (3631/1024) (isub (-1844408037/2000000000) (-9165236387/10000000000) (imul_py (-9193757099/10000000000) (-9193519473/10000000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-14141543/5000000000) (14141543/5000000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-3999906921/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-3867603601/10000000000) := sin_encl2 _ (3631/1024) (iadd (-3999906921/10000000000) (-3867603601/10000000000) (imul_py (-3933806099/10000000000) (-3933704423/10000000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-33050411/5000000000) (33050411/5000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-64441007/312500000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-2025565459/10000000000) := imul_px (-64441007/312500000) (-2025565459/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-223601741/2500000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-854760743/10000000000) := imul_px (-223601741/2500000000) (-854760743/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-2976924213/1250000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-23122828193/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (29507548037/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (7559195533/2500000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (904451/4194304) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3661091/16777216) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21 : (1885519/524288) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1893041/524288) := imul_nn (1885519/524288) (1893041/524288) hT hL21 (by norm_num)
  have hd21 := dtrig _ (1845/512) (3761/524288) (by norm_num) hx21
  have hc21 : (-4491970877/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-35679083/40000000) := cos_encl2 _ (1845/512) (isub (-4491970877/5000000000) (-35679083/40000000) (imul_py (-8951971419/10000000000) (-1790348217/2000000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-6394067/2000000000) (6394067/2000000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-904184199/2000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4392371703/10000000000) := sin_encl2 _ (1845/512) (iadd (-904184199/2000000000) (-4392371703/10000000000) (imul_py (-891340737/2000000000) (-4456589013/10000000000) pt57.2 hd21.1 (by norm_num)) (imul_nx (-6421731/1000000000) (6421731/1000000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-1960458059/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-1923440831/10000000000) := imul_px (-1960458059/10000000000) (-1923440831/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-986546467/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-947161907/10000000000) := imul_px (-986546467/10000000000) (-947161907/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-25775851763/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-782695907/312500000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (2852100157/1000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (1171584809/400000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3533983/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3576917/16777216) := rpow_mid 22 (by norm_num) rp61 rp62 h1 h2
  have hx22 : (3828659/1048576) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (3844173/1048576) := imul_nn (3828659/1048576) (3844173/1048576) hT hL22 (by norm_num)
  have hd22 := dtrig _ (7493/2048) (7757/1048576) (by norm_num) hx22
  have hc22 : (-8729142029/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-865576207/1000000000) := cos_encl2 _ (7493/2048) (isub (-8729142029/10000000000) (-865576207/1000000000) (imul_py (-271642843/312500000) (-8692333123/10000000000) pt60.1 hd22.1 (by norm_num)) (imul_nx (-36571053/10000000000) (36571053/10000000000) pt60.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-1001581507/2000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-2439581519/5000000000) := sin_encl2 _ (7493/2048) (iadd (-1001581507/2000000000) (-2439581519/5000000000) (imul_py (-2471801461/5000000000) (-4943467651/10000000000) pt60.2 hd22.1 (by norm_num)) (imul_nx (-64304613/10000000000) (64304613/10000000000) pt60.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-1861060651/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-911632657/5000000000) := imul_px (-1861060651/10000000000) (-911632657/5000000000) hp22 hc22 (by norm_num)
  have hi22 : (-106769023/1000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1027755691/10000000000) := imul_px (-106769023/1000000000) (-1027755691/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-13818456207/5000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-13434767169/5000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (1372665567/500000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (14130932267/5000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3455703/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1749147/8388608) := rpow_mid 23 (by norm_num) rp64 rp65 h1 h2
  have hx23 : (3883269/1048576) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (3899131/1048576) := imul_nn (3883269/1048576) (3899131/1048576) hT hL23 (by norm_num)
  have hd23 := dtrig _ (475/128) (7931/1048576) (by norm_num) hx23
  have hc23 : (-4231658599/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-838152861/1000000000) := cos_encl2 _ (475/128) (isub (-4231658599/5000000000) (-838152861/1000000000) (imul_py (-2105635841/2500000000) (-2105575611/2500000000) pt63.1 hd23.1 (by norm_num)) (imul_nx (-20386917/5000000000) (20386917/5000000000) pt63.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-272725413/500000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-665868089/1250000000) := sin_encl2 _ (475/128) (iadd (-272725413/500000000) (-665868089/1250000000) (imul_py (-2695401793/5000000000) (-2695324693/5000000000) pt63.2 hd23.1 (by norm_num)) (imul_nx (-31852337/5000000000) (31852337/5000000000) pt63.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-1764724957/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-345278663/2000000000) := imul_px (-1764724957/10000000000) (-345278663/2000000000) hp23 hc23 (by norm_num)
  have hi23 : (-1137344451/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-34288203/312500000) := imul_px (-1137344451/10000000000) (-34288203/312500000) hp23 hs23 (by norm_num)
  have hS23 : (-29401637371/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-28595927653/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (26315966889/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (13582321019/5000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3382381/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (3424637/16777216) := rpow_mid 24 (by norm_num) rp67 rp68 h1 h2
  have hx24 : (1968217/524288) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (1976231/524288) := imul_nn (1968217/524288) (1976231/524288) hT hL24 (by norm_num)
  have hd24 := dtrig _ (963/256) (4007/524288) (by norm_num) hx24
  have hc24 : (-8182466723/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (-8093399273/10000000000) := cos_encl2 _ (963/256) (isub (-8182466723/10000000000) (-8093399273/10000000000) (imul_py (-4069025919/5000000000) (-4068907079/5000000000) pt66.1 hd24.1 (by norm_num)) (imul_nx (-8882977/2000000000) (8882977/2000000000) pt66.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24 : (-2936787447/5000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (-5749011041/10000000000) := sin_encl2 _ (963/256) (iadd (-2936787447/5000000000) (-5749011041/10000000000) (imul_py (-5811377831/10000000000) (-726401013/1250000000) pt66.2 hd24.1 (by norm_num)) (imul_nx (-62197063/10000000000) (62197063/10000000000) pt66.1 hd24.2 (by norm_num)) (by norm_num))
  have hr24 : (-835120031/5000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (-815837381/5000000000) := imul_px (-835120031/5000000000) (-815837381/5000000000) hp24 hc24 (by norm_num)
  have hi24 : (-1198939199/10000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (-1159032923/10000000000) := imul_px (-1198939199/10000000000) (-1159032923/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (-31071877433/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (-6045520483/2000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (2511702769/1000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (5201121823/2000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (1656757/8388608) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (1677723/8388608) := rpow_mid 25 (by norm_num) rp70 rp71 h1 h2
  have hx25 : (3986997/1048576) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (4003275/1048576) := imul_nn (3986997/1048576) (4003275/1048576) hT hL25 (by norm_num)
  have hd25 := dtrig _ (7803/2048) (8139/1048576) (by norm_num) hx25
  have hc25 : (-1579168199/2000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (-7799390057/10000000000) := cos_encl2 _ (7803/2048) (isub (-1579168199/2000000000) (-7799390057/10000000000) (imul_py (-7847733729/10000000000) (-7847497323/10000000000) pt69.1 hd25.1 (by norm_num)) (imul_nx (-24053633/5000000000) (24053633/5000000000) pt69.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25 : (-3129371017/5000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (-6136727811/10000000000) := sin_encl2 _ (7803/2048) (iadd (-3129371017/5000000000) (-6136727811/10000000000) (imul_py (-247913131/400000000) (-619764157/1000000000) pt69.2 hd25.1 (by norm_num)) (imul_nx (-60913759/10000000000) (60913759/10000000000) pt69.1 hd25.2 (by norm_num)) (by norm_num))
  have hr25 : (-1579169517/10000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (-154038597/1000000000) := imul_px (-1579169517/10000000000) (-154038597/1000000000) hp25 hc25 (by norm_num)
  have hi25 : (-312937363/2500000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (-242401761/2000000000) := imul_px (-312937363/2500000000) (-242401761/2000000000) hp25 hs25 (by norm_num)
  have hS25 : (-653020939/200000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (-6353597677/2000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (11932639119/5000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (2479360031/1000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (1624335/8388608) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (3290285/16777216) := rpow_mid 26 (by norm_num) rp73 rp74 h1 h2
  have hx26 : (4035577/1048576) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (4051975/1048576) := imul_nn (4035577/1048576) (4051975/1048576) hT hL26 (by norm_num)
  have hd26 := dtrig _ (3949/1024) (8199/1048576) (by norm_num) hx26
  have hc26 : (-3801576751/5000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-1500082457/2000000000) := cos_encl2 _ (3949/1024) (isub (-3801576751/5000000000) (-1500082457/2000000000) (imul_py (-1887974581/2500000000) (-7551667463/10000000000) pt72.1 hd26.1 (by norm_num)) (imul_nx (-25627589/5000000000) (25627589/5000000000) pt72.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26 : (-1322822231/2000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (-259832461/400000000) := sin_encl2 _ (3949/1024) (iadd (-1322822231/2000000000) (-259832461/400000000) (imul_py (-3277530767/5000000000) (-3277430573/5000000000) pt72.2 hd26.1 (by norm_num)) (imul_nx (-59049621/10000000000) (59049621/10000000000) pt72.1 hd26.2 (by norm_num)) (by norm_num))
  have hr26 : (-298220419/2000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-1452348493/10000000000) := imul_px (-298220419/2000000000) (-1452348493/10000000000) hp26 hc26 (by norm_num)
  have hi26 : (-1297134801/10000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (-1257821799/10000000000) := imul_px (-1297134801/10000000000) (-1257821799/10000000000) hp26 hs26 (by norm_num)
  have hS26 : (-6828429809/2000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (-16610168439/5000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (22568143437/10000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (23535778511/10000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (199217/1048576) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (3228779/16777216) := rpow_mid 27 (by norm_num) rp76 rp77 h1 h2
  have hx27 : (1020553/262144) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (1024631/262144) := imul_nn (1020553/262144) (1024631/262144) hT hL27 (by norm_num)
  have hd27 := dtrig _ (7989/2048) (2039/262144) (by norm_num) hx27
  have hc27 : (-913352579/1250000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-1439902159/2000000000) := cos_encl2 _ (7989/2048) (isub (-913352579/1250000000) (-1439902159/2000000000) (imul_py (-362663771/500000000) (-7253056007/10000000000) pt75.1 hd27.1 (by norm_num)) (imul_nx (-13386303/2500000000) (13386303/2500000000) pt75.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27 : (-867557049/1250000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (-6827413763/10000000000) := sin_encl2 _ (7989/2048) (iadd (-867557049/1250000000) (-6827413763/10000000000) (imul_py (-6884039199/10000000000) (-1720957739/2500000000) pt75.2 hd27.1 (by norm_num)) (imul_nx (-56417193/10000000000) (56417193/10000000000) pt75.1 hd27.2 (by norm_num)) (by norm_num))
  have hr27 : (-703099639/5000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-683910819/5000000000) := imul_px (-703099639/5000000000) (-683910819/5000000000) hp27 hc27 (by norm_num)
  have hi27 : (-1335692397/10000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (-20267619/156250000) := imul_px (-1335692397/10000000000) (-20267619/156250000) hp27 hs27 (by norm_num)
  have hS27 : (-35548348323/10000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (-8647039629/2500000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (132702819/62500000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (4447730179/2000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (3129591/16777216) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (1585299/8388608) := rpow_mid 28 (by norm_num) rp79 rp80 h1 h2
  have hx28 : (4127099/1048576) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (4143749/1048576) := imul_nn (4127099/1048576) (4143749/1048576) hT hL28 (by norm_num)
  have hd28 := dtrig _ (8077/2048) (8325/1048576) (by norm_num) hx28
  have hc28 : (-7007950913/10000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-861697001/1250000000) := cos_encl2 _ (8077/2048) (isub (-7007950913/10000000000) (-861697001/1250000000) (imul_py (-1390174599/2000000000) (-3475326963/5000000000) pt78.1 hd28.1 (by norm_num)) (imul_nx (-28538959/5000000000) (28538959/5000000000) pt78.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28 : (-7244438747/10000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (-1426768299/2000000000) := sin_encl2 _ (8077/2048) (iadd (-7244438747/10000000000) (-1426768299/2000000000) (imul_py (-1797313353/2500000000) (-718902683/1000000000) pt78.2 hd28.1 (by norm_num)) (imul_nx (-11037067/2000000000) (11037067/2000000000) pt78.1 hd28.2 (by norm_num)) (by norm_num))
  have hr28 : (-264875831/2000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-1285914983/10000000000) := imul_px (-264875831/2000000000) (-1285914983/10000000000) hp28 hc28 (by norm_num)
  have hi28 : (-684535593/5000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (-266146733/2000000000) := imul_px (-684535593/5000000000) (-266146733/2000000000) hp28 hs28 (by norm_num)
  have hS28 : (-18436363739/5000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (-35874073499/10000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (9931689927/5000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (2090791723/1000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (1537369/8388608) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (3115453/16777216) := rpow_mid 29 (by norm_num) rp82 rp83 h1 h2
  have hx29 : (2085251/524288) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (2093693/524288) := imul_nn (2085251/524288) (2093693/524288) hT hL29 (by norm_num)
  have hd29 := dtrig _ (4081/1024) (4221/524288) (by norm_num) hx29
  have hc29 : (-3353371447/5000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-3293111563/5000000000) := cos_encl2 _ (4081/1024) (isub (-3353371447/5000000000) (-3293111563/5000000000) (imul_py (-3323295357/5000000000) (-3323187653/5000000000) pt81.1 hd29.1 (by norm_num)) (imul_nx (-3007609/500000000) (3007609/500000000) pt81.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29 : (-1504995803/2000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (-7417714551/10000000000) := sin_encl2 _ (4081/1024) (iadd (-1504995803/2000000000) (-7417714551/10000000000) (imul_py (-3735733927/5000000000) (-466951607/625000000) pt81.2 hd29.1 (by norm_num)) (imul_nx (-53511161/10000000000) (53511161/10000000000) pt81.1 hd29.2 (by norm_num)) (by norm_num))
  have hr29 : (-124541177/1000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-150881041/1250000000) := imul_px (-124541177/1000000000) (-150881041/1250000000) hp29 hc29 (by norm_num)
  have hi29 : (-1397354511/10000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (-339858663/2500000000) := imul_px (-1397354511/10000000000) (-339858663/2500000000) hp29 hs29 (by norm_num)
  have hS29 : (-2382383703/625000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (-37081121827/10000000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (18466025343/10000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (9774241289/5000000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (3022657/16777216) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (3063089/16777216) := rpow_mid 30 (by norm_num) rp85 rp86 h1 h2
  have hx30 : (2106413/524288) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (2115027/524288) := imul_nn (2106413/524288) (2115027/524288) hT hL30 (by norm_num)
  have hd30 := dtrig _ (8245/2048) (4307/524288) (by norm_num) hx30
  have hc30 : (-1280391357/2000000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-784332967/1250000000) := cos_encl2 _ (8245/2048) (isub (-1280391357/2000000000) (-784332967/1250000000) (imul_py (-6338417199/10000000000) (-3169101661/5000000000) pt84.1 hd30.1 (by norm_num)) (imul_nx (-31769793/5000000000) (31769793/5000000000) pt84.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30 : (-3893348799/5000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-7682297041/10000000000) := sin_encl2 _ (8245/2048) (iadd (-3893348799/5000000000) (-7682297041/10000000000) (imul_py (-3867313907/5000000000) (-309374673/400000000) pt84.2 hd30.1 (by norm_num)) (imul_nx (-6508723/1250000000) (6508723/1250000000) pt84.1 hd30.2 (by norm_num)) (by norm_num))
  have hr30 : (-584416491/5000000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-565235503/5000000000) := imul_px (-584416491/5000000000) (-565235503/5000000000) hp30 hc30 (by norm_num)
  have hi30 : (-1421651111/10000000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-346019103/2500000000) := imul_px (-1421651111/10000000000) (-346019103/2500000000) hp30 hs30 (by norm_num)
  have hS30 : (-3928697223/1000000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-38211592833/10000000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (2130546779/1250000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (9082203083/5000000000) := SI_step 29 hI29 hi30 (by norm_num)
  have hL31 := logb31
  have hp31 : (743281/4194304) ≤ (((31:ℕ)):ℝ)^(-σ) ∧ (((31:ℕ)):ℝ)^(-σ) ≤ (3013279/16777216) := rpow_mid 31 (by norm_num) rp88 rp89 h1 h2
  have hx31 : (16615/4096) ≤ t * Real.log (((31:ℕ)):ℝ) ∧ t * Real.log (((31:ℕ)):ℝ) ≤ (16681/4096) := imul_nn (16615/4096) (16681/4096) hT hL31 (by norm_num)
  have hd31 := dtrig _ (2081/512) (33/4096) (by norm_num) hx31
  have hc31 : (-6099656973/10000000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ≤ (-298549243/500000000) := cos_encl2 _ (2081/512) (isub (-6099656973/10000000000) (-298549243/500000000) (imul_py (-754427357/1250000000) (-6035222977/10000000000) pt87.1 hd31.1 (by norm_num)) (imul_nx (-64238117/10000000000) (64238117/10000000000) pt87.2 hd31.2 (by norm_num)) (by norm_num))
  have hs31 : (-8021938141/10000000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ≤ (-3962214483/5000000000) := sin_encl2 _ (2081/512) (iadd (-8021938141/10000000000) (-3962214483/5000000000) (imul_py (-398665647/500000000) (-7973054167/10000000000) pt87.2 hd31.1 (by norm_num)) (imul_nx (-48625201/10000000000) (48625201/10000000000) pt87.1 hd31.2 (by norm_num)) (by norm_num))
  have hr31 : (-27388287/250000000) ≤ rr 31 σ t ∧ rr 31 σ t ≤ (-132266271/1250000000) := imul_px (-27388287/250000000) (-132266271/1250000000) hp31 hc31 (by norm_num)
  have hi31 : (-288156721/2000000000) ≤ ii 31 σ t ∧ ii 31 σ t ≤ (-280860781/2000000000) := imul_px (-288156721/2000000000) (-280860781/2000000000) hp31 hs31 (by norm_num)
  have hS31 : (-4038250371/1000000000) ≤ SR 31 σ t ∧ SR 31 σ t ≤ (-39269723001/10000000000) := SR_step 30 hS30 hr31 (by norm_num)
  have hI31 : (15603590627/10000000000) ≤ SI 31 σ t ∧ SI 31 σ t ≤ (16760102261/10000000000) := SI_step 30 hI30 hi31 (by norm_num)
  have hL32 := logb32
  have hp32 : (2925937/16777216) ≤ (((32:ℕ)):ℝ)^(-σ) ∧ (((32:ℕ)):ℝ)^(-σ) ≤ (2965823/16777216) := rpow_mid 32 (by norm_num) rp91 rp92 h1 h2
  have hx32 : (4292765/1048576) ≤ t * Real.log (((32:ℕ)):ℝ) ∧ t * Real.log (((32:ℕ)):ℝ) ≤ (4309859/1048576) := imul_nn (4292765/1048576) (4309859/1048576) hT hL32 (by norm_num)
  have hd32 := dtrig _ (8401/2048) (8547/1048576) (by norm_num) hx32
  have hc32 : (-1449560119/2500000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ≤ (-5664461757/10000000000) := cos_encl2 _ (8401/2048) (isub (-1449560119/2500000000) (-5664461757/10000000000) (imul_py (-1432861579/2500000000) (-5731255917/10000000000) pt90.1 hd32.1 (by norm_num)) (imul_nx (-834927/125000000) (834927/125000000) pt90.2 hd32.2 (by norm_num)) (by norm_num))
  have hs32 : (-1030157451/1250000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ≤ (-8147552723/10000000000) := sin_encl2 _ (8401/2048) (iadd (-1030157451/1250000000) (-8147552723/10000000000) (imul_py (-8194542277/10000000000) (-4097135027/5000000000) pt90.2 hd32.1 (by norm_num)) (imul_nx (-46717331/10000000000) (46717331/10000000000) pt90.1 hd32.2 (by norm_num)) (by norm_num))
  have hr32 : (-20499891/200000000) ≤ rr 32 σ t ∧ rr 32 σ t ≤ (-246969733/2500000000) := imul_px (-20499891/200000000) (-246969733/2500000000) hp32 hc32 (by norm_num)
  have hi32 : (-1456863719/10000000000) ≤ ii 32 σ t ∧ ii 32 σ t ≤ (-284185719/2000000000) := imul_px (-1456863719/10000000000) (-284185719/2000000000) hp32 hs32 (by norm_num)
  have hS32 : (-2070374913/500000000) ≤ SR 32 σ t ∧ SR 32 σ t ≤ (-40257601933/10000000000) := SR_step 31 hS31 hr32 (by norm_num)
  have hI32 : (3536681727/2500000000) ≤ SI 32 σ t ∧ SI 32 σ t ≤ (7669586833/5000000000) := SI_step 31 hI31 hi32 (by norm_num)
  have hL33 := logb33
  have hp33 : (1440459/8388608) ≤ (((33:ℕ)):ℝ)^(-σ) ∧ (((33:ℕ)):ℝ)^(-σ) ≤ (2920541/16777216) := rpow_mid 33 (by norm_num) rp94 rp95 h1 h2
  have hx33 : (33835/8192) ≤ t * Real.log (((33:ℕ)):ℝ) ∧ t * Real.log (((33:ℕ)):ℝ) ≤ (33973/8192) := imul_nn (33835/8192) (33973/8192) hT hL33 (by norm_num)
  have hd33 := dtrig _ (2119/512) (69/8192) (by norm_num) hx33
  have hc33 : (-5498320111/10000000000) ≤ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ≤ (-5356642323/10000000000) := cos_encl2 _ (2119/512) (isub (-5498320111/10000000000) (-5356642323/10000000000) (imul_py (-2713788741/5000000000) (-678423119/1250000000) pt93.1 hd33.1 (by norm_num)) (imul_nx (-70742629/10000000000) (70742629/10000000000) pt93.2 hd33.2 (by norm_num)) (by norm_num))
  have hs33 : (-527788039/625000000) ≤ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ≤ (-1670575867/2000000000) := sin_encl2 _ (2119/512) (iadd (-527788039/625000000) (-1670575867/2000000000) (imul_py (-524930809/625000000) (-1679719003/2000000000) pt93.2 hd33.1 (by norm_num)) (imul_nx (-285723/62500000) (285723/62500000) pt93.1 hd33.2 (by norm_num)) (by norm_num))
  have hr33 : (-478567759/5000000000) ≤ rr 33 σ t ∧ rr 33 σ t ≤ (-7186107/78125000) := imul_px (-478567759/5000000000) (-7186107/78125000) hp33 hc33 (by norm_num)
  have hi33 : (-735009483/5000000000) ≤ ii 33 σ t ∧ ii 33 σ t ≤ (-1434323813/10000000000) := imul_px (-735009483/5000000000) (-1434323813/10000000000) hp33 hs33 (by norm_num)
  have hS33 : (-21182316889/5000000000) ≤ SR 33 σ t ∧ SR 33 σ t ≤ (-41177423629/10000000000) := SR_step 32 hS32 hr33 (by norm_num)
  have hI33 : (6338353971/5000000000) ≤ SI 33 σ t ∧ SI 33 σ t ≤ (13904849853/10000000000) := SI_step 32 hI32 hi33 (by norm_num)
  have hL34 := logb34
  have hp34 : (177369/1048576) ≤ (((34:ℕ)):ℝ)^(-σ) ∧ (((34:ℕ)):ℝ)^(-σ) ≤ (2877271/16777216) := rpow_mid 34 (by norm_num) rp97 rp98 h1 h2
  have hx34 : (4367857/1048576) ≤ t * Real.log (((34:ℕ)):ℝ) ∧ t * Real.log (((34:ℕ)):ℝ) ≤ (4385295/1048576) := imul_nn (4367857/1048576) (4385295/1048576) hT hL34 (by norm_num)
  have hd34 := dtrig _ (2137/512) (8719/1048576) (by norm_num) hx34
  have hc34 : (-2600195799/5000000000) ≤ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ≤ (-5057452947/10000000000) := cos_encl2 _ (2137/512) (isub (-2600195799/5000000000) (-5057452947/10000000000) (imul_py (-5129010929/10000000000) (-320552101/625000000) pt96.1 hd34.1 (by norm_num)) (imul_nx (-71380669/10000000000) (71380669/10000000000) pt96.2 hd34.2 (by norm_num)) (by norm_num))
  have hs34 : (-8627125259/10000000000) ≤ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ≤ (-8541532151/10000000000) := sin_encl2 _ (2137/512) (iadd (-8627125259/10000000000) (-8541532151/10000000000) (imul_py (-858447709/1000000000) (-53651127/62500000) pt96.2 hd34.1 (by norm_num)) (imul_nx (-42648169/10000000000) (42648169/10000000000) pt96.1 hd34.2 (by norm_num)) (by norm_num))
  have hr34 : (-445930241/5000000000) ≤ rr 34 σ t ∧ rr 34 σ t ≤ (-427739797/5000000000) := imul_px (-445930241/5000000000) (-427739797/5000000000) hp34 hc34 (by norm_num)
  have hi34 : (-184942613/1250000000) ≤ ii 34 σ t ∧ ii 34 σ t ≤ (-288963893/2000000000) := imul_px (-184942613/1250000000) (-288963893/2000000000) hp34 hs34 (by norm_num)
  have hS34 : (-2162824713/500000000) ≤ SR 34 σ t ∧ SR 34 σ t ≤ (-42032903223/10000000000) := SR_step 33 hS33 hr34 (by norm_num)
  have hI34 : (5598583519/5000000000) ≤ SI 34 σ t ∧ SI 34 σ t ≤ (3115007597/2500000000) := SI_step 33 hI33 hi34 (by norm_num)
  have hL35 := logb35
  have hp35 : (174797/1048576) ≤ (((35:ℕ)):ℝ)^(-σ) ∧ (((35:ℕ)):ℝ)^(-σ) ≤ (1417935/8388608) := rpow_mid 35 (by norm_num) rp100 rp101 h1 h2
  have hx35 : (2201797/524288) ≤ t * Real.log (((35:ℕ)):ℝ) ∧ t * Real.log (((35:ℕ)):ℝ) ≤ (2210619/524288) := imul_nn (2201797/524288) (2210619/524288) hT hL35 (by norm_num)
  have hd35 := dtrig _ (4309/1024) (4411/524288) (by norm_num) hx35
  have hc35 : (-613289247/1250000000) ≤ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ≤ (-4758830219/10000000000) := cos_encl2 _ (4309/1024) (isub (-613289247/1250000000) (-4758830219/10000000000) (imul_py (-4832657617/10000000000) (-2416243289/5000000000) pt99.1 hd35.1 (by norm_num)) (imul_nx (-73656359/10000000000) (73656359/10000000000) pt99.2 hd35.2 (by norm_num)) (by norm_num))
  have hs35 : (-1759079139/2000000000) ≤ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ≤ (-4356884253/5000000000) := sin_encl2 _ (4309/1024) (iadd (-1759079139/2000000000) (-4356884253/5000000000) (imul_py (-350189481/400000000) (-1094303397/1250000000) pt99.2 hd35.1 (by norm_num)) (imul_nx (-4065867/1000000000) (4065867/1000000000) pt99.1 hd35.2 (by norm_num)) (by norm_num))
  have hr35 : (-207329819/2500000000) ≤ rr 35 σ t ∧ rr 35 σ t ≤ (-793294187/10000000000) := imul_px (-207329819/2500000000) (-793294187/10000000000) hp35 hc35 (by norm_num)
  have hi35 : (-1486694741/10000000000) ≤ ii 35 σ t ∧ ii 35 σ t ≤ (-45393127/312500000) := imul_px (-1486694741/10000000000) (-45393127/312500000) hp35 hs35 (by norm_num)
  have hS35 : (-1377681673/312500000) ≤ SR 35 σ t ∧ SR 35 σ t ≤ (-4282619741/1000000000) := SR_step 34 hS34 hr35 (by norm_num)
  have hI35 : (9710472297/10000000000) ≤ SI 35 σ t ∧ SI 35 σ t ≤ (2751862581/2500000000) := SI_step 34 hI34 hi35 (by norm_num)
  have hL36 := logb36
  have hp36 : (2757331/16777216) ≤ (((36:ℕ)):ℝ)^(-σ) ∧ (((36:ℕ)):ℝ)^(-σ) ≤ (2796205/16777216) := rpow_mid 36 (by norm_num) rp103 rp104 h1 h2
  have hx36 : (2219097/524288) ≤ t * Real.log (((36:ℕ)):ℝ) ∧ t * Real.log (((36:ℕ)):ℝ) ≤ (2228135/524288) := imul_nn (2219097/524288) (2228135/524288) hT hL36 (by norm_num)
  have hd36 := dtrig _ (4343/1024) (4519/524288) (by norm_num) hx36
  have hc36 : (-4616163749/10000000000) ≤ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ≤ (-4462393161/10000000000) := cos_encl2 _ (4343/1024) (isub (-4616163749/10000000000) (-4462393161/10000000000) (imul_py (-2269681383/5000000000) (-141849817/312500000) pt102.1 hd36.1 (by norm_num)) (imul_nx (-76800983/10000000000) (76800983/10000000000) pt102.2 hd36.2 (by norm_num)) (by norm_num))
  have hs36 : (-8949467671/10000000000) ≤ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ≤ (-2217721087/2500000000) := sin_encl2 _ (4343/1024) (iadd (-8949467671/10000000000) (-2217721087/2500000000) (imul_py (-8910341503/10000000000) (-2227502629/2500000000) pt102.2 hd36.1 (by norm_num)) (imul_nx (-4890771/1250000000) (4890771/1250000000) pt102.1 hd36.2 (by norm_num)) (by norm_num))
  have hr36 : (-769361267/10000000000) ≤ rr 36 σ t ∧ rr 36 σ t ≤ (-183348283/2500000000) := imul_px (-769361267/10000000000) (-183348283/2500000000) hp36 hc36 (by norm_num)
  have hi36 : (-149157919/1000000000) ≤ ii 36 σ t ∧ ii 36 σ t ≤ (-1457927489/10000000000) := imul_px (-149157919/1000000000) (-1457927489/10000000000) hp36 hs36 (by norm_num)
  have hS36 : (-44855174803/10000000000) ≤ SR 36 σ t ∧ SR 36 σ t ≤ (-21779795271/5000000000) := SR_step 35 hS35 hr36 (by norm_num)
  have hI36 : (8218893107/10000000000) ≤ SI 36 σ t ∧ SI 36 σ t ≤ (1909904567/2000000000) := SI_step 35 hI35 hi36 (by norm_num)
  have hL37 := logb37
  have hp37 : (679881/4194304) ≤ (((37:ℕ)):ℝ)^(-σ) ∧ (((37:ℕ)):ℝ)^(-σ) ≤ (172385/1048576) := rpow_mid 37 (by norm_num) rp106 rp107 h1 h2
  have hx37 : (279537/65536) ≤ t * Real.log (((37:ℕ)):ℝ) ∧ t * Real.log (((37:ℕ)):ℝ) ≤ (280655/65536) := imul_nn (279537/65536) (280655/65536) hT hL37 (by norm_num)
  have hd37 := dtrig _ (8753/2048) (559/65536) (by norm_num) hx37
  have hc37 : (-4322713407/10000000000) ≤ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ≤ (-4168102941/10000000000) := cos_encl2 _ (8753/2048) (isub (-4322713407/10000000000) (-4168102941/10000000000) (imul_py (-849097079/2000000000) (-4245330953/10000000000) pt105.1 hd37.1 (by norm_num)) (imul_nx (-19307003/2500000000) (19307003/2500000000) pt105.2 hd37.2 (by norm_num)) (by norm_num))
  have hs37 : (-2272566087/2500000000) ≤ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ≤ (-450875493/500000000) := sin_encl2 _ (8753/2048) (iadd (-2272566087/2500000000) (-450875493/500000000) (imul_py (-9054051787/10000000000) (-9053722421/10000000000) pt105.2 hd37.1 (by norm_num)) (imul_nx (-36212561/10000000000) (36212561/10000000000) pt105.1 hd37.2 (by norm_num)) (by norm_num))
  have hr37 : (-710650397/10000000000) ≤ rr 37 σ t ∧ rr 37 σ t ≤ (-337816953/5000000000) := imul_px (-710650397/10000000000) (-337816953/5000000000) hp37 hc37 (by norm_num)
  have hi37 : (-747215853/5000000000) ≤ ii 37 σ t ∧ ii 37 σ t ≤ (-4567827/31250000) := imul_px (-747215853/5000000000) (-4567827/31250000) hp37 hs37 (by norm_num)
  have hS37 : (-113914563/25000000) ≤ SR 37 σ t ∧ SR 37 σ t ≤ (-345587691/78125000) := SR_step 36 hS36 hr37 (by norm_num)
  have hI37 : (6724461401/10000000000) ≤ SI 37 σ t ∧ SI 37 σ t ≤ (1617563639/2000000000) := SI_step 36 hI36 hi37 (by norm_num)
  have hL38 := logb38
  have hp38 : (1341611/8388608) ≤ (((38:ℕ)):ℝ)^(-σ) ∧ (((38:ℕ)):ℝ)^(-σ) ≤ (1360813/8388608) := rpow_mid 38 (by norm_num) rp109 rp110 h1 h2
  have hx38 : (563203/131072) ≤ t * Real.log (((38:ℕ)):ℝ) ∧ t * Real.log (((38:ℕ)):ℝ) ≤ (565501/131072) := imul_nn (563203/131072) (565501/131072) hT hL38 (by norm_num)
  have hd38 := dtrig _ (4409/1024) (1149/131072) (by norm_num) hx38
  have hc38 : (-1009136479/2500000000) ≤ Real.cos (t * Real.log (((38:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((38:ℕ)):ℝ)) ≤ (-242210817/625000000) := cos_encl2 _ (4409/1024) (isub (-1009136479/2500000000) (-242210817/625000000) (imul_py (-494504437/1250000000) (-988970873/2500000000) pt108.1 hd38.1 (by norm_num)) (imul_nx (-4025521/500000000) (4025521/500000000) pt108.2 hd38.2 (by norm_num)) (by norm_num))
  have hs38 : (-9218893099/10000000000) ≤ Real.sin (t * Real.log (((38:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((38:ℕ)):ℝ)) ≤ (-9149181619/10000000000) := sin_encl2 _ (4409/1024) (iadd (-9218893099/10000000000) (-9149181619/10000000000) (imul_py (-4592106901/5000000000) (-2295965229/2500000000) pt108.2 hd38.1 (by norm_num)) (imul_nx (-34679297/10000000000) (34679297/10000000000) pt108.1 hd38.2 (by norm_num)) (by norm_num))
  have hr38 : (-654814739/10000000000) ≤ rr 38 σ t ∧ rr 38 σ t ≤ (-619798081/10000000000) := imul_px (-654814739/10000000000) (-619798081/10000000000) hp38 hc38 (by norm_num)
  have hi38 : (-1495503137/10000000000) ≤ ii 38 σ t ∧ ii 38 σ t ≤ (-292650287/2000000000) := imul_px (-1495503137/10000000000) (-292650287/2000000000) hp38 hs38 (by norm_num)
  have hS38 : (-46220639939/10000000000) ≤ SR 38 σ t ∧ SR 38 σ t ≤ (-44855022529/10000000000) := SR_step 37 hS37 hr38 (by norm_num)
  have hI38 : (653619783/1250000000) ≤ SI 38 σ t ∧ SI 38 σ t ≤ (165614169/250000000) := SI_step 37 hI37 hi38 (by norm_num)
  have hL39 := logb39
  have hp39 : (1324165/8388608) ≤ (((39:ℕ)):ℝ)^(-σ) ∧ (((39:ℕ)):ℝ)^(-σ) ≤ (2686507/16777216) := rpow_mid 39 (by norm_num) rp112 rp113 h1 h2
  have hx39 : (2268657/524288) ≤ t * Real.log (((39:ℕ)):ℝ) ∧ t * Real.log (((39:ℕ)):ℝ) ≤ (2277903/524288) := imul_nn (2268657/524288) (2277903/524288) hT hL39 (by norm_num)
  have hd39 := dtrig _ (555/128) (4623/524288) (by norm_num) hx39
  have hc39 : (-3758229717/10000000000) ≤ Real.cos (t * Real.log (((39:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((39:ℕ)):ℝ)) ≤ (-1797041247/5000000000) := cos_encl2 _ (555/128) (isub (-3758229717/10000000000) (-1797041247/5000000000) (imul_py (-919056891/2500000000) (-3676084647/10000000000) pt111.1 hd39.1 (by norm_num)) (imul_nx (-82002153/10000000000) (82002153/10000000000) pt111.2 hd39.2 (by norm_num)) (by norm_num))
  have hs39 : (-4666082909/5000000000) ≤ Real.sin (t * Real.log (((39:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((39:ℕ)):ℝ)) ≤ (-4633486369/5000000000) := sin_encl2 _ (555/128) (iadd (-4666082909/5000000000) (-4633486369/5000000000) (imul_py (-4649875023/5000000000) (-929938851/1000000000) pt111.2 hd39.1 (by norm_num)) (imul_nx (-8103943/2500000000) (8103943/2500000000) pt111.1 hd39.2 (by norm_num)) (by norm_num))
  have hr39 : (-601798919/10000000000) ≤ rr 39 σ t ∧ rr 39 σ t ≤ (-567335873/10000000000) := imul_px (-601798919/10000000000) (-567335873/10000000000) hp39 hc39 (by norm_num)
  have hi39 : (-747171903/5000000000) ≤ ii 39 σ t ∧ ii 39 σ t ≤ (-292563461/2000000000) := imul_px (-747171903/5000000000) (-292563461/2000000000) hp39 hs39 (by norm_num)
  have hS39 : (-23411219429/5000000000) ≤ SR 39 σ t ∧ SR 39 σ t ≤ (-22711179201/5000000000) := SR_step 38 hS38 hr39 (by norm_num)
  have hI39 : (1867307229/5000000000) ≤ SI 39 σ t ∧ SI 39 σ t ≤ (1032349891/2000000000) := SI_step 38 hI38 hi39 (by norm_num)
  have hL40 := logb40
  have hp40 : (1307379/8388608) ≤ (((40:ℕ)):ℝ)^(-σ) ∧ (((40:ℕ)):ℝ)^(-σ) ≤ (2652713/16777216) := rpow_mid 40 (by norm_num) rp115 rp116 h1 h2
  have hx40 : (2284579/524288) ≤ t * Real.log (((40:ℕ)):ℝ) ∧ t * Real.log (((40:ℕ)):ℝ) ≤ (2293725/524288) := imul_nn (2284579/524288) (2293725/524288) hT hL40 (by norm_num)
  have hd40 := dtrig _ (4471/1024) (4573/524288) (by norm_num) hx40
  have hc40 : (-3475099363/10000000000) ≤ Real.cos (t * Real.log (((40:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((40:ℕ)):ℝ)) ≤ (-1655436479/5000000000) := cos_encl2 _ (4471/1024) (isub (-3475099363/10000000000) (-1655436479/5000000000) (imul_py (-424131337/1250000000) (-27143373/80000000) pt114.1 hd40.1 (by norm_num)) (imul_nx (-82048667/10000000000) (82048667/10000000000) pt114.2 hd40.2 (by norm_num)) (by norm_num))
  have hs40 : (-9436359121/10000000000) ≤ Real.sin (t * Real.log (((40:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((40:ℕ)):ℝ)) ≤ (-9376810843/10000000000) := sin_encl2 _ (4471/1024) (iadd (-9436359121/10000000000) (-9376810843/10000000000) (imul_py (-1175845487/1250000000) (-2351601517/2500000000) pt114.2 hd40.1 (by norm_num)) (imul_nx (-1183809/400000000) (1183809/400000000) pt114.1 hd40.2 (by norm_num)) (by norm_num))
  have hr40 : (-549461917/10000000000) ≤ rr 40 σ t ∧ rr 40 σ t ≤ (-516005251/10000000000) := imul_px (-549461917/10000000000) (-516005251/10000000000) hp40 hc40 (by norm_num)
  have hi40 : (-746010319/5000000000) ≤ ii 40 σ t ∧ ii 40 σ t ≤ (-730696057/5000000000) := imul_px (-746010319/5000000000) (-730696057/5000000000) hp40 hs40 (by norm_num)
  have hS40 : (-1894876031/400000000) ≤ SR 40 σ t ∧ SR 40 σ t ≤ (-45938363653/10000000000) := SR_step 39 hS39 hr40 (by norm_num)
  have hI40 : (112129691/500000000) ≤ SI 40 σ t ∧ SI 40 σ t ≤ (3700357341/10000000000) := SI_step 39 hI39 hi40 (by norm_num)
  have hL41 := logb41
  have hp41 : (322803/2097152) ≤ (((41:ℕ)):ℝ)^(-σ) ∧ (((41:ℕ)):ℝ)^(-σ) ≤ (2620163/16777216) := rpow_mid 41 (by norm_num) rp118 rp119 h1 h2
  have hx41 : (4599743/1048576) ≤ t * Real.log (((41:ℕ)):ℝ) ∧ t * Real.log (((41:ℕ)):ℝ) ≤ (4618305/1048576) := imul_nn (4599743/1048576) (4618305/1048576) hT hL41 (by norm_num)
  have hd41 := dtrig _ (4501/1024) (9281/1048576) (by norm_num) hx41
  have hc41 : (-1600074519/5000000000) ≤ Real.cos (t * Real.log (((41:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((41:ℕ)):ℝ)) ≤ (-606363899/2000000000) := cos_encl2 _ (4501/1024) (isub (-1600074519/5000000000) (-606363899/2000000000) (imul_py (-194752831/625000000) (-3115923237/10000000000) pt117.1 hd41.1 (by norm_num)) (imul_nx (-42051871/5000000000) (42051871/5000000000) pt117.2 hd41.2 (by norm_num)) (by norm_num))
  have hs41 : (-9529699079/10000000000) ≤ Real.sin (t * Real.log (((41:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((41:ℕ)):ℝ)) ≤ (-118427079/125000000) := sin_encl2 _ (4501/1024) (iadd (-9529699079/10000000000) (-118427079/125000000) (imul_py (-4751059401/5000000000) (-9501746597/10000000000) pt117.2 hd41.1 (by norm_num)) (imul_nx (-27580277/10000000000) (27580277/10000000000) pt117.1 hd41.2 (by norm_num)) (by norm_num))
  have hr41 : (-124944927/2500000000) ≤ rr 41 σ t ∧ rr 41 σ t ≤ (-233335597/5000000000) := imul_px (-124944927/2500000000) (-233335597/5000000000) hp41 hc41 (by norm_num)
  have hi41 : (-1488290127/10000000000) ≤ ii 41 σ t ∧ ii 41 σ t ≤ (-1458305983/10000000000) := imul_px (-1488290127/10000000000) (-1458305983/10000000000) hp41 hs41 (by norm_num)
  have hS41 : (-47871680483/10000000000) ≤ SR 41 σ t ∧ SR 41 σ t ≤ (-46405034847/10000000000) := SR_step 40 hS40 hr41 (by norm_num)
  have hI41 : (754303693/10000000000) ≤ SI 41 σ t ∧ SI 41 σ t ≤ (1121025679/5000000000) := SI_step 40 hI40 hi41 (by norm_num)
  have hL42 := logb42
  have hp42 : (318907/2097152) ≤ (((42:ℕ)):ℝ)^(-σ) ∧ (((42:ℕ)):ℝ)^(-σ) ≤ (2588783/16777216) := rpow_mid 42 (by norm_num) rp121 rp122 h1 h2
  have hx42 : (4629477/1048576) ≤ t * Real.log (((42:ℕ)):ℝ) ∧ t * Real.log (((42:ℕ)):ℝ) ≤ (4647963/1048576) := imul_nn (4629477/1048576) (4647963/1048576) hT hL42 (by norm_num)
  have hd42 := dtrig _ (2265/512) (9243/1048576) (by norm_num) hx42
  have hc42 : (-1465116181/5000000000) ≤ Real.cos (t * Real.log (((42:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((42:ℕ)):ℝ)) ≤ (-2761114639/10000000000) := cos_encl2 _ (2265/512) (isub (-1465116181/5000000000) (-2761114639/10000000000) (imul_py (-142286439/500000000) (-2845618221/10000000000) pt120.1 hd42.1 (by norm_num)) (imul_nx (-42251791/5000000000) (42251791/5000000000) pt120.2 hd42.2 (by norm_num)) (by norm_num))
  have hs42 : (-9611628661/10000000000) ≤ Real.sin (t * Real.log (((42:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((42:ℕ)):ℝ)) ≤ (-956108709/1000000000) := sin_encl2 _ (2265/512) (iadd (-9611628661/10000000000) (-956108709/1000000000) (imul_py (-9586544097/10000000000) (-4793085827/5000000000) pt120.2 hd42.1 (by norm_num)) (imul_nx (-6271141/2500000000) (6271141/2500000000) pt120.1 hd42.2 (by norm_num)) (by norm_num))
  have hr42 : (-113036271/2500000000) ≤ rr 42 σ t ∧ rr 42 σ t ≤ (-104968403/2500000000) := imul_px (-113036271/2500000000) (-104968403/2500000000) hp42 hc42 (by norm_num)
  have hi42 : (-741553929/5000000000) ≤ ii 42 σ t ∧ ii 42 σ t ≤ (-726961517/5000000000) := imul_px (-741553929/5000000000) (-726961517/5000000000) hp42 hs42 (by norm_num)
  have hS42 : (-48323825567/10000000000) ≤ SR 42 σ t ∧ SR 42 σ t ≤ (-46824908459/10000000000) := SR_step 41 hS41 hr42 (by norm_num)
  have hI42 : (-145760833/2000000000) ≤ SI 42 σ t ∧ SI 42 σ t ≤ (197032081/2500000000) := SI_step 41 hI41 hi42 (by norm_num)
  have hL43 := logb43
  have hp43 : (78787/524288) ≤ (((43:ℕ)):ℝ)^(-σ) ∧ (((43:ℕ)):ℝ)^(-σ) ≤ (319813/2097152) := rpow_mid 43 (by norm_num) rp124 rp125 h1 h2
  have hx43 : (582323/131072) ≤ t * Real.log (((43:ℕ)):ℝ) ∧ t * Real.log (((43:ℕ)):ℝ) ≤ (584653/131072) := imul_nn (582323/131072) (584653/131072) hT hL43 (by norm_num)
  have hd43 := dtrig _ (9117/2048) (1165/131072) (by norm_num) hx43
  have hc43 : (-665931637/2500000000) ≤ Real.cos (t * Real.log (((43:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((43:ℕ)):ℝ)) ≤ (-1245933931/5000000000) := cos_encl2 _ (9117/2048) (isub (-665931637/2500000000) (-1245933931/5000000000) (imul_py (-2577848119/10000000000) (-2577746291/10000000000) pt123.1 hd43.1 (by norm_num)) (imul_nx (-85878429/10000000000) (85878429/10000000000) pt123.2 hd43.2 (by norm_num)) (by norm_num))
  have hs43 : (-1936987219/2000000000) ≤ Real.sin (t * Real.log (((43:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((43:ℕ)):ℝ)) ≤ (-9638729349/10000000000) := sin_encl2 _ (9117/2048) (iadd (-1936987219/2000000000) (-9638729349/10000000000) (imul_py (-193240471/200000000) (-4830820947/5000000000) pt123.2 hd43.1 (by norm_num)) (imul_nx (-4582509/2000000000) (4582509/2000000000) pt123.1 hd43.2 (by norm_num)) (by norm_num))
  have hr43 : (-81242979/2000000000) ≤ rr 43 σ t ∧ rr 43 σ t ≤ (-9361591/250000000) := imul_px (-81242979/2000000000) (-9361591/250000000) hp43 hc43 (by norm_num)
  have hi43 : (-738470189/5000000000) ≤ ii 43 σ t ∧ ii 43 σ t ≤ (-1448453081/10000000000) := imul_px (-738470189/5000000000) (-1448453081/10000000000) hp43 hs43 (by norm_num)
  have hS43 : (-24365020231/5000000000) ≤ SR 43 σ t ∧ SR 43 σ t ≤ (-47199372099/10000000000) := SR_step 42 hS42 hr43 (by norm_num)
  have hI43 : (-2205744543/10000000000) ≤ SI 43 σ t ∧ SI 43 σ t ≤ (-660324757/10000000000) := SI_step 42 hI42 hi43 (by norm_num)
  have hL44 := logb44
  have hp44 : (2492145/16777216) ≤ (((44:ℕ)):ℝ)^(-σ) ∧ (((44:ℕ)):ℝ)^(-σ) ≤ (2529263/16777216) := rpow_mid 44 (by norm_num) rp127 rp128 h1 h2
  have hx44 : (1171803/262144) ≤ t * Real.log (((44:ℕ)):ℝ) ∧ t * Real.log (((44:ℕ)):ℝ) ≤ (1176485/262144) := imul_nn (1171803/262144) (1176485/262144) hT hL44 (by norm_num)
  have hd44 := dtrig _ (9173/2048) (2341/262144) (by norm_num) hx44
  have hc44 : (-479920489/2000000000) ≤ Real.cos (t * Real.log (((44:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((44:ℕ)):ℝ)) ≤ (-2225748217/10000000000) := cos_encl2 _ (9173/2048) (isub (-479920489/2000000000) (-2225748217/10000000000) (imul_py (-2312721441/10000000000) (-2312629221/10000000000) pt126.1 hd44.1 (by norm_num)) (imul_nx (-21720251/2500000000) (21720251/2500000000) pt126.2 hd44.2 (by norm_num)) (by norm_num))
  have hs44 : (-2437386013/2500000000) ≤ Real.sin (t * Real.log (((44:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((44:ℕ)):ℝ)) ≤ (-4853924979/5000000000) := sin_encl2 _ (9173/2048) (iadd (-2437386013/2500000000) (-4853924979/5000000000) (imul_py (-2432222743/2500000000) (-4864251519/5000000000) pt126.2 hd44.1 (by norm_num)) (imul_nx (-516327/250000000) (516327/250000000) pt126.1 hd44.2 (by norm_num)) (by norm_num))
  have hr44 : (-361754041/10000000000) ≤ rr 44 σ t ∧ rr 44 σ t ≤ (-165310123/5000000000) := imul_px (-361754041/10000000000) (-165310123/5000000000) hp44 hc44 (by norm_num)
  have hi44 : (-293960107/2000000000) ≤ ii 44 σ t ∧ ii 44 σ t ≤ (-180254651/1250000000) := imul_px (-293960107/2000000000) (-180254651/1250000000) hp44 hs44 (by norm_num)
  have hS44 : (-49091794503/10000000000) ≤ SR 44 σ t ∧ SR 44 σ t ≤ (-9505998469/2000000000) := SR_step 43 hS43 hr44 (by norm_num)
  have hI44 : (-1837772539/5000000000) ≤ SI 44 σ t ∧ SI 44 σ t ≤ (-420472393/2000000000) := SI_step 43 hI43 hi44 (by norm_num)
  have hL45 := logb45
  have hp45 : (2464083/16777216) ≤ (((45:ℕ)):ℝ)^(-σ) ∧ (((45:ℕ)):ℝ)^(-σ) ≤ (1250501/8388608) := rpow_mid 45 (by norm_num) rp130 rp131 h1 h2
  have hx45 : (4714689/1048576) ≤ t * Real.log (((45:ℕ)):ℝ) ∧ t * Real.log (((45:ℕ)):ℝ) ≤ (4733759/1048576) := imul_nn (4714689/1048576) (4733759/1048576) hT hL45 (by norm_num)
  have hd45 := dtrig _ (9227/2048) (9535/1048576) (by norm_num) hx45
  have hc45 : (-42888301/200000000) ≤ Real.cos (t * Real.log (((45:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((45:ℕ)):ℝ)) ≤ (-1966347533/10000000000) := cos_encl2 _ (9227/2048) (isub (-42888301/200000000) (-1966347533/10000000000) (imul_py (-1027711891/5000000000) (-2055338801/10000000000) pt129.1 hd45.1 (by norm_num)) (imul_nx (-22247817/2500000000) (22247817/2500000000) pt129.2 hd45.2 (by norm_num)) (by norm_num))
  have hs45 : (-1961034543/2000000000) ≤ Real.sin (t * Real.log (((45:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((45:ℕ)):ℝ)) ≤ (-4883693497/5000000000) := sin_encl2 _ (9227/2048) (iadd (-1961034543/2000000000) (-4883693497/5000000000) (imul_py (-9786482161/10000000000) (-2446519387/2500000000) pt129.2 hd45.1 (by norm_num)) (imul_nx (-9345277/5000000000) (9345277/5000000000) pt129.1 hd45.2 (by norm_num)) (by norm_num))
  have hr45 : (-9989713/312500000) ≤ rr 45 σ t ∧ rr 45 σ t ≤ (-288799019/10000000000) := imul_px (-9989713/312500000) (-288799019/10000000000) hp45 hc45 (by norm_num)
  have hi45 : (-292334039/2000000000) ≤ ii 45 σ t ∧ ii 45 σ t ≤ (-717271931/5000000000) := imul_px (-292334039/2000000000) (-717271931/5000000000) hp45 hs45 (by norm_num)
  have hS45 : (-49411465319/10000000000) ≤ SR 45 σ t ∧ SR 45 σ t ≤ (-11954697841/2500000000) := SR_step 44 hS44 hr45 (by norm_num)
  have hI45 : (-5137215273/10000000000) ≤ SI 45 σ t ∧ SI 45 σ t ≤ (-3536905827/10000000000) := SI_step 44 hI44 hi45 (by norm_num)
  have hL46 := logb46
  have hp46 : (2436943/16777216) ≤ (((46:ℕ)):ℝ)^(-σ) ∧ (((46:ℕ)):ℝ)^(-σ) ≤ (618417/4194304) := rpow_mid 46 (by norm_num) rp133 rp134 h1 h2
  have hx46 : (4742271/1048576) ≤ t * Real.log (((46:ℕ)):ℝ) ∧ t * Real.log (((46:ℕ)):ℝ) ≤ (4761473/1048576) := imul_nn (4742271/1048576) (4761473/1048576) hT hL46 (by norm_num)
  have hd46 := dtrig _ (9281/2048) (9601/1048576) (by norm_num) hx46
  have hc46 : (-235846187/1250000000) ≤ Real.cos (t * Real.log (((46:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((46:ℕ)):ℝ)) ≤ (-213318703/1250000000) := cos_encl2 _ (9281/2048) (isub (-235846187/1250000000) (-213318703/1250000000) (imul_py (-898348609/5000000000) (-898310951/5000000000) pt132.1 hd46.1 (by norm_num)) (imul_nx (-45036139/5000000000) (45036139/5000000000) pt132.2 hd46.2 (by norm_num)) (by norm_num))
  have hs46 : (-985372087/1000000000) ≤ Real.sin (t * Real.log (((46:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((46:ℕ)):ℝ)) ≤ (-9820406571/10000000000) := sin_encl2 _ (9281/2048) (iadd (-985372087/1000000000) (-9820406571/10000000000) (imul_py (-4918634951/5000000000) (-9836857539/10000000000) pt132.2 hd46.1 (by norm_num)) (imul_nx (-2056371/1250000000) (2056371/1250000000) pt132.1 hd46.2 (by norm_num)) (by norm_num))
  have hr46 : (-139094631/5000000000) ≤ rr 46 σ t ∧ rr 46 σ t ≤ (-12394083/500000000) := imul_px (-139094631/5000000000) (-12394083/500000000) hp46 hc46 (by norm_num)
  have hi46 : (-726426661/5000000000) ≤ ii 46 σ t ∧ ii 46 σ t ≤ (-178305589/1250000000) := imul_px (-726426661/5000000000) (-178305589/1250000000) hp46 hs46 (by norm_num)
  have hS46 : (-49689654581/10000000000) ≤ SR 46 σ t ∧ SR 46 σ t ≤ (-375520883/78125000) := SR_step 45 hS45 hr46 (by norm_num)
  have hI46 : (-1318013719/2000000000) ≤ SI 46 σ t ∧ SI 46 σ t ≤ (-4963350539/10000000000) := SI_step 45 hI45 hi46 (by norm_num)
  have hL47 := logb47
  have hp47 : (602669/4194304) ≤ (((47:ℕ)):ℝ)^(-σ) ∧ (((47:ℕ)):ℝ)^(-σ) ≤ (2447211/16777216) := rpow_mid 47 (by norm_num) rp136 rp137 h1 h2
  have hx47 : (4768909/1048576) ≤ t * Real.log (((47:ℕ)):ℝ) ∧ t * Real.log (((47:ℕ)):ℝ) ≤ (4788083/1048576) := imul_nn (4768909/1048576) (4788083/1048576) hT hL47 (by norm_num)
  have hd47 := dtrig _ (9333/2048) (9587/1048576) (by norm_num) hx47
  have hc47 : (-204587437/1250000000) ≤ Real.cos (t * Real.log (((47:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((47:ℕ)):ℝ)) ≤ (-727988439/5000000000) := cos_encl2 _ (9333/2048) (isub (-204587437/1250000000) (-727988439/5000000000) (imul_py (-193296313/1250000000) (-154630587/1000000000) pt135.1 hd47.1 (by norm_num)) (imul_nx (-2822781/312500000) (2822781/312500000) pt135.2 hd47.2 (by norm_num)) (by norm_num))
  have hs47 : (-1978770349/2000000000) ≤ Real.sin (t * Real.log (((47:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((47:ℕ)):ℝ)) ≤ (-4932581131/5000000000) := sin_encl2 _ (9333/2048) (iadd (-1978770349/2000000000) (-4932581131/5000000000) (imul_py (-9879713471/10000000000) (-1234912567/1250000000) pt135.2 hd47.1 (by norm_num)) (imul_nx (-7069137/5000000000) (7069137/5000000000) pt135.1 hd47.2 (by norm_num)) (by norm_num))
  have hr47 : (-47747481/2000000000) ≤ rr 47 σ t ∧ rr 47 σ t ≤ (-104602829/5000000000) := imul_px (-47747481/2000000000) (-104602829/5000000000) hp47 hc47 (by norm_num)
  have hi47 : (-721584047/5000000000) ≤ ii 47 σ t ∧ ii 47 σ t ≤ (-141750037/1000000000) := imul_px (-721584047/5000000000) (-141750037/1000000000) hp47 hs47 (by norm_num)
  have hS47 : (-24964195993/5000000000) ≤ SR 47 σ t ∧ SR 47 σ t ≤ (-24137939341/5000000000) := SR_step 46 hS46 hr47 (by norm_num)
  have hI47 : (-8033236689/10000000000) ≤ SI 47 σ t ∧ SI 47 σ t ≤ (-6380850909/10000000000) := SI_step 46 hI46 hi47 (by norm_num)
  have hL48 := logb48
  have hp48 : (2385237/16777216) ≤ (((48:ℕ)):ℝ)^(-σ) ∧ (((48:ℕ)):ℝ)^(-σ) ≤ (2421585/16777216) := rpow_mid 48 (by norm_num) rp139 rp140 h1 h2
  have hx48 : (4794987/1048576) ≤ t * Real.log (((48:ℕ)):ℝ) ∧ t * Real.log (((48:ℕ)):ℝ) ≤ (4814229/1048576) := imul_nn (4794987/1048576) (4814229/1048576) hT hL48 (by norm_num)
  have hd48 := dtrig _ (1173/256) (9621/1048576) (by norm_num) hx48
  have hc48 : (-695431493/5000000000) ≤ Real.cos (t * Real.log (((48:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((48:ℕ)):ℝ)) ≤ (-60442961/500000000) := cos_encl2 _ (1173/256) (isub (-695431493/5000000000) (-60442961/500000000) (imul_py (-649944231/5000000000) (-81239609/625000000) pt138.1 hd48.1 (by norm_num)) (imul_nx (-22743631/2500000000) (22743631/2500000000) pt138.2 hd48.2 (by norm_num)) (by norm_num))
  have hs48 : (-992708143/1000000000) ≤ Real.sin (t * Real.log (((48:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((48:ℕ)):ℝ)) ≤ (-9902810333/10000000000) := sin_encl2 _ (1173/256) (iadd (-992708143/1000000000) (-9902810333/10000000000) (imul_py (-4957577281/5000000000) (-9914737201/10000000000) pt138.2 hd48.1 (by norm_num)) (imul_nx (-2981717/2500000000) (2981717/2500000000) pt138.1 hd48.2 (by norm_num)) (by norm_num))
  have hr48 : (-3136781/156250000) ≤ rr 48 σ t ∧ rr 48 σ t ≤ (-17186497/1000000000) := imul_px (-3136781/156250000) (-17186497/1000000000) hp48 hc48 (by norm_num)
  have hi48 : (-716426119/5000000000) ≤ ii 48 σ t ∧ ii 48 σ t ≤ (-351973617/2500000000) := imul_px (-716426119/5000000000) (-351973617/2500000000) hp48 hs48 (by norm_num)
  have hS48 : (-5012914597/1000000000) ≤ SR 48 σ t ∧ SR 48 σ t ≤ (-12111935913/2500000000) := SR_step 47 hS47 hr48 (by norm_num)
  have hI48 : (-9466088927/10000000000) ≤ SI 48 σ t ∧ SI 48 σ t ≤ (-7788745377/10000000000) := SI_step 47 hI47 hi48 (by norm_num)
  have hL49 := logb49
  have hp49 : (1180291/8388608) ≤ (((49:ℕ)):ℝ)^(-σ) ∧ (((49:ℕ)):ℝ)^(-σ) ≤ (599187/4194304) := rpow_mid 49 (by norm_num) rp142 rp143 h1 h2
  have hx49 : (2410263/524288) ≤ t * Real.log (((49:ℕ)):ℝ) ∧ t * Real.log (((49:ℕ)):ℝ) ≤ (2419945/524288) := imul_nn (2410263/524288) (2419945/524288) hT hL49 (by norm_num)
  have hd49 := dtrig _ (4717/1024) (4841/524288) (by norm_num) hx49
  have hc49 : (-45970919/400000000) ≤ Real.cos (t * Real.log (((49:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((49:ℕ)):ℝ)) ≤ (-482796901/5000000000) := cos_encl2 _ (4717/1024) (isub (-45970919/400000000) (-482796901/5000000000) (imul_py (-132181991/1250000000) (-1057410849/10000000000) pt141.1 hd49.1 (by norm_num)) (imul_nx (-91817047/10000000000) (91817047/10000000000) pt141.2 hd49.2 (by norm_num)) (by norm_num))
  have hs49 : (-4976848081/5000000000) ≤ Real.sin (t * Real.log (((49:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((49:ℕ)):ℝ)) ≤ (-9933744279/10000000000) := sin_encl2 _ (4717/1024) (iadd (-4976848081/5000000000) (-9933744279/10000000000) (imul_py (-9943932169/10000000000) (-621469267/625000000) pt141.2 hd49.1 (by norm_num)) (imul_nx (-9763993/10000000000) (9763993/10000000000) pt141.1 hd49.2 (by norm_num)) (by norm_num))
  have hr49 : (-3283641/200000000) ≤ rr 49 σ t ∧ rr 49 σ t ≤ (-67930321/5000000000) := imul_px (-3283641/200000000) (-67930321/5000000000) hp49 hc49 (by norm_num)
  have hi49 : (-142195829/1000000000) ≤ ii 49 σ t ∧ ii 49 σ t ≤ (-698847113/5000000000) := imul_px (-142195829/1000000000) (-698847113/5000000000) hp49 hs49 (by norm_num)
  have hS49 : (-2514666401/500000000) ≤ SR 49 σ t ∧ SR 49 σ t ≤ (-24291802147/5000000000) := SR_step 48 hS48 hr49 (by norm_num)
  have hI49 : (-10888047217/10000000000) ≤ SI 49 σ t ∧ SI 49 σ t ≤ (-9186439603/10000000000) := SI_step 48 hI48 hi49 (by norm_num)
  have hL50 := logb50
  have hp50 : (73021/524288) ≤ (((50:ℕ)):ℝ)^(-σ) ∧ (((50:ℕ)):ℝ)^(-σ) ≤ (2372659/16777216) := rpow_mid 50 (by norm_num) rp145 rp146 h1 h2
  have hx50 : (2422775/524288) ≤ t * Real.log (((50:ℕ)):ℝ) ∧ t * Real.log (((50:ℕ)):ℝ) ≤ (2432521/524288) := imul_nn (2422775/524288) (2432521/524288) hT hL50 (by norm_num)
  have hd50 := dtrig _ (9483/2048) (4873/524288) (by norm_num) hx50
  have hc50 : (-182378457/2000000000) ≤ Real.cos (t * Real.log (((50:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((50:ℕ)):ℝ)) ≤ (-363295791/5000000000) := cos_encl2 _ (9483/2048) (isub (-182378457/2000000000) (-363295791/5000000000) (imul_py (-204814907/2500000000) (-819224239/10000000000) pt144.1 hd50.1 (by norm_num)) (imul_nx (-92632657/10000000000) (92632657/10000000000) pt144.2 hd50.2 (by norm_num)) (by norm_num))
  have hs50 : (-9973998799/10000000000) ≤ Real.sin (t * Real.log (((50:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((50:ℕ)):ℝ)) ≤ (-2489584769/2500000000) := sin_encl2 _ (9483/2048) (iadd (-9973998799/10000000000) (-2489584769/2500000000) (imul_py (-4983192091/5000000000) (-9965953693/10000000000) pt144.2 hd50.1 (by norm_num)) (imul_nx (-7614617/10000000000) (7614617/10000000000) pt144.1 hd50.2 (by norm_num)) (by norm_num))
  have hr50 : (-32240293/2500000000) ≤ rr 50 σ t ∧ rr 50 σ t ≤ (-20239427/2000000000) := imul_px (-32240293/2500000000) (-20239427/2000000000) hp50 hc50 (by norm_num)
  have hi50 : (-17631723/125000000) ≤ ii 50 σ t ∧ ii 50 σ t ≤ (-1386962657/10000000000) := imul_px (-17631723/125000000) (-1386962657/10000000000) hp50 hs50 (by norm_num)
  have hS50 : (-6302786149/1250000000) ≤ SR 50 σ t ∧ SR 50 σ t ≤ (-48684801429/10000000000) := SR_step 49 hS49 hr50 (by norm_num)
  have hI50 : (-12298585057/10000000000) ≤ SI 50 σ t ∧ SI 50 σ t ≤ (-528670113/500000000) := SI_step 49 hI49 hi50 (by norm_num)
  have hL51 := logb51
  have hp51 : (2313471/16777216) ≤ (((51:ℕ)):ℝ)^(-σ) ∧ (((51:ℕ)):ℝ)^(-σ) ≤ (2349283/16777216) := rpow_mid 51 (by norm_num) rp148 rp149 h1 h2
  have hx51 : (2435039/524288) ≤ t * Real.log (((51:ℕ)):ℝ) ∧ t * Real.log (((51:ℕ)):ℝ) ≤ (2444833/524288) := imul_nn (2435039/524288) (2444833/524288) hT hL51 (by norm_num)
  have hd51 := dtrig _ (9531/2048) (4897/524288) (by norm_num) hx51
  have hc51 : (-678711523/10000000000) ≤ Real.cos (t * Real.log (((51:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((51:ℕ)):ℝ)) ≤ (-492200693/10000000000) := cos_encl2 _ (9531/2048) (isub (-678711523/10000000000) (-492200693/10000000000) (imul_py (-292734439/5000000000) (-292721669/5000000000) pt147.1 hd51.1 (by norm_num)) (imul_nx (-18648529/2000000000) (18648529/2000000000) pt147.2 hd51.2 (by norm_num)) (by norm_num))
  have hs51 : (-1997663009/2000000000) ≤ Real.sin (t * Real.log (((51:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((51:ℕ)):ℝ)) ≤ (-9976942693/10000000000) := sin_encl2 _ (9531/2048) (iadd (-1997663009/2000000000) (-9976942693/10000000000) (imul_py (-4991423299/5000000000) (-499120557/500000000) pt147.2 hd51.1 (by norm_num)) (imul_nx (-5468447/10000000000) (5468447/10000000000) pt147.1 hd51.2 (by norm_num)) (by norm_num))
  have hr51 : (-95038739/10000000000) ≤ rr 51 σ t ∧ rr 51 σ t ≤ (-67871333/10000000000) := imul_px (-95038739/10000000000) (-67871333/10000000000) hp51 hc51 (by norm_num)
  have hi51 : (-349661391/2500000000) ≤ ii 51 σ t ∧ ii 51 σ t ≤ (-343939179/2500000000) := imul_px (-349661391/2500000000) (-343939179/2500000000) hp51 hs51 (by norm_num)
  have hS51 : (-50517327931/10000000000) ≤ SR 51 σ t ∧ SR 51 σ t ≤ (-24376336381/5000000000) := SR_step 50 hS50 hr51 (by norm_num)
  have hI51 : (-13697230621/10000000000) ≤ SI 51 σ t ∧ SI 51 σ t ≤ (-186705609/156250000) := SI_step 50 hI50 hi51 (by norm_num)
  have hL52 := logb52
  have hp52 : (2290945/16777216) ≤ (((52:ℕ)):ℝ)^(-σ) ∧ (((52:ℕ)):ℝ)^(-σ) ≤ (290823/2097152) := rpow_mid 52 (by norm_num) rp151 rp152 h1 h2
  have hx52 : (2447065/524288) ≤ t * Real.log (((52:ℕ)):ℝ) ∧ t * Real.log (((52:ℕ)):ℝ) ≤ (2456871/524288) := imul_nn (2447065/524288) (2456871/524288) hT hL52 (by norm_num)
  have hd52 := dtrig _ (4789/1024) (4903/524288) (by norm_num) hx52
  have hc52 : (-112423559/2500000000) ≤ Real.cos (t * Real.log (((52:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((52:ℕ)):ℝ)) ≤ (-52552553/2000000000) := cos_encl2 _ (4789/1024) (isub (-112423559/2500000000) (-52552553/2000000000) (imul_py (-35623629/1000000000) (-356220711/10000000000) pt150.1 hd52.1 (by norm_num)) (imul_nx (-46728973/5000000000) (46728973/5000000000) pt150.2 hd52.2 (by norm_num)) (by norm_num))
  have hs52 : (-9996984197/10000000000) ≤ Real.sin (t * Real.log (((52:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((52:ℕ)):ℝ)) ≤ (-9989884347/10000000000) := sin_encl2 _ (4789/1024) (iadd (-9996984197/10000000000) (-9989884347/10000000000) (imul_py (-9993652771/10000000000) (-9993215773/10000000000) pt150.2 hd52.1 (by norm_num)) (imul_nx (-1665713/5000000000) (1665713/5000000000) pt150.1 hd52.2 (by norm_num)) (by norm_num))
  have hr52 : (-15590361/2500000000) ≤ rr 52 σ t ∧ rr 52 σ t ≤ (-8970127/2500000000) := imul_px (-15590361/2500000000) (-8970127/2500000000) hp52 hc52 (by norm_num)
  have hi52 : (-173291739/1250000000) ≤ ii 52 σ t ∧ ii 52 σ t ≤ (-1364128327/10000000000) := imul_px (-173291739/1250000000) (-1364128327/10000000000) hp52 hs52 (by norm_num)
  have hS52 : (-80927503/16000000) ≤ SR 52 σ t ∧ SR 52 σ t ≤ (-4878855327/1000000000) := SR_step 51 hS51 hr52 (by norm_num)
  have hI52 : (-15083564533/10000000000) ≤ SI 52 σ t ∧ SI 52 σ t ≤ (-13313287303/10000000000) := SI_step 51 hI51 hi52 (by norm_num)
  have hL53 := logb53
  have hp53 : (567265/4194304) ≤ (((53:ℕ)):ℝ)^(-σ) ∧ (((53:ℕ)):ℝ)^(-σ) ≤ (1152265/8388608) := rpow_mid 53 (by norm_num) rp154 rp155 h1 h2
  have hx53 : (1229431/262144) ≤ t * Real.log (((53:ℕ)):ℝ) ∧ t * Real.log (((53:ℕ)):ℝ) ≤ (1234313/262144) := imul_nn (1229431/262144) (1234313/262144) hT hL53 (by norm_num)
  have hd53 := dtrig _ (1203/256) (2441/262144) (by norm_num) hx53
  have hc53 : (-112403591/5000000000) ≤ Real.cos (t * Real.log (((53:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((53:ℕ)):ℝ)) ≤ (-38584101/10000000000) := cos_encl2 _ (1203/256) (isub (-112403591/5000000000) (-38584101/10000000000) (imul_py (-131698497/10000000000) (-65846393/5000000000) pt153.1 hd53.1 (by norm_num)) (imul_nx (-18621737/2000000000) (18621737/2000000000) pt153.2 hd53.2 (by norm_num)) (by norm_num))
  have hs53 : (-312511221/312500000) ≤ Real.sin (t * Real.log (((53:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((53:ℕ)):ℝ)) ≤ (-1249684113/1250000000) := sin_encl2 _ (1203/256) (iadd (-312511221/312500000) (-1249684113/1250000000) (imul_py (-4999566369/5000000000) (-4999349619/5000000000) pt153.2 hd53.1 (by norm_num)) (imul_nx (-613167/5000000000) (613167/5000000000) pt153.1 hd53.2 (by norm_num)) (by norm_num))
  have hr53 : (-30879671/10000000000) ≤ rr 53 σ t ∧ rr 53 σ t ≤ (-1043673/2000000000) := imul_px (-30879671/10000000000) (-1043673/2000000000) hp53 hc53 (by norm_num)
  have hi53 : (-1373656243/10000000000) ≤ ii 53 σ t ∧ ii 53 σ t ≤ (-1352123371/10000000000) := imul_px (-1373656243/10000000000) (-1352123371/10000000000) hp53 hs53 (by norm_num)
  have hS53 : (-25305284523/5000000000) ≤ SR 53 σ t ∧ SR 53 σ t ≤ (-9758754327/2000000000) := SR_step 52 hS52 hr53 (by norm_num)
  have hI53 : (-2057152597/1250000000) ≤ SI 53 σ t ∧ SI 53 σ t ≤ (-7332705337/5000000000) := SI_step 52 hI52 hi53 (by norm_num)
  have e1 := imul_nx (24206285147/10000000000) (25305284523/10000000000) hM hS53 (by norm_num)
  have e2 := imul_px (-3903447053/2000000000) (-8661758179/5000000000) hT hI53 (by norm_num)
  have e3 := icmul (-1636622563/10000000000) (-55314669/2000000000) (((53:ℕ)):ℝ) (by positivity) hr53 (by norm_num)
  have hPR : (3052427319/10000000000) ≤ PRe 53 σ t ∧ PRe 53 σ t ≤ (385259741/500000000) := iadd (3052427319/10000000000) (385259741/500000000) (iadd (2344524941/5000000000) (1596353633/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-3751310733/625000000) (-57637642743/10000000000) hT hS53 (by norm_num)
  have f2 := imul_nx (454713661/625000000) (2057152597/2500000000) hM hI53 (by norm_num)
  have f3 := icmul (-72803780879/10000000000) (-71662538663/10000000000) (((53:ℕ)):ℝ) (by positivity) hi53 (by norm_num)
  have hPI : (3412956547/10000000000) ≤ PIm 53 σ t ∧ PIm 53 σ t ≤ (197267989/250000000) := isub (3412956547/10000000000) (197267989/250000000) (isub (-17062395529/2500000000) (-64913061319/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3052427319/10000000000)^2 ≤ PRe 53 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3412956547/10000000000)^2 ≤ PIm 53 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 53 σ t (1/2) (129/256) (759/640) (1152265/8388608) (3052427319/10000000000) (3412956547/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp53.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx1 (σ t : ℝ) (h1 : (129/256) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (189/160) ≤ t) (h4 : t ≤ (759/640)) : ZC σ t := by
  refine ⟨47, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (189/160) ≤ t ∧ t ≤ (759/640) := ⟨h3, h4⟩
  have hM : (-127/256) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1478901/2097152) := rpow_mid 2 (by norm_num) rp156 rp157 h1 h2
  have hx2 : (858359/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (861961/1048576) := imul_nn (858359/1048576) (861961/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (105/128) (1801/1048576) (by norm_num) hx2
  have hc2 : (1361471053/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3416244247/5000000000) := cos_encl2 _ (105/128) (isub (1361471053/2000000000) (3416244247/5000000000) (imul_nn (6819916849/10000000000) (681992691/1000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-785099/625000000) (785099/625000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (114091647/156250000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (7325303567/10000000000) := sin_encl2 _ (105/128) (iadd (114091647/156250000) (7325303567/10000000000) (imul_nn (7313579093/10000000000) (3656794941/5000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-2342737/2000000000) (2342737/2000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4787530179/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4818236383/10000000000) := imul_nn (4787530179/10000000000) (4818236383/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (5135313149/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1291441771/2500000000) := imul_nn (5135313149/10000000000) (1291441771/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (14787530179/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14818236383/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (5135313149/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1291441771/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9644853/16777216) := rpow_mid 3 (by norm_num) rp158 rp159 h1 h2
  have hx3 : (1360737/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1366175/1048576) := imul_nn (1360737/1048576) (1366175/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2663/2048) (2719/1048576) (by norm_num) hx3
  have hc3 : (1323584389/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2697152733/10000000000) := cos_encl2 _ (2663/2048) (isub (1323584389/5000000000) (2697152733/10000000000) (imul_nn (2672156263/10000000000) (20876291/78125000) pt3.1 hd3.1 (by norm_num)) (imul_px (-4997497/2000000000) (4997497/2000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4814701849/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4821647081/5000000000) := sin_encl2 _ (2663/2048) (iadd (4814701849/5000000000) (4821647081/5000000000) (imul_nn (9636332731/10000000000) (9636365129/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-6929033/10000000000) (6929033/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1515281783/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1550533869/10000000000) := imul_nn (1515281783/10000000000) (1550533869/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (5512024819/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2771859009/5000000000) := imul_nn (5512024819/10000000000) (2771859009/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (8151405981/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (4092192563/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (665458623/625000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (5354742551/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8343307/16777216) := rpow_mid 4 (by norm_num) rp160 rp161 h1 h2
  have hx4 : (1716719/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1723921/1048576) := imul_nn (1716719/1048576) (1723921/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (105/64) (3601/1048576) (by norm_num) hx4
  have hc4 : (-91497189/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-331728577/5000000000) := cos_encl2 _ (105/64) (isub (-91497189/1250000000) (-331728577/5000000000) (imul_py (-697719391/10000000000) (-27908611/400000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-34258121/10000000000) (34258121/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4986587383/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4989012891/5000000000) := sin_encl2 _ (105/64) (iadd (4986587383/5000000000) (4989012891/5000000000) (imul_nn (9975570861/10000000000) (9975629687/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_nx (-479219/2000000000) (479219/2000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-364012307/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-328155121/10000000000) := imul_px (-364012307/10000000000) (-328155121/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (197314829/400000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (198482829/400000000) := imul_nn (197314829/400000000) (198482829/400000000) hp4 hs4 (by norm_num)
  have hS4 : (3187759931/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (16040615131/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (15580208693/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (15671555827/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7455979/16777216) := rpow_mid 5 (by norm_num) rp162 rp163 h1 h2
  have hx5 : (996607/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1000705/524288) := imul_nn (996607/524288) (1000705/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3901/2048) (2049/524288) (by norm_num) hx5
  have hc5 : (-828765609/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-324119337/1000000000) := cos_encl2 _ (3901/2048) (isub (-828765609/2500000000) (-324119337/1000000000) (imul_py (-3278140421/10000000000) (-655623077/2000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-7384403/2000000000) (7384403/2000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4717269523/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4730117087/5000000000) := sin_encl2 _ (3901/2048) (iadd (4717269523/5000000000) (4730117087/5000000000) (imul_nn (1889470107/2000000000) (1889484537/2000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-12811489/10000000000) (12811489/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-736625073/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1431393757/10000000000) := imul_px (-736625073/5000000000) (-1431393757/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (2083266679/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2102115969/5000000000) := imul_nn (2083266679/5000000000) (2102115969/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (14465549509/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (7304610687/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (19746742051/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (3975157553/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6801501/16777216) := rpow_mid 6 (by norm_num) rp164 rp165 h1 h2
  have hx6 : (2219097/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2228135/1048576) := imul_nn (2219097/1048576) (2228135/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4343/2048) (4519/1048576) (by norm_num) hx6
  have hc6 : (-5261990241/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-5188451399/10000000000) := cos_encl2 _ (4343/2048) (isub (-5261990241/10000000000) (-5188451399/10000000000) (imul_py (-5225245083/10000000000) (-5225196557/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-18372579/5000000000) (18372579/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (340145779/400000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (1068595207/1250000000) := sin_encl2 _ (4343/2048) (iadd (340145779/400000000) (1068595207/1250000000) (imul_nn (341046539/400000000) (266445083/312500000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-22519/10000000) (22519/10000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-17065731/80000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-2088731627/10000000000) := imul_px (-17065731/80000000) (-2088731627/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (684667921/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3465676961/10000000000) := imul_nn (684667921/2000000000) (3465676961/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (6166166567/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (12520489747/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (2896260207/1250000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (11670732363/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (786647/2097152) := rpow_mid 7 (by norm_num) rp166 rp167 h1 h2
  have hx7 : (2410263/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2419945/1048576) := imul_nn (2410263/1048576) (2419945/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4717/2048) (4841/1048576) (by norm_num) hx7
  have hc7 : (-840135629/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-6652357883/10000000000) := cos_encl2 _ (4717/2048) (isub (-840135629/1250000000) (-6652357883/10000000000) (imul_py (-6686757089/10000000000) (-3343342913/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-34327943/10000000000) (34327943/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (3702295703/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (7466412653/10000000000) := sin_encl2 _ (4717/2048) (iadd (3702295703/5000000000) (7466412653/10000000000) (imul_nn (929432801/1250000000) (7435541651/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-15435501/5000000000) (15435501/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-2521095933/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-2476418867/10000000000) := imul_px (-2521095933/10000000000) (-2476418867/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2756446689/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1400335101/5000000000) := imul_nn (2756446689/10000000000) (1400335101/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (9811237201/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (62775443/62500000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (5185305669/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1633883433/625000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2941829/8388608) := rpow_mid 8 (by norm_num) rp168 rp169 h1 h2
  have hx8 : (2575659/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2586325/1048576) := imul_nn (2575659/1048576) (2586325/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (5041/2048) (5333/1048576) (by norm_num) hx8
  have hc8 : (-3903332233/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-309703623/400000000) := cos_encl2 _ (5041/2048) (isub (-3903332233/5000000000) (-309703623/400000000) (imul_py (-3887338899/5000000000) (-7774577243/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-7996667/2500000000) (7996667/2500000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (6249604779/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (1582192323/2500000000) := sin_encl2 _ (5041/2048) (iadd (6249604779/10000000000) (1582192323/2500000000) (imul_nn (1572286591/2500000000) (6289227707/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-7908317/2000000000) (7908317/2000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-684436319/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-269330601/1000000000) := imul_px (-684436319/2500000000) (-269330601/1000000000) hp8 hc8 (by norm_num)
  have hi8 : (1086981027/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1109728637/5000000000) := imul_nn (1086981027/5000000000) (1109728637/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (282939677/400000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (735076487/1000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (28100490399/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (14180796101/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2772307/8388608) := rpow_mid 9 (by norm_num) rp170 rp171 h1 h2
  have hx9 : (2721475/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2732349/1048576) := imul_nn (2721475/1048576) (2732349/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (2663/1024) (5437/1048576) (by norm_num) hx9
  have hc9 : (-8598609943/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8545087983/10000000000) := cos_encl2 _ (2663/1024) (isub (-8598609943/10000000000) (-8545087983/10000000000) (imul_py (-8571906579/10000000000) (-8571791347/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-6675841/2500000000) (6675841/2500000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (5105476343/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (5194438429/10000000000) := sin_encl2 _ (2663/1024) (iadd (5105476343/10000000000) (5194438429/10000000000) (imul_nn (514992277/1000000000) (2574996001/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-44446427/10000000000) (44446427/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-4440171/15625000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-699971061/2500000000) := imul_px (-4440171/15625000) (-699971061/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (836430403/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (68667307/400000000) := imul_nn (836430403/5000000000) (68667307/400000000) hp9 hs9 (by norm_num)
  have hS9 : (846356497/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2275440313/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (5954670241/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (30078274877/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5257919/16777216) := rpow_mid 10 (by norm_num) rp172 rp173 h1 h2
  have hx10 : (1425787/524288) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (1431685/524288) := imul_nn (1425787/524288) (1431685/524288) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5581/2048) (2949/524288) (by norm_num) hx10
  have hc10 : (-458394037/500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-2280556299/2500000000) := cos_encl2 _ (5581/2048) (isub (-458394037/500000000) (-2280556299/2500000000) (imul_py (-4572562651/5000000000) (-4572490317/5000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-11377719/5000000000) (11377719/5000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (1997036261/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (819402999/2000000000) := sin_encl2 _ (5581/2048) (iadd (1997036261/5000000000) (819402999/2000000000) (imul_nn (4045511759/10000000000) (2022787879/5000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-51439237/10000000000) (51439237/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2873180767/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-1416635277/5000000000) := imul_px (-2873180767/10000000000) (-1416635277/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (248103677/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1283989727/10000000000) := imul_nn (248103677/2000000000) (1283989727/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (679300859/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (214701259/1250000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (3101386959/1000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (7840566151/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5011363/16777216) := rpow_mid 11 (by norm_num) rp174 rp175 h1 h2
  have hx11 : (2969595/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2981893/1048576) := imul_nn (2969595/1048576) (2981893/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (1453/512) (6149/1048576) (by norm_num) hx11
  have hc11 : (-1194987027/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-952465813/1000000000) := cos_encl2 _ (1453/512) (isub (-1194987027/1250000000) (-952465813/1000000000) (imul_py (-954235921/1000000000) (-149096799/156250000) pt27.1 hd11.1 (by norm_num)) (imul_px (-8768503/5000000000) (8768503/5000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (1467269691/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (3046506329/10000000000) := sin_encl2 _ (1453/512) (iadd (1467269691/5000000000) (3046506329/10000000000) (imul_nn (598099429/2000000000) (1495274283/5000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-55957763/10000000000) (55957763/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-285554589/1000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2818492689/10000000000) := imul_px (-285554589/1000000000) (-2818492689/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (217093823/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (909992999/10000000000) := imul_nn (217093823/2500000000) (909992999/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (-374236043/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (-1100882617/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (15941122441/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (32272257603/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (149887/524288) := rpow_mid 12 (by norm_num) rp176 rp177 h1 h2
  have hx12 : (3077457/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (3090095/1048576) := imul_nn (3077457/1048576) (3090095/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (6023/2048) (6319/1048576) (by norm_num) hx12
  have hc12 : (-9811335349/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2446783257/2500000000) := cos_encl2 _ (6023/2048) (isub (-9811335349/10000000000) (-2446783257/2500000000) (imul_py (-9799323157/10000000000) (-489957261/500000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-375381/312500000) (375381/312500000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (241776959/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (513089641/2500000000) := sin_encl2 _ (6023/2048) (iadd (241776959/1250000000) (513089641/2500000000) (imul_nn (99663451/500000000) (15572697/78125000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-14763337/2500000000) (14763337/2500000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2804930919/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-692745177/2500000000) := imul_px (-2804930919/10000000000) (-692745177/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (547624549/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (11734843/200000000) := imul_nn (547624549/10000000000) (11734843/200000000) hp12 hs12 (by norm_num)
  have hS12 : (-4301875091/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-154874533/400000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (32429869431/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (32858999753/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (575847/2097152) := rpow_mid 13 (by norm_num) rp178 rp179 h1 h2
  have hx13 : (24817/8192) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (24919/8192) := imul_nn (24817/8192) (24919/8192) hT hL13 (by norm_num)
  have hd13 := dtrig _ (6217/2048) (51/8192) (by norm_num) hx13
  have hc13 : (-9950511017/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1987430239/2000000000) := cos_encl2 _ (6217/2048) (isub (-9950511017/10000000000) (-1987430239/2000000000) (imul_py (-4971963729/5000000000) (-4971867377/5000000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-6583559/10000000000) (6583559/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (124446619/1250000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (1119406997/10000000000) := sin_encl2 _ (6217/2048) (iadd (124446619/1250000000) (1119406997/10000000000) (imul_nn (1057479727/10000000000) (528750111/5000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-2476271/400000000) (2476271/400000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-1366131763/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2701390167/10000000000) := imul_px (-1366131763/5000000000) (-2701390167/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (270644063/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (307372647/10000000000) := imul_nn (270644063/10000000000) (307372647/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-7034138617/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1643313373/2500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (16350256747/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (82915931/25000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1109479/4194304) := rpow_mid 14 (by norm_num) rp180 rp181 h1 h2
  have hx14 : (3268739/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3281789/1048576) := imul_nn (3268739/1048576) (3281789/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (6397/2048) (6525/1048576) (by norm_num) hx14
  have hc14 : (-9999493287/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-999705249/1000000000) := cos_encl2 _ (6397/2048) (isub (-9999493287/10000000000) (-999705249/1000000000) (imul_py (-9998369679/10000000000) (-4999088049/5000000000) pt36.1 hd14.1 (by norm_num)) (imul_px (-140451/1250000000) (140451/1250000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (118344559/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (121391133/5000000000) := sin_encl2 _ (6397/2048) (iadd (118344559/10000000000) (121391133/5000000000) (imul_nn (705319/39062500) (180565161/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-12443421/2000000000) (12443421/2000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-165316877/625000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-2617300353/10000000000) := imul_px (-165316877/625000000) (-2617300353/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (15491729/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (1003451/156250000) := imul_nn (15491729/5000000000) (1003451/156250000) hp14 hs14 (by norm_num)
  have hS14 : (-9679208649/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-1838110769/2000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (4091437119/1250000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (2076912079/625000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4241171/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4286279/16777216) := rpow_mid 15 (by norm_num) rp182 rp183 h1 h2
  have hx15 : (104811/32768) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (105237/32768) := imul_nn (104811/32768) (105237/32768) hT hL15 (by norm_num)
  have hd15 := dtrig _ (1641/512) (213/32768) (by norm_num) hx15
  have hc15 : (-9983978683/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-9975519961/10000000000) := cos_encl2 _ (1641/512) (isub (-9983978683/10000000000) (-9975519961/10000000000) (imul_py (-9979854743/10000000000) (-9979643901/10000000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-206197/500000000) (206197/500000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (-136582/1953125) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-569543449/10000000000) := sin_encl2 _ (1641/512) (iadd (-136582/1953125) (-569543449/10000000000) (imul_py (-634428347/10000000000) (-317207471/5000000000) pt39.2 hd15.1 (by norm_num)) (imul_nx (-64871493/10000000000) (64871493/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-637682053/2500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-1260873257/5000000000) := imul_px (-637682053/2500000000) (-1260873257/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (-89329309/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-35994219/2500000000) := imul_px (-89329309/5000000000) (-35994219/2500000000) hp15 hs15 (by norm_num)
  have hS15 : (-12229936861/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-11712300359/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (16276419167/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (8271654097/2500000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (2052213/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2074563/8388608) := rpow_mid 16 (by norm_num) rp184 rp185 h1 h2
  have hx16 : (858553/262144) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (862023/262144) := imul_nn (858553/262144) (862023/262144) hT hL16 (by norm_num)
  have hd16 := dtrig _ (6721/2048) (1735/262144) (by norm_num) hx16
  have hc16 : (-9911201849/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-4946247281/5000000000) := cos_encl2 _ (6721/2048) (isub (-9911201849/10000000000) (-4946247281/5000000000) (imul_py (-2475489161/2500000000) (-9901739767/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_nx (-1849041/2000000000) (1849041/2000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-1462409259/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-1331306467/10000000000) := sin_encl2 _ (6721/2048) (iadd (-1462409259/10000000000) (-1331306467/10000000000) (imul_py (-1396873161/10000000000) (-279368513/2000000000) pt42.2 hd16.1 (by norm_num)) (imul_nx (-32768049/5000000000) (32768049/5000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-1225555697/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-24201281/100000000) := imul_px (-1225555697/5000000000) (-24201281/100000000) hp16 hc16 (by norm_num)
  have hi16 : (-45208039/1250000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-325694613/10000000000) := imul_px (-45208039/1250000000) (-325694613/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (-2936209651/2000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-14132428459/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (16095587011/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1310436871/400000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3979993/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (2012145/8388608) := rpow_mid 17 (by norm_num) rp186 rp187 h1 h2
  have hx17 : (438663/131072) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (440441/131072) := imul_nn (438663/131072) (440441/131072) hT hL17 (by norm_num)
  have hd17 := dtrig _ (1717/512) (889/131072) (by norm_num) hx17
  have hc17 : (-9790548837/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-488089559/500000000) := cos_encl2 _ (1717/512) (isub (-9790548837/10000000000) (-488089559/500000000) (imul_py (-9776282443/10000000000) (-4888028787/5000000000) pt45.1 hd17.1 (by norm_num)) (imul_nx (-7133197/5000000000) (7133197/5000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-1084855167/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-2037046059/10000000000) := sin_encl2 _ (1717/512) (iadd (-1084855167/5000000000) (-2037046059/10000000000) (imul_py (-525850597/2500000000) (-420670801/2000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-33153973/5000000000) (33153973/5000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-587105867/2500000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-2315751347/10000000000) := imul_px (-587105867/2500000000) (-2315751347/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (-104088111/2000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-120810107/2500000000) := imul_px (-104088111/2000000000) (-120810107/2500000000) hp17 hs17 (by norm_num)
  have hS17 : (-17029471723/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-8224089903/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (31670733467/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (32277681347/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3866131/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1955017/8388608) := rpow_mid 18 (by norm_num) rp188 rp189 h1 h2
  have hx18 : (1789917/524288) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1797155/524288) := imul_nn (1789917/524288) (1797155/524288) hT hL18 (by norm_num)
  have hd18 := dtrig _ (3503/1024) (3619/524288) (by norm_num) hx18
  have hc18 : (-4815750251/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9593211639/10000000000) := cos_encl2 _ (3503/1024) (isub (-4815750251/5000000000) (-9593211639/10000000000) (imul_py (-9612470573/10000000000) (-300382549/312500000) pt48.1 hd18.1 (by norm_num)) (imul_nx (-19029929/10000000000) (19029929/10000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-2823235969/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-2690466389/10000000000) := sin_encl2 _ (3503/1024) (iadd (-2823235969/10000000000) (-2690466389/10000000000) (imul_py (-2756884019/10000000000) (-2756818339/10000000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-1327039/200000000) (1327039/200000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-2244680789/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-2210653597/10000000000) := imul_px (-2244680789/10000000000) (-2210653597/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (-164493153/2500000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-123997873/2000000000) := imul_px (-164493153/2500000000) (-123997873/2000000000) hp18 hs18 (by norm_num)
  have hS18 : (-301158633/156250000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-18658833403/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (6202552171/2000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (15828845991/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1880713/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (237809/1048576) := rpow_mid 19 (by norm_num) rp190 rp191 h1 h2
  have hx19 : (3646743/1048576) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (3661545/1048576) := imul_nn (3646743/1048576) (3661545/1048576) hT hL19 (by norm_num)
  have hd19 := dtrig _ (7137/2048) (7401/1048576) (by norm_num) hx19
  have hc19 : (-4720172317/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-293518721/312500000) := cos_encl2 _ (7137/2048) (isub (-4720172317/5000000000) (-293518721/312500000) (imul_py (-9416589131/10000000000) (-376654183/400000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-23755503/10000000000) (23755503/10000000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-429018833/1250000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-65982791/200000000) := sin_encl2 _ (7137/2048) (iadd (-429018833/1250000000) (-65982791/200000000) (imul_py (-134627481/400000000) (-3365603189/10000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-66463639/10000000000) (66463639/10000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-133812363/625000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-526451563/2500000000) := imul_px (-133812363/625000000) (-526451563/2500000000) hp19 hc19 (by norm_num)
  have hi19 : (-155677093/2000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-92457751/1250000000) := imul_px (-155677093/2000000000) (-92457751/1250000000) hp19 hs19 (by norm_num)
  have hS19 : (-267689379/125000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-4152927931/2000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (3023437539/1000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (15459014987/5000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (916179/4194304) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1853929/8388608) := rpow_mid 20 (by norm_num) rp192 rp193 h1 h2
  have hx20 : (3710605/1048576) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (3725683/1048576) := imul_nn (3710605/1048576) (3725683/1048576) hT hL20 (by norm_num)
  have hd20 := dtrig _ (3631/1024) (7539/1048576) (by norm_num) hx20
  have hc20 : (-1844408037/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-9165236387/10000000000) := cos_encl2 _ (3631/1024) (isub (-1844408037/2000000000) (-9165236387/10000000000) (imul_py (-9193757099/10000000000) (-9193519473/10000000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-14141543/5000000000) (14141543/5000000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-3999906921/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-3867603601/10000000000) := sin_encl2 _ (3631/1024) (iadd (-3999906921/10000000000) (-3867603601/10000000000) (imul_py (-3933806099/10000000000) (-3933704423/10000000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-33050411/5000000000) (33050411/5000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-1019061073/5000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-2002000119/10000000000) := imul_px (-1019061073/5000000000) (-2002000119/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-176800333/2000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-844816493/10000000000) := imul_px (-176800333/2000000000) (-844816493/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-11726636233/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-11383319887/5000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (1174014949/400000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (30073213481/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3575033/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3617809/16777216) := rpow_mid 21 (by norm_num) rp194 rp195 h1 h2
  have hx21 : (1885519/524288) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1893041/524288) := imul_nn (1885519/524288) (1893041/524288) hT hL21 (by norm_num)
  have hd21 := dtrig _ (1845/512) (3761/524288) (by norm_num) hx21
  have hc21 : (-4491970877/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-35679083/40000000) := cos_encl2 _ (1845/512) (isub (-4491970877/5000000000) (-35679083/40000000) (imul_py (-8951971419/10000000000) (-1790348217/2000000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-6394067/2000000000) (6394067/2000000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-904184199/2000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4392371703/10000000000) := sin_encl2 _ (1845/512) (iadd (-904184199/2000000000) (-4392371703/10000000000) (imul_py (-891340737/2000000000) (-4456589013/10000000000) pt57.2 hd21.1 (by norm_num)) (imul_nx (-6421731/1000000000) (6421731/1000000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-484320303/2500000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-1900701211/10000000000) := imul_px (-484320303/2500000000) (-1900701211/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-487441679/5000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-935964213/10000000000) := imul_px (-487441679/5000000000) (-935964213/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-12695276839/5000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-4933468197/2000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (28375490367/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (7284312317/2500000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3491569/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (883497/4194304) := rpow_mid 22 (by norm_num) rp196 rp197 h1 h2
  have hx22 : (3828659/1048576) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (3844173/1048576) := imul_nn (3828659/1048576) (3844173/1048576) hT hL22 (by norm_num)
  have hd22 := dtrig _ (7493/2048) (7757/1048576) (by norm_num) hx22
  have hc22 : (-8729142029/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-865576207/1000000000) := cos_encl2 _ (7493/2048) (isub (-8729142029/10000000000) (-865576207/1000000000) (imul_py (-271642843/312500000) (-8692333123/10000000000) pt60.1 hd22.1 (by norm_num)) (imul_nx (-36571053/10000000000) (36571053/10000000000) pt60.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-1001581507/2000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-2439581519/5000000000) := sin_encl2 _ (7493/2048) (iadd (-1001581507/2000000000) (-2439581519/5000000000) (imul_py (-2471801461/5000000000) (-4943467651/10000000000) pt60.2 hd22.1 (by norm_num)) (imul_nx (-64304613/10000000000) (64304613/10000000000) pt60.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-1838724803/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-1801382929/10000000000) := imul_px (-1838724803/10000000000) (-1801382929/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-1054876157/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-507710409/5000000000) := imul_px (-1054876157/10000000000) (-507710409/5000000000) hp22 hs22 (by norm_num)
  have hS22 : (-27229278481/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-13234361957/5000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (2732061421/1000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (562436569/200000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (853409/4194304) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (863927/4194304) := rpow_mid 23 (by norm_num) rp198 rp199 h1 h2
  have hx23 : (3883269/1048576) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (3899131/1048576) := imul_nn (3883269/1048576) (3899131/1048576) hT hL23 (by norm_num)
  have hd23 := dtrig _ (475/128) (7931/1048576) (by norm_num) hx23
  have hc23 : (-4231658599/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-838152861/1000000000) := cos_encl2 _ (475/128) (isub (-4231658599/5000000000) (-838152861/1000000000) (imul_py (-2105635841/2500000000) (-2105575611/2500000000) pt63.1 hd23.1 (by norm_num)) (imul_nx (-20386917/5000000000) (20386917/5000000000) pt63.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-272725413/500000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-665868089/1250000000) := sin_encl2 _ (475/128) (iadd (-272725413/500000000) (-665868089/1250000000) (imul_py (-2695401793/5000000000) (-2695324693/5000000000) pt63.2 hd23.1 (by norm_num)) (imul_nx (-31852337/5000000000) (31852337/5000000000) pt63.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-1743242321/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-852688783/5000000000) := imul_px (-1743242321/10000000000) (-852688783/5000000000) hp23 hc23 (by norm_num)
  have hi23 : (-224699829/2000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-43354631/400000000) := imul_px (-224699829/2000000000) (-43354631/400000000) hp23 hs23 (by norm_num)
  have hS23 : (-14486260401/5000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-704352537/250000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (5239423013/2000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (1081518507/400000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3340651/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (1691193/8388608) := rpow_mid 24 (by norm_num) rp200 rp201 h1 h2
  have hx24 : (1968217/524288) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (1976231/524288) := imul_nn (1968217/524288) (1976231/524288) hT hL24 (by norm_num)
  have hd24 := dtrig _ (963/256) (4007/524288) (by norm_num) hx24
  have hc24 : (-8182466723/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (-8093399273/10000000000) := cos_encl2 _ (963/256) (isub (-8182466723/10000000000) (-8093399273/10000000000) (imul_py (-4069025919/5000000000) (-4068907079/5000000000) pt66.1 hd24.1 (by norm_num)) (imul_nx (-8882977/2000000000) (8882977/2000000000) pt66.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24 : (-2936787447/5000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (-5749011041/10000000000) := sin_encl2 _ (963/256) (iadd (-2936787447/5000000000) (-5749011041/10000000000) (imul_py (-5811377831/10000000000) (-726401013/1250000000) pt66.2 hd24.1 (by norm_num)) (imul_nx (-62197063/10000000000) (62197063/10000000000) pt66.1 hd24.2 (by norm_num)) (by norm_num))
  have hr24 : (-16496337/100000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (-322308807/2000000000) := imul_px (-16496337/100000000) (-322308807/2000000000) hp24 hc24 (by norm_num)
  have hi24 : (-1184147447/10000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (-572366699/5000000000) := imul_px (-1184147447/10000000000) (-572366699/5000000000) hp24 hs24 (by norm_num)
  have hS24 : (-15311077251/5000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (-5957129103/2000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (12506483809/5000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (25893229277/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (204507/1048576) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (3313519/16777216) := rpow_mid 25 (by norm_num) rp202 rp203 h1 h2
  have hx25 : (3986997/1048576) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (4003275/1048576) := imul_nn (3986997/1048576) (4003275/1048576) hT hL25 (by norm_num)
  have hd25 := dtrig _ (7803/2048) (8139/1048576) (by norm_num) hx25
  have hc25 : (-1579168199/2000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (-7799390057/10000000000) := cos_encl2 _ (7803/2048) (isub (-1579168199/2000000000) (-7799390057/10000000000) (imul_py (-7847733729/10000000000) (-7847497323/10000000000) pt69.1 hd25.1 (by norm_num)) (imul_nx (-24053633/5000000000) (24053633/5000000000) pt69.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25 : (-3129371017/5000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (-6136727811/10000000000) := sin_encl2 _ (7803/2048) (iadd (-3129371017/5000000000) (-6136727811/10000000000) (imul_py (-247913131/400000000) (-619764157/1000000000) pt69.2 hd25.1 (by norm_num)) (imul_nx (-60913759/10000000000) (60913759/10000000000) pt69.1 hd25.2 (by norm_num)) (by norm_num))
  have hr25 : (-194929683/1250000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (-1521139013/10000000000) := imul_px (-194929683/1250000000) (-1521139013/10000000000) hp25 hc25 (by norm_num)
  have hi25 : (-61805429/500000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (-239372977/2000000000) := imul_px (-61805429/500000000) (-239372977/2000000000) hp25 hs25 (by norm_num)
  have hS25 : (-16090795983/5000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (-1956674033/625000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (11888429519/5000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (3087045549/1250000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (3207587/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (3248675/16777216) := rpow_mid 26 (by norm_num) rp204 rp205 h1 h2
  have hx26 : (4035577/1048576) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (4051975/1048576) := imul_nn (4035577/1048576) (4051975/1048576) hT hL26 (by norm_num)
  have hd26 := dtrig _ (3949/1024) (8199/1048576) (by norm_num) hx26
  have hc26 : (-3801576751/5000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-1500082457/2000000000) := cos_encl2 _ (3949/1024) (isub (-3801576751/5000000000) (-1500082457/2000000000) (imul_py (-1887974581/2500000000) (-7551667463/10000000000) pt72.1 hd26.1 (by norm_num)) (imul_nx (-25627589/5000000000) (25627589/5000000000) pt72.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26 : (-1322822231/2000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (-259832461/400000000) := sin_encl2 _ (3949/1024) (iadd (-1322822231/2000000000) (-259832461/400000000) (imul_py (-3277530767/5000000000) (-3277430573/5000000000) pt72.2 hd26.1 (by norm_num)) (imul_nx (-59049621/10000000000) (59049621/10000000000) pt72.1 hd26.2 (by norm_num)) (by norm_num))
  have hr26 : (-73612257/500000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-1433981951/10000000000) := imul_px (-73612257/500000000) (-1433981951/10000000000) hp26 hc26 (by norm_num)
  have hi26 : (-640365409/5000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (-1241915261/10000000000) := imul_px (-640365409/5000000000) (-1241915261/10000000000) hp26 hs26 (by norm_num)
  have hS26 : (-16826918553/5000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (-32740766479/10000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (1124806411/500000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (23454449131/10000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (3146699/16777216) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (3187477/16777216) := rpow_mid 27 (by norm_num) rp206 rp207 h1 h2
  have hx27 : (1020553/262144) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (1024631/262144) := imul_nn (1020553/262144) (1024631/262144) hT hL27 (by norm_num)
  have hd27 := dtrig _ (7989/2048) (2039/262144) (by norm_num) hx27
  have hc27 : (-913352579/1250000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-1439902159/2000000000) := cos_encl2 _ (7989/2048) (isub (-913352579/1250000000) (-1439902159/2000000000) (imul_py (-362663771/500000000) (-7253056007/10000000000) pt75.1 hd27.1 (by norm_num)) (imul_nx (-13386303/2500000000) (13386303/2500000000) pt75.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27 : (-867557049/1250000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (-6827413763/10000000000) := sin_encl2 _ (7989/2048) (iadd (-867557049/1250000000) (-6827413763/10000000000) (imul_py (-6884039199/10000000000) (-1720957739/2500000000) pt75.2 hd27.1 (by norm_num)) (imul_nx (-56417193/10000000000) (56417193/10000000000) pt75.1 hd27.2 (by norm_num)) (by norm_num))
  have hr27 : (-347052853/2500000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-1350324953/10000000000) := imul_px (-347052853/2500000000) (-1350324953/10000000000) hp27 hc27 (by norm_num)
  have hi27 : (-329651611/2500000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (-160066903/1250000000) := imul_px (-329651611/2500000000) (-160066903/1250000000) hp27 hs27 (by norm_num)
  have hS27 : (-17521024259/5000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (-4261386429/1250000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (1323595111/625000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (22173913907/10000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (3089119/16777216) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (782399/4194304) := rpow_mid 28 (by norm_num) rp208 rp209 h1 h2
  have hx28 : (4127099/1048576) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (4143749/1048576) := imul_nn (4127099/1048576) (4143749/1048576) hT hL28 (by norm_num)
  have hd28 := dtrig _ (8077/2048) (8325/1048576) (by norm_num) hx28
  have hc28 : (-7007950913/10000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-861697001/1250000000) := cos_encl2 _ (8077/2048) (isub (-7007950913/10000000000) (-861697001/1250000000) (imul_py (-1390174599/2000000000) (-3475326963/5000000000) pt78.1 hd28.1 (by norm_num)) (imul_nx (-28538959/5000000000) (28538959/5000000000) pt78.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28 : (-7244438747/10000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (-1426768299/2000000000) := sin_encl2 _ (8077/2048) (iadd (-7244438747/10000000000) (-1426768299/2000000000) (imul_py (-1797313353/2500000000) (-718902683/1000000000) pt78.2 hd28.1 (by norm_num)) (imul_nx (-11037067/2000000000) (11037067/2000000000) pt78.1 hd28.2 (by norm_num)) (by norm_num))
  have hr28 : (-1307252357/10000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-1269285477/10000000000) := imul_px (-1307252357/10000000000) (-1269285477/10000000000) hp28 hc28 (by norm_num)
  have hi28 : (-1351366433/10000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (-656762281/5000000000) := imul_px (-1351366433/10000000000) (-656762281/5000000000) hp28 hs28 (by norm_num)
  have hS28 : (-290794407/80000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (-35360376909/10000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (19826155343/10000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (4172077869/2000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (3034559/16777216) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (3074743/16777216) := rpow_mid 29 (by norm_num) rp210 rp211 h1 h2
  have hx29 : (2085251/524288) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (2093693/524288) := imul_nn (2085251/524288) (2093693/524288) hT hL29 (by norm_num)
  have hd29 := dtrig _ (4081/1024) (4221/524288) (by norm_num) hx29
  have hc29 : (-3353371447/5000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-3293111563/5000000000) := cos_encl2 _ (4081/1024) (isub (-3353371447/5000000000) (-3293111563/5000000000) (imul_py (-3323295357/5000000000) (-3323187653/5000000000) pt81.1 hd29.1 (by norm_num)) (imul_nx (-3007609/500000000) (3007609/500000000) pt81.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29 : (-1504995803/2000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (-7417714551/10000000000) := sin_encl2 _ (4081/1024) (iadd (-1504995803/2000000000) (-7417714551/10000000000) (imul_py (-3735733927/5000000000) (-466951607/625000000) pt81.2 hd29.1 (by norm_num)) (imul_nx (-53511161/10000000000) (53511161/10000000000) pt81.1 hd29.2 (by norm_num)) (by norm_num))
  have hr29 : (-38410557/312500000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-595637639/5000000000) := imul_px (-38410557/312500000) (-595637639/5000000000) hp29 hc29 (by norm_num)
  have hi29 : (-1379095111/10000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (-1341670301/10000000000) := imul_px (-1379095111/10000000000) (-1341670301/10000000000) hp29 hs29 (by norm_num)
  have hS29 : (-37578438699/10000000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (-36551652187/10000000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (2305882529/1250000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (4879679761/2500000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (745691/4194304) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (1511331/8388608) := rpow_mid 30 (by norm_num) rp212 rp213 h1 h2
  have hx30 : (2106413/524288) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (2115027/524288) := imul_nn (2106413/524288) (2115027/524288) hT hL30 (by norm_num)
  have hd30 := dtrig _ (8245/2048) (4307/524288) (by norm_num) hx30
  have hc30 : (-1280391357/2000000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-784332967/1250000000) := cos_encl2 _ (8245/2048) (isub (-1280391357/2000000000) (-784332967/1250000000) (imul_py (-6338417199/10000000000) (-3169101661/5000000000) pt84.1 hd30.1 (by norm_num)) (imul_nx (-31769793/5000000000) (31769793/5000000000) pt84.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30 : (-3893348799/5000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-7682297041/10000000000) := sin_encl2 _ (8245/2048) (iadd (-3893348799/5000000000) (-7682297041/10000000000) (imul_py (-3867313907/5000000000) (-309374673/400000000) pt84.2 hd30.1 (by norm_num)) (imul_nx (-6508723/1250000000) (6508723/1250000000) pt84.1 hd30.2 (by norm_num)) (by norm_num))
  have hr30 : (-1153406591/10000000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-55777553/500000000) := imul_px (-1153406591/10000000000) (-55777553/500000000) hp30 hc30 (by norm_num)
  have hi30 : (-1402887997/10000000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-170726173/1250000000) := imul_px (-1402887997/10000000000) (-170726173/1250000000) hp30 hs30 (by norm_num)
  have hS30 : (-3873184529/1000000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-37667203247/10000000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (3408834447/2000000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (907645483/500000000) := SI_step 29 hI29 hi30 (by norm_num)
  have hL31 := logb31
  have hp31 : (2933509/16777216) ≤ (((31:ℕ)):ℝ)^(-σ) ∧ (((31:ℕ)):ℝ)^(-σ) ≤ (2973129/16777216) := rpow_mid 31 (by norm_num) rp214 rp215 h1 h2
  have hx31 : (16615/4096) ≤ t * Real.log (((31:ℕ)):ℝ) ∧ t * Real.log (((31:ℕ)):ℝ) ≤ (16681/4096) := imul_nn (16615/4096) (16681/4096) hT hL31 (by norm_num)
  have hd31 := dtrig _ (2081/512) (33/4096) (by norm_num) hx31
  have hc31 : (-6099656973/10000000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ≤ (-298549243/500000000) := cos_encl2 _ (2081/512) (isub (-6099656973/10000000000) (-298549243/500000000) (imul_py (-754427357/1250000000) (-6035222977/10000000000) pt87.1 hd31.1 (by norm_num)) (imul_nx (-64238117/10000000000) (64238117/10000000000) pt87.2 hd31.2 (by norm_num)) (by norm_num))
  have hs31 : (-8021938141/10000000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ≤ (-3962214483/5000000000) := sin_encl2 _ (2081/512) (iadd (-8021938141/10000000000) (-3962214483/5000000000) (imul_py (-398665647/500000000) (-7973054167/10000000000) pt87.2 hd31.1 (by norm_num)) (imul_nx (-48625201/10000000000) (48625201/10000000000) pt87.1 hd31.2 (by norm_num)) (by norm_num))
  have hr31 : (-1080934229/10000000000) ≤ rr 31 σ t ∧ rr 31 σ t ≤ (-261007813/2500000000) := imul_px (-1080934229/10000000000) (-261007813/2500000000) hp31 hc31 (by norm_num)
  have hi31 : (-355396523/2500000000) ≤ ii 31 σ t ∧ ii 31 σ t ≤ (-692796221/5000000000) := imul_px (-355396523/2500000000) (-692796221/5000000000) hp31 hs31 (by norm_num)
  have hS31 : (-39812779519/10000000000) ≤ SR 31 σ t ∧ SR 31 σ t ≤ (-38711234499/10000000000) := SR_step 30 hS30 hr31 (by norm_num)
  have hI31 : (15622586143/10000000000) ≤ SI 31 σ t ∧ SI 31 σ t ≤ (8383658609/5000000000) := SI_step 30 hI30 hi31 (by norm_num)
  have hL32 := logb32
  have hp32 : (2886593/16777216) ≤ (((32:ℕ)):ℝ)^(-σ) ∧ (((32:ℕ)):ℝ)^(-σ) ≤ (1462971/8388608) := rpow_mid 32 (by norm_num) rp216 rp217 h1 h2
  have hx32 : (4292765/1048576) ≤ t * Real.log (((32:ℕ)):ℝ) ∧ t * Real.log (((32:ℕ)):ℝ) ≤ (4309859/1048576) := imul_nn (4292765/1048576) (4309859/1048576) hT hL32 (by norm_num)
  have hd32 := dtrig _ (8401/2048) (8547/1048576) (by norm_num) hx32
  have hc32 : (-1449560119/2500000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ≤ (-5664461757/10000000000) := cos_encl2 _ (8401/2048) (isub (-1449560119/2500000000) (-5664461757/10000000000) (imul_py (-1432861579/2500000000) (-5731255917/10000000000) pt90.1 hd32.1 (by norm_num)) (imul_nx (-834927/125000000) (834927/125000000) pt90.2 hd32.2 (by norm_num)) (by norm_num))
  have hs32 : (-1030157451/1250000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ≤ (-8147552723/10000000000) := sin_encl2 _ (8401/2048) (iadd (-1030157451/1250000000) (-8147552723/10000000000) (imul_py (-8194542277/10000000000) (-4097135027/5000000000) pt90.2 hd32.1 (by norm_num)) (imul_nx (-46717331/10000000000) (46717331/10000000000) pt90.1 hd32.2 (by norm_num)) (by norm_num))
  have hr32 : (-202242319/2000000000) ≤ rr 32 σ t ∧ rr 32 σ t ≤ (-974595287/10000000000) := imul_px (-202242319/2000000000) (-974595287/10000000000) hp32 hc32 (by norm_num)
  have hi32 : (-35931837/250000000) ≤ ii 32 σ t ∧ ii 32 σ t ≤ (-140182189/1000000000) := imul_px (-35931837/250000000) (-140182189/1000000000) hp32 hs32 (by norm_num)
  have hS32 : (-20411995557/5000000000) ≤ SR 32 σ t ∧ SR 32 σ t ≤ (-19842914893/5000000000) := SR_step 31 hS31 hr32 (by norm_num)
  have hI32 : (14185312663/10000000000) ≤ SI 32 σ t ∧ SI 32 σ t ≤ (480171729/312500000) := SI_step 31 hI31 hi32 (by norm_num)
  have hL33 := logb33
  have hp33 : (2841837/16777216) ≤ (((33:ℕ)):ℝ)^(-σ) ∧ (((33:ℕ)):ℝ)^(-σ) ≤ (2880923/16777216) := rpow_mid 33 (by norm_num) rp218 rp219 h1 h2
  have hx33 : (33835/8192) ≤ t * Real.log (((33:ℕ)):ℝ) ∧ t * Real.log (((33:ℕ)):ℝ) ≤ (33973/8192) := imul_nn (33835/8192) (33973/8192) hT hL33 (by norm_num)
  have hd33 := dtrig _ (2119/512) (69/8192) (by norm_num) hx33
  have hc33 : (-5498320111/10000000000) ≤ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ≤ (-5356642323/10000000000) := cos_encl2 _ (2119/512) (isub (-5498320111/10000000000) (-5356642323/10000000000) (imul_py (-2713788741/5000000000) (-678423119/1250000000) pt93.1 hd33.1 (by norm_num)) (imul_nx (-70742629/10000000000) (70742629/10000000000) pt93.2 hd33.2 (by norm_num)) (by norm_num))
  have hs33 : (-527788039/625000000) ≤ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ≤ (-1670575867/2000000000) := sin_encl2 _ (2119/512) (iadd (-527788039/625000000) (-1670575867/2000000000) (imul_py (-524930809/625000000) (-1679719003/2000000000) pt93.2 hd33.1 (by norm_num)) (imul_nx (-285723/62500000) (285723/62500000) pt93.1 hd33.2 (by norm_num)) (by norm_num))
  have hr33 : (-236037923/2500000000) ≤ rr 33 σ t ∧ rr 33 σ t ≤ (-181468777/2000000000) := imul_px (-236037923/2500000000) (-181468777/2000000000) hp33 hc33 (by norm_num)
  have hi33 : (-725038863/5000000000) ≤ ii 33 σ t ∧ ii 33 σ t ≤ (-1414866539/10000000000) := imul_px (-725038863/5000000000) (-1414866539/10000000000) hp33 hs33 (by norm_num)
  have hS33 : (-20884071403/5000000000) ≤ SR 33 σ t ∧ SR 33 σ t ≤ (-40593173671/10000000000) := SR_step 32 hS32 hr33 (by norm_num)
  have hI33 : (12735234937/10000000000) ≤ SI 33 σ t ∧ SI 33 σ t ≤ (13950628789/10000000000) := SI_step 32 hI32 hi33 (by norm_num)
  have hL34 := logb34
  have hp34 : (349885/2097152) ≤ (((34:ℕ)):ℝ)^(-σ) ∧ (((34:ℕ)):ℝ)^(-σ) ≤ (2837909/16777216) := rpow_mid 34 (by norm_num) rp220 rp221 h1 h2
  have hx34 : (4367857/1048576) ≤ t * Real.log (((34:ℕ)):ℝ) ∧ t * Real.log (((34:ℕ)):ℝ) ≤ (4385295/1048576) := imul_nn (4367857/1048576) (4385295/1048576) hT hL34 (by norm_num)
  have hd34 := dtrig _ (2137/512) (8719/1048576) (by norm_num) hx34
  have hc34 : (-2600195799/5000000000) ≤ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ≤ (-5057452947/10000000000) := cos_encl2 _ (2137/512) (isub (-2600195799/5000000000) (-5057452947/10000000000) (imul_py (-5129010929/10000000000) (-320552101/625000000) pt96.1 hd34.1 (by norm_num)) (imul_nx (-71380669/10000000000) (71380669/10000000000) pt96.2 hd34.2 (by norm_num)) (by norm_num))
  have hs34 : (-8627125259/10000000000) ≤ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ≤ (-8541532151/10000000000) := sin_encl2 _ (2137/512) (iadd (-8627125259/10000000000) (-8541532151/10000000000) (imul_py (-858447709/1000000000) (-53651127/62500000) pt96.2 hd34.1 (by norm_num)) (imul_nx (-42648169/10000000000) (42648169/10000000000) pt96.1 hd34.2 (by norm_num)) (by norm_num))
  have hr34 : (-879659541/10000000000) ≤ rr 34 σ t ∧ rr 34 σ t ≤ (-843776189/10000000000) := imul_px (-879659541/10000000000) (-843776189/10000000000) hp34 hc34 (by norm_num)
  have hi34 : (-291860061/2000000000) ≤ ii 34 σ t ∧ ii 34 σ t ≤ (-285010717/2000000000) := imul_px (-291860061/2000000000) (-285010717/2000000000) hp34 hs34 (by norm_num)
  have hS34 : (-42647802347/10000000000) ≤ SR 34 σ t ∧ SR 34 σ t ≤ (-2071847493/500000000) := SR_step 33 hS33 hr34 (by norm_num)
  have hI34 : (1409491829/1250000000) ≤ SI 34 σ t ∧ SI 34 σ t ≤ (3131393801/2500000000) := SI_step 33 hI33 hi34 (by norm_num)
  have hL35 := logb35
  have hp35 : (2758179/16777216) ≤ (((35:ℕ)):ℝ)^(-σ) ∧ (((35:ℕ)):ℝ)^(-σ) ≤ (2796757/16777216) := rpow_mid 35 (by norm_num) rp222 rp223 h1 h2
  have hx35 : (2201797/524288) ≤ t * Real.log (((35:ℕ)):ℝ) ∧ t * Real.log (((35:ℕ)):ℝ) ≤ (2210619/524288) := imul_nn (2201797/524288) (2210619/524288) hT hL35 (by norm_num)
  have hd35 := dtrig _ (4309/1024) (4411/524288) (by norm_num) hx35
  have hc35 : (-613289247/1250000000) ≤ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ≤ (-4758830219/10000000000) := cos_encl2 _ (4309/1024) (isub (-613289247/1250000000) (-4758830219/10000000000) (imul_py (-4832657617/10000000000) (-2416243289/5000000000) pt99.1 hd35.1 (by norm_num)) (imul_nx (-73656359/10000000000) (73656359/10000000000) pt99.2 hd35.2 (by norm_num)) (by norm_num))
  have hs35 : (-1759079139/2000000000) ≤ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ≤ (-4356884253/5000000000) := sin_encl2 _ (4309/1024) (iadd (-1759079139/2000000000) (-4356884253/5000000000) (imul_py (-350189481/400000000) (-1094303397/1250000000) pt99.2 hd35.1 (by norm_num)) (imul_nx (-4065867/1000000000) (4065867/1000000000) pt99.1 hd35.2 (by norm_num)) (by norm_num))
  have hr35 : (-163576221/2000000000) ≤ rr 35 σ t ∧ rr 35 σ t ≤ (-391176509/5000000000) := imul_px (-163576221/2000000000) (-391176509/5000000000) hp35 hc35 (by norm_num)
  have hi35 : (-146618989/1000000000) ≤ ii 35 σ t ∧ ii 35 σ t ≤ (-716272989/5000000000) := imul_px (-146618989/1000000000) (-716272989/5000000000) hp35 hs35 (by norm_num)
  have hS35 : (-10866420863/2500000000) ≤ SR 35 σ t ∧ SR 35 σ t ≤ (-21109651439/5000000000) := SR_step 34 hS34 hr35 (by norm_num)
  have hI35 : (4904872371/5000000000) ≤ SI 35 σ t ∧ SI 35 σ t ≤ (5546514613/5000000000) := SI_step 34 hI34 hi35 (by norm_num)
  have hL36 := logb36
  have hp36 : (2719003/16777216) ≤ (((36:ℕ)):ℝ)^(-σ) ∧ (((36:ℕ)):ℝ)^(-σ) ≤ (344667/2097152) := rpow_mid 36 (by norm_num) rp224 rp225 h1 h2
  have hx36 : (2219097/524288) ≤ t * Real.log (((36:ℕ)):ℝ) ∧ t * Real.log (((36:ℕ)):ℝ) ≤ (2228135/524288) := imul_nn (2219097/524288) (2228135/524288) hT hL36 (by norm_num)
  have hd36 := dtrig _ (4343/1024) (4519/524288) (by norm_num) hx36
  have hc36 : (-4616163749/10000000000) ≤ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ≤ (-4462393161/10000000000) := cos_encl2 _ (4343/1024) (isub (-4616163749/10000000000) (-4462393161/10000000000) (imul_py (-2269681383/5000000000) (-141849817/312500000) pt102.1 hd36.1 (by norm_num)) (imul_nx (-76800983/10000000000) (76800983/10000000000) pt102.2 hd36.2 (by norm_num)) (by norm_num))
  have hs36 : (-8949467671/10000000000) ≤ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ≤ (-2217721087/2500000000) := sin_encl2 _ (4343/1024) (iadd (-8949467671/10000000000) (-2217721087/2500000000) (imul_py (-8910341503/10000000000) (-2227502629/2500000000) pt102.2 hd36.1 (by norm_num)) (imul_nx (-4890771/1250000000) (4890771/1250000000) pt102.1 hd36.2 (by norm_num)) (by norm_num))
  have hr36 : (-94833333/1250000000) ≤ rr 36 σ t ∧ rr 36 σ t ≤ (-28927947/400000000) := imul_px (-94833333/1250000000) (-28927947/400000000) hp36 hc36 (by norm_num)
  have hi36 : (-735422653/5000000000) ≤ ii 36 σ t ∧ ii 36 σ t ≤ (-359415429/2500000000) := imul_px (-735422653/5000000000) (-359415429/2500000000) hp36 hs36 (by norm_num)
  have hS36 : (-11056087529/2500000000) ≤ SR 36 σ t ∧ SR 36 σ t ≤ (-42942501553/10000000000) := SR_step 35 hS35 hr36 (by norm_num)
  have hI36 : (2084724859/2500000000) ≤ SI 36 σ t ∧ SI 36 σ t ≤ (965536751/1000000000) := SI_step 35 hI35 hi36 (by norm_num)
  have hL37 := logb37
  have hp37 : (1340717/8388608) ≤ (((37:ℕ)):ℝ)^(-σ) ∧ (((37:ℕ)):ℝ)^(-σ) ≤ (2719529/16777216) := rpow_mid 37 (by norm_num) rp226 rp227 h1 h2
  have hx37 : (279537/65536) ≤ t * Real.log (((37:ℕ)):ℝ) ∧ t * Real.log (((37:ℕ)):ℝ) ≤ (280655/65536) := imul_nn (279537/65536) (280655/65536) hT hL37 (by norm_num)
  have hd37 := dtrig _ (8753/2048) (559/65536) (by norm_num) hx37
  have hc37 : (-4322713407/10000000000) ≤ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ≤ (-4168102941/10000000000) := cos_encl2 _ (8753/2048) (isub (-4322713407/10000000000) (-4168102941/10000000000) (imul_py (-849097079/2000000000) (-4245330953/10000000000) pt105.1 hd37.1 (by norm_num)) (imul_nx (-19307003/2500000000) (19307003/2500000000) pt105.2 hd37.2 (by norm_num)) (by norm_num))
  have hs37 : (-2272566087/2500000000) ≤ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ≤ (-450875493/500000000) := sin_encl2 _ (8753/2048) (iadd (-2272566087/2500000000) (-450875493/500000000) (imul_py (-9054051787/10000000000) (-9053722421/10000000000) pt105.2 hd37.1 (by norm_num)) (imul_nx (-36212561/10000000000) (36212561/10000000000) pt105.1 hd37.2 (by norm_num)) (by norm_num))
  have hr37 : (-350348487/5000000000) ≤ rr 37 σ t ∧ rr 37 σ t ≤ (-666170891/10000000000) := imul_px (-350348487/5000000000) (-666170891/10000000000) hp37 hc37 (by norm_num)
  have hi37 : (-1473500581/10000000000) ≤ ii 37 σ t ∧ ii 37 σ t ≤ (-1441231819/10000000000) := imul_px (-1473500581/10000000000) (-1441231819/10000000000) hp37 hs37 (by norm_num)
  have hS37 : (-4492504709/1000000000) ≤ SR 37 σ t ∧ SR 37 σ t ≤ (-10902168111/2500000000) := SR_step 36 hS36 hr37 (by norm_num)
  have hI37 : (1373079771/2000000000) ≤ SI 37 σ t ∧ SI 37 σ t ≤ (8214135691/10000000000) := SI_step 36 hI36 hi37 (by norm_num)
  have hL38 := logb38
  have hp38 : (2645365/16777216) ≤ (((38:ℕ)):ℝ)^(-σ) ∧ (((38:ℕ)):ℝ)^(-σ) ≤ (2683227/16777216) := rpow_mid 38 (by norm_num) rp228 rp229 h1 h2
  have hx38 : (563203/131072) ≤ t * Real.log (((38:ℕ)):ℝ) ∧ t * Real.log (((38:ℕ)):ℝ) ≤ (565501/131072) := imul_nn (563203/131072) (565501/131072) hT hL38 (by norm_num)
  have hd38 := dtrig _ (4409/1024) (1149/131072) (by norm_num) hx38
  have hc38 : (-1009136479/2500000000) ≤ Real.cos (t * Real.log (((38:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((38:ℕ)):ℝ)) ≤ (-242210817/625000000) := cos_encl2 _ (4409/1024) (isub (-1009136479/2500000000) (-242210817/625000000) (imul_py (-494504437/1250000000) (-988970873/2500000000) pt108.1 hd38.1 (by norm_num)) (imul_nx (-4025521/500000000) (4025521/500000000) pt108.2 hd38.2 (by norm_num)) (by norm_num))
  have hs38 : (-9218893099/10000000000) ≤ Real.sin (t * Real.log (((38:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((38:ℕ)):ℝ)) ≤ (-9149181619/10000000000) := sin_encl2 _ (4409/1024) (iadd (-9218893099/10000000000) (-9149181619/10000000000) (imul_py (-4592106901/5000000000) (-2295965229/2500000000) pt108.2 hd38.1 (by norm_num)) (imul_nx (-34679297/10000000000) (34679297/10000000000) pt108.1 hd38.2 (by norm_num)) (by norm_num))
  have hr38 : (-32278803/500000000) ≤ rr 38 σ t ∧ rr 38 σ t ≤ (-611053483/10000000000) := imul_px (-32278803/500000000) (-611053483/10000000000) hp38 hc38 (by norm_num)
  have hi38 : (-294880663/2000000000) ≤ ii 38 σ t ∧ ii 38 σ t ≤ (-1442606737/10000000000) := imul_px (-294880663/2000000000) (-1442606737/10000000000) hp38 hs38 (by norm_num)
  have hS38 : (-911412463/200000000) ≤ SR 38 σ t ∧ SR 38 σ t ≤ (-44219725927/10000000000) := SR_step 37 hS37 hr38 (by norm_num)
  have hI38 : (269549777/500000000) ≤ SI 38 σ t ∧ SI 38 σ t ≤ (3385764477/5000000000) := SI_step 37 hI37 hi38 (by norm_num)
  have hL39 := logb39
  have hp39 : (652675/4194304) ≤ (((39:ℕ)):ℝ)^(-σ) ∧ (((39:ℕ)):ℝ)^(-σ) ≤ (2648335/16777216) := rpow_mid 39 (by norm_num) rp230 rp231 h1 h2
  have hx39 : (2268657/524288) ≤ t * Real.log (((39:ℕ)):ℝ) ∧ t * Real.log (((39:ℕ)):ℝ) ≤ (2277903/524288) := imul_nn (2268657/524288) (2277903/524288) hT hL39 (by norm_num)
  have hd39 := dtrig _ (555/128) (4623/524288) (by norm_num) hx39
  have hc39 : (-3758229717/10000000000) ≤ Real.cos (t * Real.log (((39:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((39:ℕ)):ℝ)) ≤ (-1797041247/5000000000) := cos_encl2 _ (555/128) (isub (-3758229717/10000000000) (-1797041247/5000000000) (imul_py (-919056891/2500000000) (-3676084647/10000000000) pt111.1 hd39.1 (by norm_num)) (imul_nx (-82002153/10000000000) (82002153/10000000000) pt111.2 hd39.2 (by norm_num)) (by norm_num))
  have hs39 : (-4666082909/5000000000) ≤ Real.sin (t * Real.log (((39:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((39:ℕ)):ℝ)) ≤ (-4633486369/5000000000) := sin_encl2 _ (555/128) (iadd (-4666082909/5000000000) (-4633486369/5000000000) (imul_py (-4649875023/5000000000) (-929938851/1000000000) pt111.2 hd39.1 (by norm_num)) (imul_nx (-8103943/2500000000) (8103943/2500000000) pt111.1 hd39.2 (by norm_num)) (by norm_num))
  have hr39 : (-74156011/1250000000) ≤ rr 39 σ t ∧ rr 39 σ t ≤ (-559274623/10000000000) := imul_px (-74156011/1250000000) (-559274623/10000000000) hp39 hc39 (by norm_num)
  have hi39 : (-368277749/2500000000) ≤ ii 39 σ t ∧ ii 39 σ t ≤ (-1442032201/10000000000) := imul_px (-368277749/2500000000) (-1442032201/10000000000) hp39 hs39 (by norm_num)
  have hS39 : (-23081935619/5000000000) ≤ SR 39 σ t ∧ SR 39 σ t ≤ (-895580011/200000000) := SR_step 38 hS38 hr39 (by norm_num)
  have hI39 : (30608473/78125000) ≤ SI 39 σ t ∧ SI 39 σ t ≤ (5329496753/10000000000) := SI_step 38 hI38 hi39 (by norm_num)
  have hL40 := logb40
  have hp40 : (1288675/8388608) ≤ (((40:ℕ)):ℝ)^(-σ) ∧ (((40:ℕ)):ℝ)^(-σ) ≤ (2614763/16777216) := rpow_mid 40 (by norm_num) rp232 rp233 h1 h2
  have hx40 : (2284579/524288) ≤ t * Real.log (((40:ℕ)):ℝ) ∧ t * Real.log (((40:ℕ)):ℝ) ≤ (2293725/524288) := imul_nn (2284579/524288) (2293725/524288) hT hL40 (by norm_num)
  have hd40 := dtrig _ (4471/1024) (4573/524288) (by norm_num) hx40
  have hc40 : (-3475099363/10000000000) ≤ Real.cos (t * Real.log (((40:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((40:ℕ)):ℝ)) ≤ (-1655436479/5000000000) := cos_encl2 _ (4471/1024) (isub (-3475099363/10000000000) (-1655436479/5000000000) (imul_py (-424131337/1250000000) (-27143373/80000000) pt114.1 hd40.1 (by norm_num)) (imul_nx (-82048667/10000000000) (82048667/10000000000) pt114.2 hd40.2 (by norm_num)) (by norm_num))
  have hs40 : (-9436359121/10000000000) ≤ Real.sin (t * Real.log (((40:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((40:ℕ)):ℝ)) ≤ (-9376810843/10000000000) := sin_encl2 _ (4471/1024) (iadd (-9436359121/10000000000) (-9376810843/10000000000) (imul_py (-1175845487/1250000000) (-2351601517/2500000000) pt114.2 hd40.1 (by norm_num)) (imul_nx (-1183809/400000000) (1183809/400000000) pt114.1 hd40.2 (by norm_num)) (by norm_num))
  have hr40 : (-108320251/2000000000) ≤ rr 40 σ t ∧ rr 40 σ t ≤ (-127155757/2500000000) := imul_px (-108320251/2000000000) (-127155757/2500000000) hp40 hc40 (by norm_num)
  have hi40 : (-1470675629/10000000000) ≤ ii 40 σ t ∧ ii 40 σ t ≤ (-1440484727/10000000000) := imul_px (-1470675629/10000000000) (-1440484727/10000000000) hp40 hs40 (by norm_num)
  have hS40 : (-46705472493/10000000000) ≤ SR 40 σ t ∧ SR 40 σ t ≤ (-22643811789/5000000000) := SR_step 39 hS39 hr40 (by norm_num)
  have hI40 : (489441783/2000000000) ≤ SI 40 σ t ∧ SI 40 σ t ≤ (1944506013/5000000000) := SI_step 39 hI39 hi40 (by norm_num)
  have hL41 := logb41
  have hp41 : (1272617/8388608) ≤ (((41:ℕ)):ℝ)^(-σ) ∧ (((41:ℕ)):ℝ)^(-σ) ≤ (2582429/16777216) := rpow_mid 41 (by norm_num) rp234 rp235 h1 h2
  have hx41 : (4599743/1048576) ≤ t * Real.log (((41:ℕ)):ℝ) ∧ t * Real.log (((41:ℕ)):ℝ) ≤ (4618305/1048576) := imul_nn (4599743/1048576) (4618305/1048576) hT hL41 (by norm_num)
  have hd41 := dtrig _ (4501/1024) (9281/1048576) (by norm_num) hx41
  have hc41 : (-1600074519/5000000000) ≤ Real.cos (t * Real.log (((41:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((41:ℕ)):ℝ)) ≤ (-606363899/2000000000) := cos_encl2 _ (4501/1024) (isub (-1600074519/5000000000) (-606363899/2000000000) (imul_py (-194752831/625000000) (-3115923237/10000000000) pt117.1 hd41.1 (by norm_num)) (imul_nx (-42051871/5000000000) (42051871/5000000000) pt117.2 hd41.2 (by norm_num)) (by norm_num))
  have hs41 : (-9529699079/10000000000) ≤ Real.sin (t * Real.log (((41:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((41:ℕ)):ℝ)) ≤ (-118427079/125000000) := sin_encl2 _ (4501/1024) (iadd (-9529699079/10000000000) (-118427079/125000000) (imul_py (-4751059401/5000000000) (-9501746597/10000000000) pt117.2 hd41.1 (by norm_num)) (imul_nx (-27580277/10000000000) (27580277/10000000000) pt117.1 hd41.2 (by norm_num)) (by norm_num))
  have hr41 : (-492582183/10000000000) ≤ rr 41 σ t ∧ rr 41 σ t ≤ (-459950569/10000000000) := imul_px (-492582183/10000000000) (-459950569/10000000000) hp41 hc41 (by norm_num)
  have hi41 : (-58674267/400000000) ≤ ii 41 σ t ∧ ii 41 σ t ≤ (-143730463/1000000000) := imul_px (-58674267/400000000) (-143730463/1000000000) hp41 hs41 (by norm_num)
  have hS41 : (-11799513669/2500000000) ≤ SR 41 σ t ∧ SR 41 σ t ≤ (-45747574147/10000000000) := SR_step 40 hS40 hr41 (by norm_num)
  have hI41 : (12254403/125000000) ≤ SI 41 σ t ∧ SI 41 σ t ≤ (612926849/2500000000) := SI_step 40 hI40 hi41 (by norm_num)
  have hL42 := logb42
  have hp42 : (2514277/16777216) ≤ (((42:ℕ)):ℝ)^(-σ) ∧ (((42:ℕ)):ℝ)^(-σ) ≤ (2551261/16777216) := rpow_mid 42 (by norm_num) rp236 rp237 h1 h2
  have hx42 : (4629477/1048576) ≤ t * Real.log (((42:ℕ)):ℝ) ∧ t * Real.log (((42:ℕ)):ℝ) ≤ (4647963/1048576) := imul_nn (4629477/1048576) (4647963/1048576) hT hL42 (by norm_num)
  have hd42 := dtrig _ (2265/512) (9243/1048576) (by norm_num) hx42
  have hc42 : (-1465116181/5000000000) ≤ Real.cos (t * Real.log (((42:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((42:ℕ)):ℝ)) ≤ (-2761114639/10000000000) := cos_encl2 _ (2265/512) (isub (-1465116181/5000000000) (-2761114639/10000000000) (imul_py (-142286439/500000000) (-2845618221/10000000000) pt120.1 hd42.1 (by norm_num)) (imul_nx (-42251791/5000000000) (42251791/5000000000) pt120.2 hd42.2 (by norm_num)) (by norm_num))
  have hs42 : (-9611628661/10000000000) ≤ Real.sin (t * Real.log (((42:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((42:ℕ)):ℝ)) ≤ (-956108709/1000000000) := sin_encl2 _ (2265/512) (iadd (-9611628661/10000000000) (-956108709/1000000000) (imul_py (-9586544097/10000000000) (-4793085827/5000000000) pt120.2 hd42.1 (by norm_num)) (imul_nx (-6271141/2500000000) (6271141/2500000000) pt120.1 hd42.2 (by norm_num)) (by norm_num))
  have hr42 : (-222795831/5000000000) ≤ rr 42 σ t ∧ rr 42 σ t ≤ (-51723473/1250000000) := imul_px (-222795831/5000000000) (-51723473/1250000000) hp42 hc42 (by norm_num)
  have hi42 : (-146161159/1000000000) ≤ ii 42 σ t ∧ ii 42 σ t ≤ (-5731397/40000000) := imul_px (-146161159/1000000000) (-5731397/40000000) hp42 hs42 (by norm_num)
  have hS42 : (-23821823169/5000000000) ≤ SR 42 σ t ∧ SR 42 σ t ≤ (-46161361931/10000000000) := SR_step 41 hS41 hr42 (by norm_num)
  have hI42 : (-9625187/200000000) ≤ SI 42 σ t ∧ SI 42 σ t ≤ (509429073/5000000000) := SI_step 41 hI41 hi42 (by norm_num)
  have hL43 := logb43
  have hp43 : (2484413/16777216) ≤ (((43:ℕ)):ℝ)^(-σ) ∧ (((43:ℕ)):ℝ)^(-σ) ≤ (2521189/16777216) := rpow_mid 43 (by norm_num) rp238 rp239 h1 h2
  have hx43 : (582323/131072) ≤ t * Real.log (((43:ℕ)):ℝ) ∧ t * Real.log (((43:ℕ)):ℝ) ≤ (584653/131072) := imul_nn (582323/131072) (584653/131072) hT hL43 (by norm_num)
  have hd43 := dtrig _ (9117/2048) (1165/131072) (by norm_num) hx43
  have hc43 : (-665931637/2500000000) ≤ Real.cos (t * Real.log (((43:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((43:ℕ)):ℝ)) ≤ (-1245933931/5000000000) := cos_encl2 _ (9117/2048) (isub (-665931637/2500000000) (-1245933931/5000000000) (imul_py (-2577848119/10000000000) (-2577746291/10000000000) pt123.1 hd43.1 (by norm_num)) (imul_nx (-85878429/10000000000) (85878429/10000000000) pt123.2 hd43.2 (by norm_num)) (by norm_num))
  have hs43 : (-1936987219/2000000000) ≤ Real.sin (t * Real.log (((43:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((43:ℕ)):ℝ)) ≤ (-9638729349/10000000000) := sin_encl2 _ (9117/2048) (iadd (-1936987219/2000000000) (-9638729349/10000000000) (imul_py (-193240471/200000000) (-4830820947/5000000000) pt123.2 hd43.1 (by norm_num)) (imul_nx (-4582509/2000000000) (4582509/2000000000) pt123.1 hd43.2 (by norm_num)) (by norm_num))
  have hr43 : (-3202323/80000000) ≤ rr 43 σ t ∧ rr 43 σ t ≤ (-184501079/5000000000) := imul_px (-3202323/80000000) (-184501079/5000000000) hp43 hc43 (by norm_num)
  have hi43 : (-727699827/5000000000) ≤ ii 43 σ t ∧ ii 43 σ t ≤ (-713663831/5000000000) := imul_px (-727699827/5000000000) (-713663831/5000000000) hp43 hs43 (by norm_num)
  have hS43 : (-48043936713/10000000000) ≤ SR 43 σ t ∧ SR 43 σ t ≤ (-46530364089/10000000000) := SR_step 42 hS42 hr43 (by norm_num)
  have hI43 : (-484164751/2500000000) ≤ SI 43 σ t ∧ SI 43 σ t ≤ (-102117379/2500000000) := SI_step 42 hI42 hi43 (by norm_num)
  have hL44 := logb44
  have hp44 : (2455577/16777216) ≤ (((44:ℕ)):ℝ)^(-σ) ∧ (((44:ℕ)):ℝ)^(-σ) ≤ (1246075/8388608) := rpow_mid 44 (by norm_num) rp240 rp241 h1 h2
  have hx44 : (1171803/262144) ≤ t * Real.log (((44:ℕ)):ℝ) ∧ t * Real.log (((44:ℕ)):ℝ) ≤ (1176485/262144) := imul_nn (1171803/262144) (1176485/262144) hT hL44 (by norm_num)
  have hd44 := dtrig _ (9173/2048) (2341/262144) (by norm_num) hx44
  have hc44 : (-479920489/2000000000) ≤ Real.cos (t * Real.log (((44:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((44:ℕ)):ℝ)) ≤ (-2225748217/10000000000) := cos_encl2 _ (9173/2048) (isub (-479920489/2000000000) (-2225748217/10000000000) (imul_py (-2312721441/10000000000) (-2312629221/10000000000) pt126.1 hd44.1 (by norm_num)) (imul_nx (-21720251/2500000000) (21720251/2500000000) pt126.2 hd44.2 (by norm_num)) (by norm_num))
  have hs44 : (-2437386013/2500000000) ≤ Real.sin (t * Real.log (((44:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((44:ℕ)):ℝ)) ≤ (-4853924979/5000000000) := sin_encl2 _ (9173/2048) (iadd (-2437386013/2500000000) (-4853924979/5000000000) (imul_py (-2432222743/2500000000) (-4864251519/5000000000) pt126.2 hd44.1 (by norm_num)) (imul_nx (-516327/250000000) (516327/250000000) pt126.1 hd44.2 (by norm_num)) (by norm_num))
  have hr44 : (-356445863/10000000000) ≤ rr 44 σ t ∧ rr 44 σ t ≤ (-65153791/2000000000) := imul_px (-356445863/10000000000) (-65153791/2000000000) hp44 hc44 (by norm_num)
  have hi44 : (-724116749/5000000000) ≤ ii 44 σ t ∧ ii 44 σ t ≤ (-1420877759/10000000000) := imul_px (-724116749/5000000000) (-1420877759/10000000000) hp44 hs44 (by norm_num)
  have hS44 : (-3025023911/625000000) ≤ SR 44 σ t ∧ SR 44 σ t ≤ (-11714033261/2500000000) := SR_step 43 hS43 hr44 (by norm_num)
  have hI44 : (-1692446251/5000000000) ≤ SI 44 σ t ∧ SI 44 σ t ≤ (-73173891/400000000) := SI_step 43 hI43 hi44 (by norm_num)
  have hL45 := logb45
  have hp45 : (1213857/8388608) ≤ (((45:ℕ)):ℝ)^(-σ) ∧ (((45:ℕ)):ℝ)^(-σ) ≤ (308011/2097152) := rpow_mid 45 (by norm_num) rp242 rp243 h1 h2
  have hx45 : (4714689/1048576) ≤ t * Real.log (((45:ℕ)):ℝ) ∧ t * Real.log (((45:ℕ)):ℝ) ≤ (4733759/1048576) := imul_nn (4714689/1048576) (4733759/1048576) hT hL45 (by norm_num)
  have hd45 := dtrig _ (9227/2048) (9535/1048576) (by norm_num) hx45
  have hc45 : (-42888301/200000000) ≤ Real.cos (t * Real.log (((45:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((45:ℕ)):ℝ)) ≤ (-1966347533/10000000000) := cos_encl2 _ (9227/2048) (isub (-42888301/200000000) (-1966347533/10000000000) (imul_py (-1027711891/5000000000) (-2055338801/10000000000) pt129.1 hd45.1 (by norm_num)) (imul_nx (-22247817/2500000000) (22247817/2500000000) pt129.2 hd45.2 (by norm_num)) (by norm_num))
  have hs45 : (-1961034543/2000000000) ≤ Real.sin (t * Real.log (((45:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((45:ℕ)):ℝ)) ≤ (-4883693497/5000000000) := sin_encl2 _ (9227/2048) (iadd (-1961034543/2000000000) (-4883693497/5000000000) (imul_py (-9786482161/10000000000) (-2446519387/2500000000) pt129.2 hd45.1 (by norm_num)) (imul_nx (-9345277/5000000000) (9345277/5000000000) pt129.1 hd45.2 (by norm_num)) (by norm_num))
  have hr45 : (-2460567/78125000) ≤ rr 45 σ t ∧ rr 45 σ t ≤ (-284536447/10000000000) := imul_px (-2460567/78125000) (-284536447/10000000000) hp45 hc45 (by norm_num)
  have hi45 : (-360024101/2500000000) ≤ ii 45 σ t ∧ ii 45 σ t ≤ (-706685249/5000000000) := imul_px (-360024101/2500000000) (-706685249/5000000000) hp45 hs45 (by norm_num)
  have hS45 : (-3044708447/625000000) ≤ SR 45 σ t ∧ SR 45 σ t ≤ (-47140669491/10000000000) := SR_step 44 hS44 hr45 (by norm_num)
  have hI45 : (-2412494453/5000000000) ≤ SI 45 σ t ∧ SI 45 σ t ≤ (-3242717773/10000000000) := SI_step 44 hI44 hi45 (by norm_num)
  have hL46 := logb46
  have hp46 : (4689/32768) ≤ (((46:ℕ)):ℝ)^(-σ) ∧ (((46:ℕ)):ℝ)^(-σ) ≤ (609237/4194304) := rpow_mid 46 (by norm_num) rp244 rp245 h1 h2
  have hx46 : (4742271/1048576) ≤ t * Real.log (((46:ℕ)):ℝ) ∧ t * Real.log (((46:ℕ)):ℝ) ≤ (4761473/1048576) := imul_nn (4742271/1048576) (4761473/1048576) hT hL46 (by norm_num)
  have hd46 := dtrig _ (9281/2048) (9601/1048576) (by norm_num) hx46
  have hc46 : (-235846187/1250000000) ≤ Real.cos (t * Real.log (((46:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((46:ℕ)):ℝ)) ≤ (-213318703/1250000000) := cos_encl2 _ (9281/2048) (isub (-235846187/1250000000) (-213318703/1250000000) (imul_py (-898348609/5000000000) (-898310951/5000000000) pt132.1 hd46.1 (by norm_num)) (imul_nx (-45036139/5000000000) (45036139/5000000000) pt132.2 hd46.2 (by norm_num)) (by norm_num))
  have hs46 : (-985372087/1000000000) ≤ Real.sin (t * Real.log (((46:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((46:ℕ)):ℝ)) ≤ (-9820406571/10000000000) := sin_encl2 _ (9281/2048) (iadd (-985372087/1000000000) (-9820406571/10000000000) (imul_py (-4918634951/5000000000) (-9836857539/10000000000) pt132.2 hd46.1 (by norm_num)) (imul_nx (-2056371/1250000000) (2056371/1250000000) pt132.1 hd46.2 (by norm_num)) (by norm_num))
  have hr46 : (-137029861/5000000000) ≤ rr 46 σ t ∧ rr 46 σ t ≤ (-244202001/10000000000) := imul_px (-137029861/5000000000) (-244202001/10000000000) hp46 hc46 (by norm_num)
  have hi46 : (-286257331/2000000000) ≤ ii 46 σ t ∧ ii 46 σ t ≤ (-1405269971/10000000000) := imul_px (-286257331/2000000000) (-1405269971/10000000000) hp46 hs46 (by norm_num)
  have hS46 : (-24494697437/5000000000) ≤ SR 46 σ t ∧ SR 46 σ t ≤ (-11846217873/2500000000) := SR_step 45 hS45 hr46 (by norm_num)
  have hI46 : (-6256275561/10000000000) ≤ SI 46 σ t ∧ SI 46 σ t ≤ (-145249617/312500000) := SI_step 45 hI45 hi46 (by norm_num)
  have hL47 := logb47
  have hp47 : (593673/4194304) ≤ (((47:ℕ)):ℝ)^(-σ) ∧ (((47:ℕ)):ℝ)^(-σ) ≤ (2410681/16777216) := rpow_mid 47 (by norm_num) rp246 rp247 h1 h2
  have hx47 : (4768909/1048576) ≤ t * Real.log (((47:ℕ)):ℝ) ∧ t * Real.log (((47:ℕ)):ℝ) ≤ (4788083/1048576) := imul_nn (4768909/1048576) (4788083/1048576) hT hL47 (by norm_num)
  have hd47 := dtrig _ (9333/2048) (9587/1048576) (by norm_num) hx47
  have hc47 : (-204587437/1250000000) ≤ Real.cos (t * Real.log (((47:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((47:ℕ)):ℝ)) ≤ (-727988439/5000000000) := cos_encl2 _ (9333/2048) (isub (-204587437/1250000000) (-727988439/5000000000) (imul_py (-193296313/1250000000) (-154630587/1000000000) pt135.1 hd47.1 (by norm_num)) (imul_nx (-2822781/312500000) (2822781/312500000) pt135.2 hd47.2 (by norm_num)) (by norm_num))
  have hs47 : (-1978770349/2000000000) ≤ Real.sin (t * Real.log (((47:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((47:ℕ)):ℝ)) ≤ (-4932581131/5000000000) := sin_encl2 _ (9333/2048) (iadd (-1978770349/2000000000) (-4932581131/5000000000) (imul_py (-9879713471/10000000000) (-1234912567/1250000000) pt135.2 hd47.1 (by norm_num)) (imul_nx (-7069137/5000000000) (7069137/5000000000) pt135.1 hd47.2 (by norm_num)) (by norm_num))
  have hr47 : (-9406949/400000000) ≤ rr 47 σ t ∧ rr 47 σ t ≤ (-206082859/10000000000) := imul_px (-9406949/400000000) (-206082859/10000000000) hp47 hc47 (by norm_num)
  have hi47 : (-35540641/250000000) ≤ ii 47 σ t ∧ ii 47 σ t ≤ (-1396341437/10000000000) := imul_px (-35540641/250000000) (-1396341437/10000000000) hp47 hs47 (by norm_num)
  have hS47 : (-49224568599/10000000000) ≤ SR 47 σ t ∧ SR 47 σ t ≤ (-47590954351/10000000000) := SR_step 46 hS46 hr47 (by norm_num)
  have hI47 : (-7677901201/10000000000) ≤ SI 47 σ t ∧ SI 47 σ t ≤ (-6044329181/10000000000) := SI_step 46 hI46 hi47 (by norm_num)
  have e1 := imul_nx (5855918211/2500000000) (24420000829/10000000000) hM hS47 (by norm_num)
  have e2 := imul_px (-2276377739/2500000000) (-1427972769/2000000000) hT hI47 (by norm_num)
  have e3 := icmul (-442126603/400000000) (-9685894373/10000000000) (((47:ℕ)):ℝ) (by positivity) hr47 (by norm_num)
  have hPR : (3264996813/10000000000) ≤ PRe 47 σ t ∧ PRe 47 σ t ≤ (7594242611/10000000000) := iadd (3264996813/10000000000) (7594242611/10000000000) (iadd (447442559/312500000) (2160017123/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-58377261823/10000000000) (-56216814827/10000000000) hT hS47 (by norm_num)
  have f2 := imul_nx (743735817/2500000000) (3808958799/10000000000) hM hI47 (by norm_num)
  have f3 := icmul (-1670410127/250000000) (-65628047539/10000000000) (((47:ℕ)):ℝ) (by positivity) hi47 (by norm_num)
  have hPI : (3441826917/10000000000) ≤ PIm 47 σ t ∧ PIm 47 σ t ≤ (1524929397/2000000000) := isub (3441826917/10000000000) (1524929397/2000000000) (isub (-31093110311/5000000000) (-11838351619/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3264996813/10000000000)^2 ≤ PRe 47 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3441826917/10000000000)^2 ≤ PIm 47 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 47 σ t (129/256) (65/128) (759/640) (2410681/16777216) (3264996813/10000000000) (3441826917/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp47.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx2 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (129/256)) (h3 : (759/640) ≤ t) (h4 : t ≤ (381/320)) : ZC σ t := by
  refine ⟨53, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (759/640) ≤ t ∧ t ≤ (381/320) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-127/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11831203/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (107745/131072) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (108191/131072) := imul_nn (107745/131072) (108191/131072) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1687/2048) (223/131072) (by norm_num) hx2
  have hc2 : (1356479413/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (6807372099/10000000000) := cos_encl2 _ (1687/2048) (isub (1356479413/2000000000) (6807372099/10000000000) (imul_nn (424679979/625000000) (13589779/20000000) pt248.1 hd2.1 (by norm_num)) (imul_px (-12482599/10000000000) (12482599/10000000000) pt248.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (7325286273/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (7348417933/10000000000) := sin_encl2 _ (1687/2048) (iadd (7325286273/10000000000) (7348417933/10000000000) (imul_nn (7336846793/10000000000) (7336857413/10000000000) pt248.2 hd2.1 (by norm_num)) (imul_px (-289013/250000000) (289013/250000000) pt248.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2391455069/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4813540109/10000000000) := imul_nn (2391455069/5000000000) (4813540109/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (40357443/78125000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (5196117377/10000000000) := imul_nn (40357443/78125000) (5196117377/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (7391455069/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14813540109/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (40357443/78125000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (5196117377/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (602803/1048576) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (683087/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (686001/524288) := imul_nn (683087/524288) (686001/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1337/1024) (1457/524288) (by norm_num) hx3
  have hc3 : (2593539987/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2647188157/10000000000) := cos_encl2 _ (1337/1024) (isub (2593539987/10000000000) (2647188157/10000000000) (imul_nn (655089753/2500000000) (655092283/2500000000) pt249.1 hd3.1 (by norm_num)) (imul_px (-1072761/400000000) (1072761/400000000) pt249.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (482162961/500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9657860537/10000000000) := sin_encl2 _ (1337/1024) (iadd (482162961/500000000) (9657860537/10000000000) (imul_nn (1930108249/2000000000) (603161157/625000000) pt249.2 hd3.1 (by norm_num)) (imul_px (-291281/400000000) (291281/400000000) pt249.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1490968403/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1528355241/10000000000) := imul_nn (1490968403/10000000000) (1528355241/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (346480941/625000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (696996251/1250000000) := imul_nn (346480941/625000000) (696996251/1250000000) hp3 hs3 (by norm_num)
  have hS3 : (16273878541/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (326837907/200000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (133868097/125000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2154417477/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (4171651/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (107745/65536) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (108191/65536) := imul_nn (107745/65536) (108191/65536) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1687/1024) (223/65536) (by norm_num) hx4
  have hc4 : (-199955623/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-731963751/10000000000) := cos_encl2 _ (1687/1024) (isub (-199955623/2500000000) (-731963751/10000000000) (imul_py (-765895339/10000000000) (-95736363/1250000000) pt250.1 hd4.1 (by norm_num)) (imul_px (-33927153/10000000000) (33927153/10000000000) pt250.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (1993592647/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9973233199/10000000000) := sin_encl2 _ (1687/1024) (iadd (1993592647/2000000000) (9973233199/10000000000) (imul_nn (1994113871/2000000000) (9970627079/10000000000) pt250.2 hd4.1 (by norm_num)) (imul_nx (-65153/250000000) (65153/250000000) pt250.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-199955671/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-72801049/2000000000) := imul_px (-199955671/5000000000) (-72801049/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (99141273/200000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4986617789/10000000000) := imul_nn (99141273/200000000) (4986617789/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (15873967199/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3195578021/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1566651141/1000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7879352587/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3727987/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (2001409/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2009599/1048576) := imul_nn (2001409/1048576) (2009599/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3917/2048) (4095/1048576) (by norm_num) hx5
  have hc5 : (-423580183/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1657514107/5000000000) := cos_encl2 _ (3917/2048) (isub (-423580183/1250000000) (-1657514107/5000000000) (imul_py (-167592381/500000000) (-1675911029/5000000000) pt251.1 hd5.1 (by norm_num)) (imul_px (-9198461/2500000000) (9198461/2500000000) pt251.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9408362357/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4717307061/5000000000) := sin_encl2 _ (3917/2048) (iadd (9408362357/10000000000) (4717307061/5000000000) (imul_nn (2355363079/2500000000) (9421524163/10000000000) pt251.2 hd5.1 (by norm_num)) (imul_nx (-13089959/10000000000) (13089959/10000000000) pt251.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-1515447121/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-368308487/2500000000) := imul_px (-1515447121/10000000000) (-368308487/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (522647091/1250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4219289341/10000000000) := imul_nn (522647091/1250000000) (4219289341/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (7179260039/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (14504656157/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (9923844069/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (3995598903/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (850187/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (1113849/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1118471/524288) := imul_nn (1113849/524288) (1118471/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (545/256) (2311/524288) (by norm_num) hx6
  have hc6 : (-5333228929/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-131459927/250000000) := cos_encl2 _ (545/256) (isub (-5333228929/10000000000) (-131459927/250000000) (imul_py (-5295838729/10000000000) (-66197341/125000000) pt252.1 hd6.1 (by norm_num)) (imul_px (-186951/50000000) (186951/50000000) pt252.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (1691829991/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4252959617/5000000000) := sin_encl2 _ (545/256) (iadd (1691829991/2000000000) (4252959617/5000000000) (imul_nn (8482493391/10000000000) (4241287899/5000000000) pt252.2 hd6.1 (by norm_num)) (imul_nx (-5835859/2500000000) (5835859/2500000000) pt252.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-544320577/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-426351627/2000000000) := imul_px (-544320577/2500000000) (-426351627/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (3429345761/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3472528127/10000000000) := imul_nn (3429345761/10000000000) (3472528127/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1218123777/1000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (6186449011/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (23277033899/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (11725261321/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6293171/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (604957/262144) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (607459/262144) := imul_nn (604957/262144) (607459/262144) hT hL7 (by norm_num)
  have hd7 := dtrig _ (37/16) (1251/262144) (by norm_num) hx7
  have hc7 : (-6790636639/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1680046817/2500000000) := cos_encl2 _ (37/16) (isub (-6790636639/10000000000) (-1680046817/2500000000) (imul_py (-422215651/625000000) (-6755373491/10000000000) pt253.1 hd7.1 (by norm_num)) (imul_px (-35186223/10000000000) (35186223/10000000000) pt253.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (7340864987/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (3702712741/5000000000) := sin_encl2 _ (37/16) (iadd (7340864987/10000000000) (3702712741/5000000000) (imul_nn (1474620651/2000000000) (3686593607/5000000000) pt253.2 hd7.1 (by norm_num)) (imul_nx (-8059567/2500000000) (8059567/2500000000) pt253.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-2566620369/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-315094647/1250000000) := imul_px (-2566620369/10000000000) (-315094647/1250000000) hp7 hc7 (by norm_num)
  have hi7 : (2753574767/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1399494399/5000000000) := imul_nn (2753574767/10000000000) (1399494399/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (9614617401/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (4926070423/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (13015304333/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (328118893/125000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5883653/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (323235/131072) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (324573/131072) := imul_nn (323235/131072) (324573/131072) hT hL8 (by norm_num)
  have hd8 := dtrig _ (5061/2048) (669/131072) (by norm_num) hx8
  have hc8 : (-3933717959/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1950977673/2500000000) := cos_encl2 _ (5061/2048) (isub (-3933717959/5000000000) (-1950977673/2500000000) (imul_py (-7835724339/10000000000) (-7835622271/10000000000) pt254.1 hd8.1 (by norm_num)) (imul_px (-31711579/10000000000) (31711579/10000000000) pt254.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3086464729/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (78162481/125000000) := sin_encl2 _ (5061/2048) (iadd (3086464729/5000000000) (78162481/125000000) (imul_nn (388307719/625000000) (3106502217/5000000000) pt254.2 hd8.1 (by norm_num)) (imul_nx (-19997023/5000000000) (19997023/5000000000) pt254.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2781559769/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2736777219/10000000000) := imul_px (-2781559769/10000000000) (-2736777219/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (27060043/125000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (552692427/2500000000) := imul_nn (27060043/125000000) (552692427/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (213533051/312500000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (7115363627/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (14097706053/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (7115070287/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5544609/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (2732179/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2743149/1048576) := imul_nn (2732179/1048576) (2743149/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5347/2048) (5485/1048576) (by norm_num) hx9
  have hc9 : (-8650740487/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8597666633/10000000000) := cos_encl2 _ (5347/2048) (isub (-8650740487/10000000000) (-8597666633/10000000000) (imul_py (-2156065639/2500000000) (-2156036141/2500000000) pt255.1 hd9.1 (by norm_num)) (imul_px (-26477931/10000000000) (26477931/10000000000) pt255.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (627080667/1250000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (5106939963/10000000000) := sin_encl2 _ (5347/2048) (iadd (627080667/1250000000) (5106939963/10000000000) (imul_nn (5061758023/10000000000) (1265456819/2500000000) pt255.2 hd9.1 (by norm_num)) (imul_nx (-45112687/10000000000) (45112687/10000000000) pt255.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-1441790769/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2841395127/10000000000) := imul_px (-1441790769/5000000000) (-2841395127/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (828961637/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1702314133/10000000000) := imul_nn (828961637/5000000000) (1702314133/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (1974738047/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (8547937/20000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (1492666769/500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (30162595281/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2628957/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (2863369/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2875127/1048576) := imul_nn (2863369/1048576) (2875127/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (1401/512) (5879/1048576) (by norm_num) hx10
  have hc10 : (-9212086247/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-4583866013/5000000000) := cos_encl2 _ (1401/512) (isub (-9212086247/10000000000) (-4583866013/5000000000) (imul_py (-4594990679/5000000000) (-1837967383/2000000000) pt256.1 hd10.1 (by norm_num)) (imul_px (-22104889/10000000000) (22104889/10000000000) pt256.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (778206353/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (124816993/312500000) := sin_encl2 _ (1401/512) (iadd (778206353/2000000000) (124816993/312500000) (imul_nn (1971278393/5000000000) (788523751/2000000000) pt256.2 hd10.1 (by norm_num)) (imul_nx (-51525021/10000000000) (51525021/10000000000) pt256.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-364139851/1250000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-718282857/2500000000) := imul_px (-364139851/1250000000) (-718282857/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (243886833/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1263059751/10000000000) := imul_nn (243886833/2000000000) (1263059751/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (518178643/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (87552317/625000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (6214553909/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (3928206879/1250000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2505679/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (745473/262144) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (748543/262144) := imul_nn (745473/262144) (748543/262144) hT hL11 (by norm_num)
  have hd11 := dtrig _ (1459/512) (1535/262144) (by norm_num) hx11
  have hc11 : (-9593604039/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4779864573/5000000000) := cos_encl2 _ (1459/512) (isub (-9593604039/10000000000) (-4779864573/5000000000) (imul_py (-2394187171/2500000000) (-9576584501/10000000000) pt257.1 hd11.1 (by norm_num)) (imul_px (-3371071/2000000000) (3371071/2000000000) pt257.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (2822394681/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2934598491/10000000000) := sin_encl2 _ (1459/512) (iadd (2822394681/10000000000) (2934598491/10000000000) (imul_nn (2878471911/10000000000) (2878521261/10000000000) pt257.2 hd11.1 (by norm_num)) (imul_nx (-5607723/1000000000) (5607723/1000000000) pt257.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2892581623/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-178468321/625000000) := imul_px (-2892581623/10000000000) (-178468321/625000000) hp11 hc11 (by norm_num)
  have hi11 : (843049893/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (176963019/2000000000) := imul_nn (843049893/10000000000) (176963019/2000000000) hp11 hs11 (by norm_num)
  have hS11 : (-1856224337/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (-22729001/156250000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (15957909719/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (32310470127/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4796379/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (3089819/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (3102309/1048576) := imul_nn (3089819/1048576) (3102309/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (6047/2048) (6245/1048576) (by norm_num) hx12
  have hc12 : (-9833195603/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9810647819/10000000000) := cos_encl2 _ (6047/2048) (isub (-9833195603/10000000000) (-9810647819/10000000000) (imul_py (-9822008809/10000000000) (-9821834613/10000000000) pt258.1 hd12.1 (by norm_num)) (imul_px (-5593397/5000000000) (5593397/5000000000) pt258.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (363960989/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1936832059/10000000000) := sin_encl2 _ (6047/2048) (iadd (363960989/2000000000) (1936832059/10000000000) (imul_nn (375660369/2000000000) (1878335159/10000000000) pt258.2 hd12.1 (by norm_num)) (imul_nx (-584969/100000000) (584969/100000000) pt258.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-709650193/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2804731439/10000000000) := imul_px (-709650193/2500000000) (-2804731439/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (104051521/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (69889449/1250000000) := imul_nn (104051521/2000000000) (69889449/1250000000) hp12 hs12 (by norm_num)
  have hS12 : (-4694825109/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-4259387503/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (32436077043/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (32869585719/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4606771/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (3189569/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3202239/1048576) := imul_nn (3189569/1048576) (3202239/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (3121/1024) (6335/1048576) (by norm_num) hx13
  have hc13 : (-2490437577/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4975129201/5000000000) := cos_encl2 _ (3121/1024) (isub (-2490437577/2500000000) (-4975129201/5000000000) (imul_py (-1991219041/2000000000) (-1991182701/2000000000) pt259.1 hd13.1 (by norm_num)) (imul_px (-5655103/10000000000) (5655103/10000000000) pt259.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (175174303/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (996188631/10000000000) := sin_encl2 _ (3121/1024) (iadd (175174303/2000000000) (996188631/10000000000) (imul_nn (936021531/10000000000) (187207723/2000000000) pt259.2 hd13.1 (by norm_num)) (imul_nx (-234961/39062500) (234961/39062500) pt259.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-690723477/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-683047799/2500000000) := imul_px (-690723477/2500000000) (-683047799/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (48100227/2000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (276293163/10000000000) := imul_nn (48100227/2000000000) (276293163/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-7457719017/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-6991578699/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (16338289089/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (16572939441/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4437911/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14 : (410171/131072) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (411845/131072) := imul_nn (410171/131072) (411845/131072) hT hL14 (by norm_num)
  have hd14 := dtrig _ (3211/1024) (837/131072) (by norm_num) hx14
  have hc14 : (-10000202459/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9999251373/10000000000) := cos_encl2 _ (3211/1024) (isub (-10000202459/10000000000) (-9999251373/10000000000) (imul_py (-9999828861/10000000000) (-9999624971/10000000000) pt260.1 hd14.1 (by norm_num)) (imul_px (-186799/5000000000) (186799/5000000000) pt260.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (-2676903/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (30590317/2500000000) := sin_encl2 _ (3211/1024) (iadd (-2676903/5000000000) (30590317/2500000000) (imul_nn (29251567/5000000000) (7313041/1250000000) pt260.2 hd14.1 (by norm_num)) (imul_nx (-3192847/500000000) (3192847/500000000) pt260.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-2672667969/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-132250153/500000000) := imul_px (-2672667969/10000000000) (-132250153/500000000) hp14 hc14 (by norm_num)
  have hi14 : (-715433/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (32702443/10000000000) := imul_px (-715433/5000000000) (32702443/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-5065193493/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-9636581759/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (2042196707/625000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (1327143253/400000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (2143137/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4331861/16777216) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15 : (3367265/1048576) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (3380895/1048576) := imul_nn (3367265/1048576) (3380895/1048576) hT hL15 (by norm_num)
  have hd15 := dtrig _ (3295/1024) (6815/1048576) (by norm_num) hx15
  have hc15 : (-1995188579/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-311432483/312500000) := cos_encl2 _ (3295/1024) (isub (-1995188579/2000000000) (-311432483/312500000) (imul_py (-1246374559/1250000000) (-9970785879/10000000000) pt261.1 hd15.1 (by norm_num)) (imul_nx (-4946423/10000000000) (4946423/10000000000) pt261.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (-206468899/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-348125357/5000000000) := sin_encl2 _ (3295/1024) (iadd (-206468899/2500000000) (-348125357/5000000000) (imul_py (-761071193/10000000000) (-761055117/10000000000) pt261.2 hd15.1 (by norm_num)) (imul_nx (-64804403/10000000000) (64804403/10000000000) pt261.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-64394471/250000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-2546090993/10000000000) := imul_px (-64394471/250000000) (-2546090993/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-213240283/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-44469853/2500000000) := imul_px (-213240283/10000000000) (-44469853/2500000000) hp15 hs15 (by norm_num)
  have hS15 : (-6353082913/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-761417047/625000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (32461907029/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (33000701913/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4149121/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2097153/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16 : (3447459/1048576) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3461469/1048576) := imul_nn (3447459/1048576) (3461469/1048576) hT hL16 (by norm_num)
  have hd16 := dtrig _ (6747/2048) (7005/1048576) (by norm_num) hx16
  have hc16 : (-9893596251/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-2468258519/2500000000) := cos_encl2 _ (6747/2048) (isub (-9893596251/10000000000) (-2468258519/2500000000) (imul_py (-2470856359/2500000000) (-9883204891/10000000000) pt262.1 hd16.1 (by norm_num)) (imul_nx (-2034163/2000000000) (2034163/2000000000) pt262.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-1588491763/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-728202783/5000000000) := sin_encl2 _ (6747/2048) (iadd (-1588491763/10000000000) (-728202783/5000000000) (imul_py (-380616413/2500000000) (-1522431677/10000000000) pt262.2 hd16.1 (by norm_num)) (imul_nx (-66026111/10000000000) (66026111/10000000000) pt262.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-2473400243/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-1220834643/5000000000) := imul_px (-2473400243/10000000000) (-1220834643/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (-397123131/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-360179121/10000000000) := imul_px (-397123131/10000000000) (-360179121/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (-15179566069/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-7312171019/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (16032391949/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (4080065349/1250000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (4024285/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (4069075/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17 : (3523229/1048576) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (3537251/1048576) := imul_nn (3523229/1048576) (3537251/1048576) hT hL17 (by norm_num)
  have hd17 := dtrig _ (6895/2048) (7011/1048576) (by norm_num) hx17
  have hc17 : (-9762627569/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-4866280533/5000000000) := cos_encl2 _ (6895/2048) (isub (-9762627569/10000000000) (-4866280533/5000000000) (imul_py (-4873851631/5000000000) (-9747485373/10000000000) pt263.1 hd17.1 (by norm_num)) (imul_nx (-14924307/10000000000) (14924307/10000000000) pt263.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-1148638799/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-2166877307/10000000000) := sin_encl2 _ (6895/2048) (iadd (-1148638799/5000000000) (-2166877307/10000000000) (imul_py (-174383/781250) (-446410501/2000000000) pt263.2 hd17.1 (by norm_num)) (imul_nx (-32587599/5000000000) (32587599/5000000000) pt263.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-473557279/2000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-1867609/8000000) := imul_px (-473557279/2000000000) (-1867609/8000000) hp17 hc17 (by norm_num)
  have hi17 : (-557171991/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-12994009/250000000) := imul_px (-557171991/10000000000) (-12994009/250000000) hp17 hs17 (by norm_num)
  have hS17 : (-1096709529/625000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-2119856661/1250000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (31507611907/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (501886913/156250000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3910029/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1977215/8388608) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18 : (898575/262144) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (902129/262144) := imul_nn (898575/262144) (902129/262144) hT hL18 (by norm_num)
  have hd18 := dtrig _ (3517/1024) (1777/262144) (by norm_num) hx18
  have hc18 : (-959345883/1000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-4777042207/5000000000) := cos_encl2 _ (3517/1024) (isub (-959345883/1000000000) (-4777042207/5000000000) (imul_py (-1914776321/2000000000) (-9573661639/10000000000) pt264.1 hd18.1 (by norm_num)) (imul_nx (-783089/400000000) (783089/400000000) pt264.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-1476470701/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-176442361/625000000) := sin_encl2 _ (3517/1024) (iadd (-1476470701/5000000000) (-176442361/625000000) (imul_py (-2888042767/10000000000) (-2887976411/10000000000) pt264.2 hd18.1 (by norm_num)) (imul_nx (-12979727/2000000000) (12979727/2000000000) pt264.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-2261201227/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1113317821/5000000000) := imul_px (-2261201227/10000000000) (-1113317821/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (-696015363/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-328967451/5000000000) := imul_px (-696015363/10000000000) (-328967451/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (-19808553691/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-1918548893/1000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (120357799/39062500) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (3146282753/1000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3804939/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (15035/65536) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19 : (457693/131072) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (459555/131072) := imul_nn (457693/131072) (459555/131072) hT hL19 (by norm_num)
  have hd19 := dtrig _ (3583/1024) (931/131072) (by norm_num) hx19
  have hc19 : (-9392839071/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-467145033/500000000) := cos_encl2 _ (3583/1024) (isub (-9392839071/10000000000) (-467145033/500000000) (imul_py (-374719521/400000000) (-4683875853/5000000000) pt265.1 hd19.1 (by norm_num)) (imul_nx (-12425523/5000000000) (12425523/5000000000) pt265.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-142609041/400000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-3432056757/10000000000) := sin_encl2 _ (3583/1024) (iadd (-142609041/400000000) (-3432056757/10000000000) (imul_py (-3498685521/10000000000) (-3498597261/10000000000) pt265.2 hd19.1 (by norm_num)) (imul_nx (-8317563/1250000000) (8317563/1250000000) pt265.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-2154866569/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-529723869/2500000000) := imul_px (-2154866569/10000000000) (-529723869/2500000000) hp19 hc19 (by norm_num)
  have hi19 : (-163583903/2000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-97295393/1250000000) := imul_px (-163583903/2000000000) (-97295393/1250000000) hp19 hs19 (by norm_num)
  have hS19 : (-1098171013/500000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-10652192203/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (29993677029/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (15342232193/5000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3707853/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1875751/8388608) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20 : (3724905/1048576) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (3740055/1048576) := imul_nn (3724905/1048576) (3740055/1048576) hT hL20 (by norm_num)
  have hd20 := dtrig _ (3645/1024) (7575/1048576) (by norm_num) hx20
  have hc20 : (-573027533/625000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-9109555063/10000000000) := cos_encl2 _ (3645/1024) (isub (-573027533/625000000) (-9109555063/10000000000) (imul_py (-9139117033/10000000000) (-4569439279/5000000000) pt266.1 hd20.1 (by norm_num)) (imul_nx (-5864699/2000000000) (5864699/2000000000) pt266.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-1031288043/2500000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-3993002773/10000000000) := sin_encl2 _ (3645/1024) (iadd (-1031288043/2500000000) (-3993002773/10000000000) (imul_py (-63423913/156250000) (-4059024513/10000000000) pt266.2 hd20.1 (by norm_num)) (imul_nx (-3301087/500000000) (3301087/500000000) pt266.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-2050126969/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-2013259593/10000000000) := imul_px (-2050126969/10000000000) (-2013259593/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-7206349/78125000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-882474619/10000000000) := imul_px (-7206349/78125000) (-882474619/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-24013547229/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-23317643999/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (29071264357/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (29801989767/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (904451/4194304) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3661091/16777216) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21 : (3785849/1048576) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (3800967/1048576) := imul_nn (3785849/1048576) (3800967/1048576) hT hL21 (by norm_num)
  have hd21 := dtrig _ (7409/2048) (7559/1048576) (by norm_num) hx21
  have hc21 : (-1115125823/1250000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-8854699357/10000000000) := cos_encl2 _ (7409/2048) (isub (-1115125823/1250000000) (-8854699357/10000000000) (imul_py (-4443984221/5000000000) (-8887737499/10000000000) pt267.1 hd21.1 (by norm_num)) (imul_nx (-16519071/5000000000) (16519071/5000000000) pt267.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-929417153/2000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-1129705769/2500000000) := sin_encl2 _ (7409/2048) (iadd (-929417153/2000000000) (-1129705769/2500000000) (imul_py (-4583013963/10000000000) (-2291447439/5000000000) pt267.2 hd21.1 (by norm_num)) (imul_nx (-32035901/5000000000) (32035901/5000000000) pt267.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-194672447/1000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-1909408971/10000000000) := imul_px (-194672447/1000000000) (-1909408971/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-202815579/2000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-974429619/10000000000) := imul_px (-202815579/2000000000) (-974429619/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-25960271699/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-2522705297/1000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (14028593231/5000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (7206890037/2500000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3533983/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3576917/16777216) := rpow_mid 22 (by norm_num) rp61 rp62 h1 h2
  have hx22 : (1921741/524288) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (1929523/524288) := imul_nn (1921741/524288) (1929523/524288) hT hL22 (by norm_num)
  have hd22 := dtrig _ (3761/1024) (3891/524288) (by norm_num) hx22
  have hc22 : (-8659298373/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-4291931761/5000000000) := cos_encl2 _ (3761/1024) (isub (-8659298373/10000000000) (-4291931761/5000000000) (imul_py (-4310849833/5000000000) (-8621462229/10000000000) pt268.1 hd22.1 (by norm_num)) (imul_nx (-37598707/10000000000) (37598707/10000000000) pt268.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-160318039/312500000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-5002065949/10000000000) := sin_encl2 _ (3761/1024) (iadd (-160318039/312500000) (-5002065949/10000000000) (imul_py (-5066191359/10000000000) (-2533025919/5000000000) pt268.2 hd22.1 (by norm_num)) (imul_nx (-63985889/10000000000) (63985889/10000000000) pt268.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-1846169923/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-904060237/5000000000) := imul_px (-1846169923/10000000000) (-904060237/5000000000) hp22 hc22 (by norm_num)
  have hi22 : (-1093758239/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-526822091/5000000000) := imul_px (-1093758239/10000000000) (-526822091/5000000000) hp22 hs22 (by norm_num)
  have hS22 : (-13903220811/5000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-6758793361/2500000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (26963428223/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (13886957983/5000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3455703/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1749147/8388608) := rpow_mid 23 (by norm_num) rp64 rp65 h1 h2
  have hx23 : (1949565/524288) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (1957507/524288) := imul_nn (1949565/524288) (1957507/524288) hT hL23 (by norm_num)
  have hd23 := dtrig _ (7631/2048) (3971/524288) (by norm_num) hx23
  have hc23 : (-4190886911/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-1037244003/1250000000) := cos_encl2 _ (7631/2048) (isub (-4190886911/5000000000) (-1037244003/1250000000) (imul_py (-8339982533/10000000000) (-8339743313/10000000000) pt269.1 hd23.1 (by norm_num)) (imul_nx (-41791289/10000000000) (41791289/10000000000) pt269.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-1116167707/2000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-2727172427/5000000000) := sin_encl2 _ (7631/2048) (iadd (-1116167707/2000000000) (-2727172427/5000000000) (imul_py (-1379417707/2500000000) (-5517512561/10000000000) pt269.2 hd23.1 (by norm_num)) (imul_nx (-63167707/10000000000) (63167707/10000000000) pt269.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-69908879/400000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-1709178549/10000000000) := imul_px (-69908879/400000000) (-1709178549/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-232737231/2000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-1123463861/10000000000) := imul_px (-232737231/2000000000) (-1123463861/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (-29554163597/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-28744351993/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (6449935517/2500000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (5330090421/2000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3382381/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (3424637/16777216) := rpow_mid 24 (by norm_num) rp67 rp68 h1 h2
  have hx24 : (987985/262144) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (991919/262144) := imul_nn (987985/262144) (991919/262144) hT hL24 (by norm_num)
  have hd24 := dtrig _ (3867/1024) (1967/262144) (by norm_num) hx24
  have hc24 : (-4048274843/5000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (-4003665993/5000000000) := cos_encl2 _ (3867/1024) (isub (-4048274843/5000000000) (-4003665993/5000000000) (imul_py (-322082167/400000000) (-8051827497/10000000000) pt270.1 hd24.1 (by norm_num)) (imul_nx (-44495511/10000000000) (44495511/10000000000) pt270.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24 : (-5849979/9765625) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (-2934687113/5000000000) := sin_encl2 _ (3867/1024) (iadd (-5849979/9765625) (-2934687113/5000000000) (imul_py (-592995983/1000000000) (-1482448223/2500000000) pt270.2 hd24.1 (by norm_num)) (imul_nx (-30209333/5000000000) (30209333/5000000000) pt270.1 hd24.2 (by norm_num)) (by norm_num))
  have hr24 : (-165270231/1000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (-1614323113/10000000000) := imul_px (-165270231/1000000000) (-1614323113/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (-1222781649/10000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (-591649409/5000000000) := imul_px (-1222781649/10000000000) (-591649409/5000000000) hp24 hs24 (by norm_num)
  have hS24 : (-31206865907/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (-15179337553/5000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (24576960419/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (25467153287/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (1656757/8388608) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (1677723/8388608) := rpow_mid 25 (by norm_num) rp70 rp71 h1 h2
  have hx25 : (4002351/1048576) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (4018641/1048576) := imul_nn (4002351/1048576) (4018641/1048576) hT hL25 (by norm_num)
  have hd25 := dtrig _ (7833/2048) (8145/1048576) (by norm_num) hx25
  have hc25 : (-7805137003/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (-3853421023/5000000000) := cos_encl2 _ (7833/2048) (isub (-7805137003/10000000000) (-3853421023/5000000000) (imul_py (-193902663/250000000) (-7755872529/10000000000) pt271.1 hd25.1 (by norm_num)) (imul_nx (-49030483/10000000000) (49030483/10000000000) pt271.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25 : (-6372363191/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (-6251678897/10000000000) := sin_encl2 _ (7833/2048) (iadd (-6372363191/10000000000) (-6251678897/10000000000) (imul_py (-3156058129/5000000000) (-631192583/1000000000) pt271.2 hd25.1 (by norm_num)) (imul_nx (-60246933/10000000000) (60246933/10000000000) pt271.1 hd25.2 (by norm_num)) (by norm_num))
  have hr25 : (-48782147/312500000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (-1522107661/10000000000) := imul_px (-48782147/312500000) (-1522107661/10000000000) hp25 hc25 (by norm_num)
  have hi25 : (-637236851/5000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (-1234711739/10000000000) := imul_px (-637236851/5000000000) (-1234711739/10000000000) hp25 hs25 (by norm_num)
  have hS25 : (-32767894611/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (-31880782767/10000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (23302486717/10000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (6058110387/2500000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (1624335/8388608) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (3290285/16777216) := rpow_mid 26 (by norm_num) rp73 rp74 h1 h2
  have hx26 : (4051591/1048576) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (4067705/1048576) := imul_nn (4051591/1048576) (4067705/1048576) hT hL26 (by norm_num)
  have hd26 := dtrig _ (7929/2048) (8057/1048576) (by norm_num) hx26
  have hc26 : (-60024439/80000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-1850088717/2500000000) := cos_encl2 _ (7929/2048) (isub (-60024439/80000000) (-1850088717/2500000000) (imul_py (-7451814861/10000000000) (-3725797441/5000000000) pt272.1 hd26.1 (by norm_num)) (imul_nx (-25620007/5000000000) (25620007/5000000000) pt272.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26 : (-1681468777/2500000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (-6611162423/10000000000) := sin_encl2 _ (7929/2048) (iadd (-1681468777/2500000000) (-6611162423/10000000000) (imul_py (-1333723439/2000000000) (-416776271/625000000) pt272.2 hd26.1 (by norm_num)) (imul_nx (-57257913/10000000000) (57257913/10000000000) pt272.1 hd26.2 (by norm_num)) (by norm_num))
  have hr26 : (-735735563/5000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-1432973793/10000000000) := imul_px (-735735563/5000000000) (-1432973793/10000000000) hp26 hc26 (by norm_num)
  have hi26 : (-131905353/1000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (-256031573/2000000000) := imul_px (-131905353/1000000000) (-256031573/2000000000) hp26 hs26 (by norm_num)
  have hS26 : (-34239365737/10000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (-416421957/125000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (21983433187/10000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (22952283683/10000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (199217/1048576) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (3228779/16777216) := rpow_mid 27 (by norm_num) rp76 rp77 h1 h2
  have hx27 : (4098523/1048576) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (4114981/1048576) := imul_nn (4098523/1048576) (4114981/1048576) hT hL27 (by norm_num)
  have hd27 := dtrig _ (8021/2048) (8229/1048576) (by norm_num) hx27
  have hc27 : (-899967317/1250000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-7089704029/10000000000) := cos_encl2 _ (8021/2048) (isub (-899967317/1250000000) (-7089704029/10000000000) (imul_py (-1786207823/2500000000) (-7144611273/10000000000) pt273.1 hd27.1 (by norm_num)) (imul_nx (-13726811/2500000000) (13726811/2500000000) pt273.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27 : (-1763149451/2500000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (-3470120069/5000000000) := sin_encl2 _ (8021/2048) (iadd (-1763149451/2500000000) (-3470120069/5000000000) (imul_py (-6996526697/10000000000) (-1399262249/2000000000) pt273.2 hd27.1 (by norm_num)) (imul_nx (-56071107/10000000000) (56071107/10000000000) pt273.1 hd27.2 (by norm_num)) (by norm_num))
  have hr27 : (-173198913/1250000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-269391931/2000000000) := imul_px (-173198913/1250000000) (-269391931/2000000000) hp27 hc27 (by norm_num)
  have hi27 : (-1357274037/10000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (-1318563289/10000000000) := imul_px (-1357274037/10000000000) (-1318563289/10000000000) hp27 hs27 (by norm_num)
  have hS27 : (-35624957041/10000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (-6932143243/2000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (412523183/200000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (10816860197/5000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (3129591/16777216) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (1585299/8388608) := rpow_mid 28 (by norm_num) rp79 rp80 h1 h2
  have hx28 : (4143489/1048576) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (4160127/1048576) := imul_nn (4143489/1048576) (4160127/1048576) hT hL28 (by norm_num)
  have hd28 := dtrig _ (8109/2048) (8319/1048576) (by norm_num) hx28
  have hc28 : (-1723897109/2500000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-3389795189/5000000000) := cos_encl2 _ (8109/2048) (isub (-1723897109/2500000000) (-3389795189/5000000000) (imul_py (-6837697003/10000000000) (-6837481811/10000000000) pt274.1 hd28.1 (by norm_num)) (imul_nx (-57891433/10000000000) (57891433/10000000000) pt274.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28 : (-3675613237/5000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (-3621250747/5000000000) := sin_encl2 _ (8109/2048) (iadd (-3675613237/5000000000) (-3621250747/5000000000) (imul_py (-7296978807/10000000000) (-7296749161/10000000000) pt274.2 hd28.1 (by norm_num)) (imul_nx (-54247667/10000000000) (54247667/10000000000) pt274.1 hd28.2 (by norm_num)) (by norm_num))
  have hr28 : (-1303144629/10000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-1264652313/10000000000) := imul_px (-1303144629/10000000000) (-1264652313/10000000000) hp28 hc28 (by norm_num)
  have hi28 : (-173656523/1250000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (-1351002901/10000000000) := imul_px (-173656523/1250000000) (-1351002901/10000000000) hp28 hs28 (by norm_num)
  have hS28 : (-3692810167/1000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (-2245335533/625000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (9618453483/5000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (20282717493/10000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (1537369/8388608) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (3115453/16777216) := rpow_mid 29 (by norm_num) rp82 rp83 h1 h2
  have hx29 : (4187385/1048576) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (4204295/1048576) := imul_nn (4187385/1048576) (4204295/1048576) hT hL29 (by norm_num)
  have hd29 := dtrig _ (8195/2048) (8455/1048576) (by norm_num) hx29
  have hc29 : (-1317288749/2000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-404001911/625000000) := cos_encl2 _ (8195/2048) (isub (-1317288749/2000000000) (-404001911/625000000) (imul_py (-3262671613/5000000000) (-1305026219/2000000000) pt275.1 hd29.1 (by norm_num)) (imul_nx (-61100519/10000000000) (61100519/10000000000) pt275.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29 : (-1526041519/2000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (-7524729443/10000000000) := sin_encl2 _ (8195/2048) (iadd (-1526041519/2000000000) (-7524729443/10000000000) (imul_py (-947198961/1250000000) (-151546907/200000000) pt275.2 hd29.1 (by norm_num)) (imul_nx (-52615907/10000000000) (52615907/10000000000) pt275.1 hd29.2 (by norm_num)) (by norm_num))
  have hr29 : (-1223072763/10000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-592327131/5000000000) := imul_px (-1223072763/10000000000) (-592327131/5000000000) hp29 hc29 (by norm_num)
  have hi29 : (-1416894981/10000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (-1379047129/10000000000) := imul_px (-1416894981/10000000000) (-1379047129/10000000000) hp29 hs29 (by norm_num)
  have hS29 : (-38151174433/10000000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (-3711002279/1000000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (3564002397/2000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (4725917591/2500000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (3022657/16777216) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (3063089/16777216) := rpow_mid 30 (by norm_num) rp85 rp86 h1 h2
  have hx30 : (2114693/524288) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (2123131/524288) := imul_nn (2114693/524288) (2123131/524288) hT hL30 (by norm_num)
  have hd30 := dtrig _ (8277/2048) (4219/524288) (by norm_num) hx30
  have hc30 : (-1569956383/2500000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-6153562861/10000000000) := cos_encl2 _ (8277/2048) (isub (-1569956383/2500000000) (-6153562861/10000000000) (imul_py (-6216794841/10000000000) (-388537097/625000000) pt276.1 hd30.1 (by norm_num)) (imul_nx (-63030691/10000000000) (63030691/10000000000) pt276.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30 : (-3941372299/5000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-7782436601/10000000000) := sin_encl2 _ (8277/2048) (iadd (-3941372299/5000000000) (-7782436601/10000000000) (imul_py (-1958179351/2500000000) (-1566492759/2000000000) pt276.2 hd30.1 (by norm_num)) (imul_nx (-25013597/5000000000) (25013597/5000000000) pt276.1 hd30.2 (by norm_num)) (by norm_num))
  have hr30 : (-1146534951/10000000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-55432647/500000000) := imul_px (-1146534951/10000000000) (-55432647/500000000) hp30 hc30 (by norm_num)
  have hi30 : (-359796707/2500000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-280423599/2000000000) := imul_px (-359796707/2500000000) (-280423599/2000000000) hp30 hs30 (by norm_num)
  have hS30 : (-4912213673/1250000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-3821867573/1000000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (16380825157/10000000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (17501552369/10000000000) := SI_step 29 hI29 hi30 (by norm_num)
  have hL31 := logb31
  have hp31 : (743281/4194304) ≤ (((31:ℕ)):ℝ)^(-σ) ∧ (((31:ℕ)):ℝ)^(-σ) ≤ (3013279/16777216) := rpow_mid 31 (by norm_num) rp88 rp89 h1 h2
  have hx31 : (4270319/1048576) ≤ t * Real.log (((31:ℕ)):ℝ) ∧ t * Real.log (((31:ℕ)):ℝ) ≤ (4287249/1048576) := imul_nn (4270319/1048576) (4287249/1048576) hT hL31 (by norm_num)
  have hd31 := dtrig _ (8357/2048) (8465/1048576) (by norm_num) hx31
  have hc31 : (-597130877/1000000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ≤ (-5840828147/10000000000) := cos_encl2 _ (8357/2048) (isub (-597130877/1000000000) (-5840828147/10000000000) (imul_py (-5906164687/10000000000) (-590597223/1000000000) pt277.1 hd31.1 (by norm_num)) (imul_nx (-65144083/10000000000) (65144083/10000000000) pt277.2 hd31.2 (by norm_num)) (by norm_num))
  have hs31 : (-8117203669/10000000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ≤ (-4010790759/5000000000) := sin_encl2 _ (8357/2048) (iadd (-8117203669/10000000000) (-4010790759/5000000000) (imul_py (-8069524069/10000000000) (-4034630559/5000000000) pt277.2 hd31.1 (by norm_num)) (imul_nx (-119199/25000000) (119199/25000000) pt277.1 hd31.2 (by norm_num)) (by norm_num))
  have hr31 : (-536239723/5000000000) ≤ rr 31 σ t ∧ rr 31 σ t ≤ (-258766209/2500000000) := imul_px (-536239723/5000000000) (-258766209/2500000000) hp31 hc31 (by norm_num)
  have hi31 : (-145789381/1000000000) ≤ ii 31 σ t ∧ ii 31 σ t ≤ (-1421520503/10000000000) := imul_px (-145789381/1000000000) (-1421520503/10000000000) hp31 hs31 (by norm_num)
  have hS31 : (-4037018883/1000000000) ≤ SR 31 σ t ∧ SR 31 σ t ≤ (-19626870283/5000000000) := SR_step 30 hS30 hr31 (by norm_num)
  have hI31 : (14922931347/10000000000) ≤ SI 31 σ t ∧ SI 31 σ t ≤ (8040015933/5000000000) := SI_step 30 hI30 hi31 (by norm_num)
  have hL32 := logb32
  have hp32 : (2925937/16777216) ≤ (((32:ℕ)):ℝ)^(-σ) ∧ (((32:ℕ)):ℝ)^(-σ) ≤ (2965823/16777216) := rpow_mid 32 (by norm_num) rp91 rp92 h1 h2
  have hx32 : (1077395/262144) ≤ t * Real.log (((32:ℕ)):ℝ) ∧ t * Real.log (((32:ℕ)):ℝ) ≤ (1081709/262144) := imul_nn (1077395/262144) (1081709/262144) hT hL32 (by norm_num)
  have hd32 := dtrig _ (4217/1024) (2157/262144) (by norm_num) hx32
  have hc32 : (-5666845319/10000000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ≤ (-1106059843/2000000000) := cos_encl2 _ (4217/1024) (isub (-5666845319/10000000000) (-1106059843/2000000000) (imul_py (-699833379/1250000000) (-2799238751/5000000000) pt278.1 hd32.1 (by norm_num)) (imul_nx (-68178287/10000000000) (68178287/10000000000) pt278.2 hd32.2 (by norm_num)) (by norm_num))
  have hs32 : (-2082973607/2500000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ≤ (-8239478883/10000000000) := sin_encl2 _ (4217/1024) (iadd (-2082973607/2500000000) (-8239478883/10000000000) (imul_py (-1035728363/1250000000) (-8285546407/10000000000) pt278.2 hd32.1 (by norm_num)) (imul_nx (-11516881/2500000000) (11516881/2500000000) pt278.1 hd32.2 (by norm_num)) (by norm_num))
  have hr32 : (-250441733/2500000000) ≤ rr 32 σ t ∧ rr 32 σ t ≤ (-964481061/10000000000) := imul_px (-250441733/2500000000) (-964481061/10000000000) hp32 hc32 (by norm_num)
  have hi32 : (-294577171/2000000000) ≤ ii 32 σ t ∧ ii 32 σ t ≤ (-718480233/5000000000) := imul_px (-294577171/2000000000) (-718480233/5000000000) hp32 hs32 (by norm_num)
  have hS32 : (-20685977881/5000000000) ≤ SR 32 σ t ∧ SR 32 σ t ≤ (-40218221627/10000000000) := SR_step 31 hS31 hr32 (by norm_num)
  have hI32 : (3362511373/2500000000) ≤ SI 32 σ t ∧ SI 32 σ t ≤ (73215357/50000000) := SI_step 31 hI31 hi32 (by norm_num)
  have hL33 := logb33
  have hp33 : (1440459/8388608) ≤ (((33:ℕ)):ℝ)^(-σ) ∧ (((33:ℕ)):ℝ)^(-σ) ≤ (2920541/16777216) := rpow_mid 33 (by norm_num) rp94 rp95 h1 h2
  have hx33 : (4347963/1048576) ≤ t * Real.log (((33:ℕ)):ℝ) ∧ t * Real.log (((33:ℕ)):ℝ) ≤ (4365253/1048576) := imul_nn (4347963/1048576) (4365253/1048576) hT hL33 (by norm_num)
  have hd33 := dtrig _ (8509/2048) (8645/1048576) (by norm_num) hx33
  have hc33 : (-1072300367/2000000000) ≤ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ≤ (-5221408379/10000000000) := cos_encl2 _ (8509/2048) (isub (-1072300367/2000000000) (-5221408379/10000000000) (imul_py (-5291545027/10000000000) (-5291365187/10000000000) pt279.1 hd33.1 (by norm_num)) (imul_nx (-8744601/1250000000) (8744601/1250000000) pt279.2 hd33.2 (by norm_num)) (by norm_num))
  have hs33 : (-8528881151/10000000000) ≤ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ≤ (-844134033/1000000000) := sin_encl2 _ (8509/2048) (iadd (-8528881151/10000000000) (-844134033/1000000000) (imul_py (-8485254931/10000000000) (-169699331/200000000) pt279.2 hd33.1 (by norm_num)) (imul_nx (-2181311/500000000) (2181311/500000000) pt279.1 hd33.2 (by norm_num)) (by norm_num))
  have hr33 : (-233329623/2500000000) ≤ rr 33 σ t ∧ rr 33 σ t ≤ (-224149963/2500000000) := imul_px (-233329623/2500000000) (-224149963/2500000000) hp33 hc33 (by norm_num)
  have hi33 : (-1484688943/10000000000) ≤ ii 33 σ t ∧ ii 33 σ t ≤ (-1449513989/10000000000) := imul_px (-1484688943/10000000000) (-1449513989/10000000000) hp33 hs33 (by norm_num)
  have hS33 : (-21152637127/5000000000) ≤ SR 33 σ t ∧ SR 33 σ t ≤ (-41114821479/10000000000) := SR_step 32 hS32 hr33 (by norm_num)
  have hI33 : (11965356549/10000000000) ≤ SI 33 σ t ∧ SI 33 σ t ≤ (13193557411/10000000000) := SI_step 32 hI32 hi33 (by norm_num)
  have hL34 := logb34
  have hp34 : (177369/1048576) ≤ (((34:ℕ)):ℝ)^(-σ) ∧ (((34:ℕ)):ℝ)^(-σ) ≤ (2877271/16777216) := rpow_mid 34 (by norm_num) rp97 rp98 h1 h2
  have hx34 : (2192595/524288) ≤ t * Real.log (((34:ℕ)):ℝ) ∧ t * Real.log (((34:ℕ)):ℝ) ≤ (2201389/524288) := imul_nn (2192595/524288) (2201389/524288) hT hL34 (by norm_num)
  have hd34 := dtrig _ (4291/1024) (4397/524288) (by norm_num) hx34
  have hc34 : (-5058493791/10000000000) ≤ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ≤ (-4912920769/10000000000) := cos_encl2 _ (4291/1024) (isub (-5058493791/10000000000) (-4912920769/10000000000) (imul_py (-99715899/200000000) (-498561961/1000000000) pt280.1 hd34.1 (by norm_num)) (imul_nx (-72698841/10000000000) (72698841/10000000000) pt280.2 hd34.2 (by norm_num)) (by norm_num))
  have hs34 : (-8710253737/10000000000) ≤ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ≤ (-8626321031/10000000000) := sin_encl2 _ (4291/1024) (iadd (-8710253737/10000000000) (-8626321031/10000000000) (imul_py (-8668439809/10000000000) (-8668134959/10000000000) pt280.2 hd34.1 (by norm_num)) (imul_nx (-5226741/1250000000) (5226741/1250000000) pt280.1 hd34.2 (by norm_num)) (by norm_num))
  have hr34 : (-86752519/1000000000) ≤ rr 34 σ t ∧ rr 34 σ t ≤ (-16620633/200000000) := imul_px (-86752519/1000000000) (-16620633/200000000) hp34 hc34 (by norm_num)
  have hi34 : (-1493797331/10000000000) ≤ ii 34 σ t ∧ ii 34 σ t ≤ (-45598803/312500000) := imul_px (-1493797331/10000000000) (-45598803/312500000) hp34 hs34 (by norm_num)
  have hS34 : (-10793199861/2500000000) ≤ SR 34 σ t ∧ SR 34 σ t ≤ (-41945853129/10000000000) := SR_step 33 hS33 hr34 (by norm_num)
  have hI34 : (5235779609/5000000000) ≤ SI 34 σ t ∧ SI 34 σ t ≤ (2346879143/2000000000) := SI_step 33 hI33 hi34 (by norm_num)
  have hL35 := logb35
  have hp35 : (174797/1048576) ≤ (((35:ℕ)):ℝ)^(-σ) ∧ (((35:ℕ)):ℝ)^(-σ) ≤ (1417935/8388608) := rpow_mid 35 (by norm_num) rp100 rp101 h1 h2
  have hx35 : (4420935/1048576) ≤ t * Real.log (((35:ℕ)):ℝ) ∧ t * Real.log (((35:ℕ)):ℝ) ≤ (4438713/1048576) := imul_nn (4420935/1048576) (4438713/1048576) hT hL35 (by norm_num)
  have hd35 := dtrig _ (2163/512) (8889/1048576) (by norm_num) hx35
  have hc35 : (-952308329/2000000000) ≤ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ≤ (-4611602007/10000000000) := cos_encl2 _ (2163/512) (isub (-952308329/2000000000) (-4611602007/10000000000) (imul_py (-2343328013/5000000000) (-2343243813/5000000000) pt281.1 hd35.1 (by norm_num)) (imul_nx (-74885619/10000000000) (74885619/10000000000) pt281.2 hd35.2 (by norm_num)) (by norm_num))
  have hs35 : (-8873486353/10000000000) ≤ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ≤ (-1758741879/2000000000) := sin_encl2 _ (2163/512) (iadd (-8873486353/10000000000) (-1758741879/2000000000) (imul_py (-441687829/500000000) (-138022487/156250000) pt281.2 hd35.1 (by norm_num)) (imul_nx (-39729773/10000000000) (39729773/10000000000) pt281.1 hd35.2 (by norm_num)) (by norm_num))
  have hr35 : (-40242413/500000000) ≤ rr 35 σ t ∧ rr 35 σ t ≤ (-768751331/10000000000) := imul_px (-40242413/500000000) (-768751331/10000000000) hp35 hc35 (by norm_num)
  have hi35 : (-299978897/2000000000) ≤ ii 35 σ t ∧ ii 35 σ t ≤ (-1465906163/10000000000) := imul_px (-299978897/2000000000) (-1465906163/10000000000) hp35 hs35 (by norm_num)
  have hS35 : (-5497205963/1250000000) ≤ SR 35 σ t ∧ SR 35 σ t ≤ (-2135730223/500000000) := SR_step 34 hS34 hr35 (by norm_num)
  have hI35 : (8971664733/10000000000) ≤ SI 35 σ t ∧ SI 35 σ t ≤ (641780597/625000000) := SI_step 34 hI34 hi35 (by norm_num)
  have hL36 := logb36
  have hp36 : (2757331/16777216) ≤ (((36:ℕ)):ℝ)^(-σ) ∧ (((36:ℕ)):ℝ)^(-σ) ≤ (2796205/16777216) := rpow_mid 36 (by norm_num) rp103 rp104 h1 h2
  have hx36 : (4456269/1048576) ≤ t * Real.log (((36:ℕ)):ℝ) ∧ t * Real.log (((36:ℕ)):ℝ) ≤ (4474035/1048576) := imul_nn (4456269/1048576) (4474035/1048576) hT hL36 (by norm_num)
  have hd36 := dtrig _ (8721/2048) (8883/1048576) (by norm_num) hx36
  have hc36 : (-4462560959/10000000000) ≤ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ≤ (-4310143563/10000000000) := cos_encl2 _ (8721/2048) (isub (-4462560959/10000000000) (-4310143563/10000000000) (imul_py (-4386430961/10000000000) (-4386273561/10000000000) pt282.1 hd36.1 (by norm_num)) (imul_nx (-38064999/5000000000) (38064999/5000000000) pt282.2 hd36.2 (by norm_num)) (by norm_num))
  have hs36 : (-9023773171/10000000000) ≤ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ≤ (-4474565749/5000000000) := sin_encl2 _ (8721/2048) (iadd (-9023773171/10000000000) (-4474565749/5000000000) (imul_py (-8986613569/10000000000) (-89862911/100000000) pt282.2 hd36.1 (by norm_num)) (imul_nx (-18579801/5000000000) (18579801/5000000000) pt282.1 hd36.2 (by norm_num)) (by norm_num))
  have hr36 : (-743760781/10000000000) ≤ rr 36 σ t ∧ rr 36 σ t ≤ (-708370951/10000000000) := imul_px (-743760781/10000000000) (-708370951/10000000000) hp36 hc36 (by norm_num)
  have hi36 : (-1503963451/10000000000) ≤ ii 36 σ t ∧ ii 36 σ t ≤ (-367696847/2500000000) := imul_px (-1503963451/10000000000) (-367696847/2500000000) hp36 hs36 (by norm_num)
  have hS36 : (-8944281697/2000000000) ≤ SR 36 σ t ∧ SR 36 σ t ≤ (-43422975411/10000000000) := SR_step 35 hS35 hr36 (by norm_num)
  have hI36 : (3733850641/5000000000) ≤ SI 36 σ t ∧ SI 36 σ t ≤ (2199425541/2500000000) := SI_step 35 hI35 hi36 (by norm_num)
  have hL37 := logb37
  have hp37 : (679881/4194304) ≤ (((37:ℕ)):ℝ)^(-σ) ∧ (((37:ℕ)):ℝ)^(-σ) ≤ (172385/1048576) := rpow_mid 37 (by norm_num) rp106 rp107 h1 h2
  have hx37 : (4490341/1048576) ≤ t * Real.log (((37:ℕ)):ℝ) ∧ t * Real.log (((37:ℕ)):ℝ) ≤ (4508571/1048576) := imul_nn (4490341/1048576) (4508571/1048576) hT hL37 (by norm_num)
  have hd37 := dtrig _ (2197/512) (9115/1048576) (by norm_num) hx37
  have hc37 : (-833892869/2000000000) ≤ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ≤ (-1002665599/2500000000) := cos_encl2 _ (2197/512) (isub (-833892869/2000000000) (-1002665599/2500000000) (imul_py (-2045070319/5000000000) (-4089986103/10000000000) pt283.1 hd37.1 (by norm_num)) (imul_nx (-79323707/10000000000) (79323707/10000000000) pt283.2 hd37.2 (by norm_num)) (by norm_num))
  have hs37 : (-9160835329/10000000000) ≤ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ≤ (-9089381487/10000000000) := sin_encl2 _ (2197/512) (iadd (-9160835329/10000000000) (-9089381487/10000000000) (imul_py (-4562640397/5000000000) (-4562468011/5000000000) pt283.2 hd37.1 (by norm_num)) (imul_nx (-7110907/2000000000) (7110907/2000000000) pt283.1 hd37.2 (by norm_num)) (by norm_num))
  have hr37 : (-342728191/5000000000) ≤ rr 37 σ t ∧ rr 37 σ t ≤ (-325056691/5000000000) := imul_px (-342728191/5000000000) (-325056691/5000000000) hp37 hc37 (by norm_num)
  have hi37 : (-301206703/2000000000) ≤ ii 37 σ t ∧ ii 37 σ t ≤ (-736677381/5000000000) := imul_px (-301206703/2000000000) (-736677381/5000000000) hp37 hs37 (by norm_num)
  have hS37 : (-45406864867/10000000000) ≤ SR 37 σ t ∧ SR 37 σ t ≤ (-44073088793/10000000000) := SR_step 36 hS36 hr37 (by norm_num)
  have hI37 : (5961667767/10000000000) ≤ SI 37 σ t ∧ SI 37 σ t ≤ (3662173701/5000000000) := SI_step 36 hI36 hi37 (by norm_num)
  have hL38 := logb38
  have hp38 : (1341611/8388608) ≤ (((38:ℕ)):ℝ)^(-σ) ∧ (((38:ℕ)):ℝ)^(-σ) ≤ (1360813/8388608) := rpow_mid 38 (by norm_num) rp109 rp110 h1 h2
  have hx38 : (565383/131072) ≤ t * Real.log (((38:ℕ)):ℝ) ∧ t * Real.log (((38:ℕ)):ℝ) ≤ (567673/131072) := imul_nn (565383/131072) (567673/131072) hT hL38 (by norm_num)
  have hd38 := dtrig _ (2213/512) (1145/131072) (by norm_num) hx38
  have hc38 : (-485477229/1250000000) ≤ Real.cos (t * Real.log (((38:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((38:ℕ)):ℝ)) ≤ (-744417431/2000000000) := cos_encl2 _ (2213/512) (isub (-485477229/1250000000) (-744417431/2000000000) (imul_py (-475378131/1250000000) (-3802879939/10000000000) pt284.1 hd38.1 (by norm_num)) (imul_nx (-5049549/625000000) (5049549/625000000) pt284.2 hd38.2 (by norm_num)) (by norm_num))
  have hs38 : (-2320460867/2500000000) ≤ Real.sin (t * Real.log (((38:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((38:ℕ)):ℝ)) ≤ (-9215046733/10000000000) := sin_encl2 _ (2213/512) (iadd (-2320460867/2500000000) (-9215046733/10000000000) (imul_py (-4624310773/5000000000) (-1849653731/2000000000) pt284.2 hd38.1 (by norm_num)) (imul_nx (-16610961/5000000000) (16610961/5000000000) pt284.1 hd38.2 (by norm_num)) (by norm_num))
  have hr38 : (-630038953/10000000000) ≤ rr 38 σ t ∧ rr 38 σ t ≤ (-297641341/5000000000) := imul_px (-630038953/10000000000) (-297641341/5000000000) hp38 hc38 (by norm_num)
  have hi38 : (-1505715043/10000000000) ≤ ii 38 σ t ∧ ii 38 σ t ≤ (-1473785407/10000000000) := imul_px (-1505715043/10000000000) (-1473785407/10000000000) hp38 hs38 (by norm_num)
  have hS38 : (-2301845191/500000000) ≤ SR 38 σ t ∧ SR 38 σ t ≤ (-1786734859/400000000) := SR_step 37 hS37 hr38 (by norm_num)
  have hI38 : (1113988181/2500000000) ≤ SI 38 σ t ∧ SI 38 σ t ≤ (1170112399/2000000000) := SI_step 37 hI37 hi38 (by norm_num)
  have hL39 := logb39
  have hp39 : (1324165/8388608) ≤ (((39:ℕ)):ℝ)^(-σ) ∧ (((39:ℕ)):ℝ)^(-σ) ≤ (2686507/16777216) := rpow_mid 39 (by norm_num) rp112 rp113 h1 h2
  have hx39 : (4555805/1048576) ≤ t * Real.log (((39:ℕ)):ℝ) ∧ t * Real.log (((39:ℕ)):ℝ) ≤ (4574179/1048576) := imul_nn (4555805/1048576) (4574179/1048576) hT hL39 (by norm_num)
  have hd39 := dtrig _ (2229/512) (9187/1048576) (by norm_num) hx39
  have hc39 : (-359422831/1000000000) ≤ Real.cos (t * Real.log (((39:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((39:ℕ)):ℝ)) ≤ (-214376789/625000000) := cos_encl2 _ (2229/512) (isub (-359422831/1000000000) (-214376789/625000000) (imul_py (-3512195869/10000000000) (-702412213/2000000000) pt285.1 hd39.1 (by norm_num)) (imul_nx (-82032441/10000000000) (82032441/10000000000) pt285.2 hd39.2 (by norm_num)) (by norm_num))
  have hs39 : (-9393702949/10000000000) ≤ Real.sin (t * Real.log (((39:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((39:ℕ)):ℝ)) ≤ (-233295001/250000000) := sin_encl2 _ (2229/512) (iadd (-9393702949/10000000000) (-233295001/250000000) (imul_py (-374517247/400000000) (-4681285907/5000000000) pt285.2 hd39.1 (by norm_num)) (imul_nx (-15385887/5000000000) (15385887/5000000000) pt285.1 hd39.2 (by norm_num)) (by norm_num))
  have hr39 : (-575537653/10000000000) ≤ rr 39 σ t ∧ rr 39 σ t ≤ (-108287903/2000000000) := imul_px (-575537653/10000000000) (-108287903/2000000000) hp39 hc39 (by norm_num)
  have hi39 : (-1504197641/10000000000) ≤ ii 39 σ t ∧ ii 39 σ t ≤ (-58922019/400000000) := imul_px (-1504197641/10000000000) (-58922019/400000000) hp39 hs39 (by norm_num)
  have hS39 : (-46612441473/10000000000) ≤ SR 39 σ t ∧ SR 39 σ t ≤ (-4520981099/1000000000) := SR_step 38 hS38 hr39 (by norm_num)
  have hI39 : (2951755083/10000000000) ≤ SI 39 σ t ∧ SI 39 σ t ≤ (27359447/62500000) := SI_step 38 hI38 hi39 (by norm_num)
  have hL40 := logb40
  have hp40 : (1307379/8388608) ≤ (((40:ℕ)):ℝ)^(-σ) ∧ (((40:ℕ)):ℝ)^(-σ) ≤ (2652713/16777216) := rpow_mid 40 (by norm_num) rp115 rp116 h1 h2
  have hx40 : (2293513/524288) ≤ t * Real.log (((40:ℕ)):ℝ) ∧ t * Real.log (((40:ℕ)):ℝ) ≤ (2302711/524288) := imul_nn (2293513/524288) (2302711/524288) hT hL40 (by norm_num)
  have hd40 := dtrig _ (8977/2048) (4599/524288) (by norm_num) hx40
  have hc40 : (-1657407327/5000000000) ≤ Real.cos (t * Real.log (((40:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((40:ℕ)):ℝ)) ≤ (-3148666839/10000000000) := cos_encl2 _ (8977/2048) (isub (-1657407327/5000000000) (-3148666839/10000000000) (imul_py (-807950729/2500000000) (-3231678577/10000000000) pt286.1 hd40.1 (by norm_num)) (imul_nx (-41505869/5000000000) (41505869/5000000000) pt286.2 hd40.2 (by norm_num)) (by norm_num))
  have hs40 : (-9491723171/10000000000) ≤ Real.sin (t * Real.log (((40:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((40:ℕ)):ℝ)) ≤ (-4717330501/5000000000) := sin_encl2 _ (8977/2048) (iadd (-9491723171/10000000000) (-4717330501/5000000000) (imul_py (-946337413/1000000000) (-9463010043/10000000000) pt286.2 hd40.1 (by norm_num)) (imul_nx (-28349041/10000000000) (28349041/10000000000) pt286.1 hd40.2 (by norm_num)) (by norm_num))
  have hr40 : (-262059329/5000000000) ≤ rr 40 σ t ∧ rr 40 σ t ≤ (-122681287/2500000000) := imul_px (-262059329/5000000000) (-122681287/2500000000) hp40 hc40 (by norm_num)
  have hi40 : (-150077447/1000000000) ≤ ii 40 σ t ∧ ii 40 σ t ≤ (-1470408161/10000000000) := imul_px (-150077447/1000000000) (-1470408161/10000000000) hp40 hs40 (by norm_num)
  have hS40 : (-47136560131/10000000000) ≤ SR 40 σ t ∧ SR 40 σ t ≤ (-22850268069/5000000000) := SR_step 39 hS39 hr40 (by norm_num)
  have hI40 : (1450980613/10000000000) ≤ SI 40 σ t ∧ SI 40 σ t ≤ (2907103359/10000000000) := SI_step 39 hI39 hi40 (by norm_num)
  have hL41 := logb41
  have hp41 : (322803/2097152) ≤ (((41:ℕ)):ℝ)^(-σ) ∧ (((41:ℕ)):ℝ)^(-σ) ≤ (2620163/16777216) := rpow_mid 41 (by norm_num) rp118 rp119 h1 h2
  have hx41 : (2308819/524288) ≤ t * Real.log (((41:ℕ)):ℝ) ∧ t * Real.log (((41:ℕ)):ℝ) ≤ (2318125/524288) := imul_nn (2308819/524288) (2318125/524288) hT hL41 (by norm_num)
  have hd41 := dtrig _ (9037/2048) (4653/524288) (by norm_num) hx41
  have hc41 : (-3037999011/10000000000) ≤ Real.cos (t * Real.log (((41:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((41:ℕ)):ℝ)) ≤ (-2868301577/10000000000) := cos_encl2 _ (9037/2048) (isub (-3037999011/10000000000) (-2868301577/10000000000) (imul_py (-1476604223/5000000000) (-1476546071/5000000000) pt287.1 hd41.1 (by norm_num)) (imul_nx (-16958113/2000000000) (16958113/2000000000) pt287.2 hd41.2 (by norm_num)) (by norm_num))
  have hs41 : (-9580190773/10000000000) ≤ Real.sin (t * Real.log (((41:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((41:ℕ)):ℝ)) ≤ (-4763697849/5000000000) := sin_encl2 _ (9037/2048) (iadd (-9580190773/10000000000) (-4763697849/5000000000) (imul_py (-9553981363/10000000000) (-2388401277/2500000000) pt287.2 hd41.1 (by norm_num)) (imul_nx (-2620941/1000000000) (2620941/1000000000) pt287.1 hd41.2 (by norm_num)) (by norm_num))
  have hr41 : (-118614027/2500000000) ≤ rr 41 σ t ∧ rr 41 σ t ≤ (-220750893/5000000000) := imul_px (-118614027/2500000000) (-220750893/5000000000) hp41 hc41 (by norm_num)
  have hi41 : (-1496175611/10000000000) ≤ ii 41 σ t ∧ ii 41 σ t ≤ (-1466499287/10000000000) := imul_px (-1496175611/10000000000) (-1466499287/10000000000) hp41 hs41 (by norm_num)
  have hS41 : (-47611016239/10000000000) ≤ SR 41 σ t ∧ SR 41 σ t ≤ (-11535509481/2500000000) := SR_step 40 hS40 hr41 (by norm_num)
  have hI41 : (-22597499/5000000000) ≤ SI 41 σ t ∧ SI 41 σ t ≤ (180075509/1250000000) := SI_step 40 hI40 hi41 (by norm_num)
  have hL42 := logb42
  have hp42 : (318907/2097152) ≤ (((42:ℕ)):ℝ)^(-σ) ∧ (((42:ℕ)):ℝ)^(-σ) ≤ (2588783/16777216) := rpow_mid 42 (by norm_num) rp121 rp122 h1 h2
  have hx42 : (2323981/524288) ≤ t * Real.log (((42:ℕ)):ℝ) ∧ t * Real.log (((42:ℕ)):ℝ) ≤ (2333171/524288) := imul_nn (2323981/524288) (2333171/524288) hT hL42 (by norm_num)
  have hd42 := dtrig _ (1137/256) (4595/524288) (by norm_num) hx42
  have hc42 : (-690307197/2500000000) ≤ Real.cos (t * Real.log (((42:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((42:ℕ)):ℝ)) ≤ (-2592237099/10000000000) := cos_encl2 _ (1137/256) (isub (-690307197/2500000000) (-2592237099/10000000000) (imul_py (-2676784347/10000000000) (-133834077/500000000) pt288.1 hd42.1 (by norm_num)) (imul_nx (-84444441/10000000000) (84444441/10000000000) pt288.2 hd42.2 (by norm_num)) (by norm_num))
  have hs42 : (-9658543113/10000000000) ≤ Real.sin (t * Real.log (((42:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((42:ℕ)):ℝ)) ≤ (-9611252959/10000000000) := sin_encl2 _ (1137/256) (iadd (-9658543113/10000000000) (-9611252959/10000000000) (imul_py (-481754153/500000000) (-2408678253/2500000000) pt288.2 hd42.1 (by norm_num)) (imul_nx (-23460053/10000000000) (23460053/10000000000) pt288.1 hd42.2 (by norm_num)) (by norm_num))
  have hr42 : (-213033621/5000000000) ≤ rr 42 σ t ∧ rr 42 σ t ≤ (-1231853/31250000) := imul_px (-213033621/5000000000) (-1231853/31250000) hp42 hc42 (by norm_num)
  have hi42 : (-745173461/5000000000) ≤ ii 42 σ t ∧ ii 42 σ t ≤ (-1461551593/10000000000) := imul_px (-745173461/5000000000) (-1461551593/10000000000) hp42 hs42 (by norm_num)
  have hS42 : (-48037083481/10000000000) ≤ SR 42 σ t ∧ SR 42 σ t ≤ (-11634057721/2500000000) := SR_step 41 hS41 hr42 (by norm_num)
  have hI42 : (-9597137/62500000) ≤ SI 42 σ t ∧ SI 42 σ t ≤ (-20947521/10000000000) := SI_step 41 hI41 hi42 (by norm_num)
  have hL43 := logb43
  have hp43 : (78787/524288) ≤ (((43:ℕ)):ℝ)^(-σ) ∧ (((43:ℕ)):ℝ)^(-σ) ≤ (319813/2097152) := rpow_mid 43 (by norm_num) rp124 rp125 h1 h2
  have hx43 : (4676961/1048576) ≤ t * Real.log (((43:ℕ)):ℝ) ∧ t * Real.log (((43:ℕ)):ℝ) ≤ (4695711/1048576) := imul_nn (4676961/1048576) (4695711/1048576) hT hL43 (by norm_num)
  have hd43 := dtrig _ (9153/2048) (9375/1048576) (by norm_num) hx43
  have hc43 : (-498879069/2000000000) ≤ Real.cos (t * Real.log (((43:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((43:ℕ)):ℝ)) ≤ (-580186283/2500000000) := cos_encl2 _ (9153/2048) (isub (-498879069/2000000000) (-580186283/2500000000) (imul_py (-2407618353/10000000000) (-601880531/2500000000) pt289.1 hd43.1 (by norm_num)) (imul_nx (-2711781/312500000) (2711781/312500000) pt289.2 hd43.2 (by norm_num)) (by norm_num))
  have hs43 : (-9727368041/10000000000) ≤ Real.sin (t * Real.log (((43:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((43:ℕ)):ℝ)) ≤ (-302622767/312500000) := sin_encl2 _ (9153/2048) (iadd (-9727368041/10000000000) (-302622767/312500000) (imul_py (-1941168451/2000000000) (-970545433/1000000000) pt289.2 hd43.1 (by norm_num)) (imul_nx (-10762893/5000000000) (10762893/5000000000) pt289.1 hd43.2 (by norm_num)) (by norm_num))
  have hr43 : (-380392103/10000000000) ≤ rr 43 σ t ∧ rr 43 σ t ≤ (-43593537/1250000000) := imul_px (-380392103/10000000000) (-43593537/1250000000) hp43 hc43 (by norm_num)
  have hi43 : (-370852799/2500000000) ≤ ii 43 σ t ∧ ii 43 σ t ≤ (-1455245357/10000000000) := imul_px (-370852799/2500000000) (-1455245357/10000000000) hp43 hs43 (by norm_num)
  have hS43 : (-47282691/9765625) ≤ SR 43 σ t ∧ SR 43 σ t ≤ (-2344248959/500000000) := SR_step 42 hS42 hr43 (by norm_num)
  have hI43 : (-754738279/2500000000) ≤ SI 43 σ t ∧ SI 43 σ t ≤ (-738096439/5000000000) := SI_step 42 hI42 hi43 (by norm_num)
  have hL44 := logb44
  have hp44 : (2492145/16777216) ≤ (((44:ℕ)):ℝ)^(-σ) ∧ (((44:ℕ)):ℝ)^(-σ) ≤ (2529263/16777216) := rpow_mid 44 (by norm_num) rp127 rp128 h1 h2
  have hx44 : (4705603/1048576) ≤ t * Real.log (((44:ℕ)):ℝ) ∧ t * Real.log (((44:ℕ)):ℝ) ≤ (4724413/1048576) := imul_nn (4705603/1048576) (4724413/1048576) hT hL44 (by norm_num)
  have hd44 := dtrig _ (9209/2048) (9405/1048576) (by norm_num) hx44
  have hc44 : (-2228969833/10000000000) ≤ Real.cos (t * Real.log (((44:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((44:ℕ)):ℝ)) ≤ (-2053658613/10000000000) := cos_encl2 _ (9209/2048) (isub (-2228969833/10000000000) (-2053658613/10000000000) (imul_py (-2141357291/10000000000) (-428254231/2000000000) pt290.1 hd44.1 (by norm_num)) (imul_nx (-43806271/5000000000) (43806271/5000000000) pt290.2 hd44.2 (by norm_num)) (by norm_num))
  have hs44 : (-611702853/625000000) ≤ Real.sin (t * Real.log (((44:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((44:ℕ)):ℝ)) ≤ (-9748439753/10000000000) := sin_encl2 _ (9209/2048) (iadd (-611702853/625000000) (-9748439753/10000000000) (imul_py (-9768039157/10000000000) (-2441911561/2500000000) pt290.2 hd44.1 (by norm_num)) (imul_nx (-19206491/10000000000) (19206491/10000000000) pt290.1 hd44.2 (by norm_num)) (by norm_num))
  have hr44 : (-336030181/10000000000) ≤ rr 44 σ t ∧ rr 44 σ t ≤ (-76264367/2500000000) := imul_px (-336030181/10000000000) (-76264367/2500000000) hp44 hc44 (by norm_num)
  have hi44 : (-147548427/1000000000) ≤ ii 44 σ t ∧ ii 44 σ t ≤ (-289613311/2000000000) := imul_px (-147548427/1000000000) (-289613311/2000000000) hp44 hs44 (by norm_num)
  have hS44 : (-9750701153/2000000000) ≤ SR 44 σ t ∧ SR 44 σ t ≤ (-5898754581/1250000000) := SR_step 43 hS43 hr44 (by norm_num)
  have hI44 : (-2247218693/5000000000) ≤ SI 44 σ t ∧ SI 44 σ t ≤ (-2924259433/10000000000) := SI_step 43 hI43 hi44 (by norm_num)
  have hL45 := logb45
  have hp45 : (2464083/16777216) ≤ (((45:ℕ)):ℝ)^(-σ) ∧ (((45:ℕ)):ℝ)^(-σ) ≤ (1250501/8388608) := rpow_mid 45 (by norm_num) rp130 rp131 h1 h2
  have hx45 : (2366879/524288) ≤ t * Real.log (((45:ℕ)):ℝ) ∧ t * Real.log (((45:ℕ)):ℝ) ≤ (2376289/524288) := imul_nn (2366879/524288) (2376289/524288) hT hL45 (by norm_num)
  have hd45 := dtrig _ (579/128) (4705/524288) (by norm_num) hx45
  have hc45 : (-1966434929/10000000000) ≤ Real.cos (t * Real.log (((45:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((45:ℕ)):ℝ)) ≤ (-7160289/40000000) := cos_encl2 _ (579/128) (isub (-1966434929/10000000000) (-7160289/40000000) (imul_py (-1878291407/10000000000) (-469553943/2500000000) pt291.1 hd45.1 (by norm_num)) (imul_nx (-44071761/5000000000) (44071761/5000000000) pt291.2 hd45.2 (by norm_num)) (by norm_num))
  have hs45 : (-1967774621/2000000000) ≤ Real.sin (t * Real.log (((45:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((45:ℕ)):ℝ)) ≤ (-4902382871/5000000000) := sin_encl2 _ (579/128) (iadd (-1967774621/2000000000) (-4902382871/5000000000) (imul_py (-1227752147/1250000000) (-9821621671/10000000000) pt291.2 hd45.1 (by norm_num)) (imul_nx (-16855929/10000000000) (16855929/10000000000) pt291.1 hd45.2 (by norm_num)) (by norm_num))
  have hr45 : (-146569541/5000000000) ≤ rr 45 σ t ∧ rr 45 σ t ≤ (-16431833/625000000) := imul_px (-146569541/5000000000) (-16431833/625000000) hp45 hc45 (by norm_num)
  have hi45 : (-1466693957/10000000000) ≤ ii 45 σ t ∧ ii 45 σ t ≤ (-1440033709/10000000000) := imul_px (-1466693957/10000000000) (-1440033709/10000000000) hp45 hs45 (by norm_num)
  have hS45 : (-49046644847/10000000000) ≤ SR 45 σ t ∧ SR 45 σ t ≤ (-5931618247/1250000000) := SR_step 44 hS44 hr45 (by norm_num)
  have hI45 : (-5961131343/10000000000) ≤ SI 45 σ t ∧ SI 45 σ t ≤ (-2182146571/5000000000) := SI_step 44 hI44 hi45 (by norm_num)
  have hL46 := logb46
  have hp46 : (2436943/16777216) ≤ (((46:ℕ)):ℝ)^(-σ) ∧ (((46:ℕ)):ℝ)^(-σ) ≤ (618417/4194304) := rpow_mid 46 (by norm_num) rp133 rp134 h1 h2
  have hx46 : (4760699/1048576) ≤ t * Real.log (((46:ℕ)):ℝ) ∧ t * Real.log (((46:ℕ)):ℝ) ≤ (4779909/1048576) := imul_nn (4760699/1048576) (4779909/1048576) hT hL46 (by norm_num)
  have hd46 := dtrig _ (9317/2048) (9605/1048576) (by norm_num) hx46
  have hc46 : (-342778591/2000000000) ≤ Real.cos (t * Real.log (((46:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((46:ℕ)):ℝ)) ≤ (-153305451/1000000000) := cos_encl2 _ (9317/2048) (isub (-342778591/2000000000) (-153305451/1000000000) (imul_py (-1623507789/10000000000) (-405859919/2500000000) pt292.1 hd46.1 (by norm_num)) (imul_nx (-45192583/5000000000) (45192583/5000000000) pt292.2 hd46.2 (by norm_num)) (by norm_num))
  have hs46 : (-9882202471/10000000000) ≤ Real.sin (t * Real.log (((46:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((46:ℕ)):ℝ)) ≤ (-1231505713/1250000000) := sin_encl2 _ (9317/2048) (iadd (-9882202471/10000000000) (-1231505713/1250000000) (imul_py (-9867331071/10000000000) (-616682319/625000000) pt292.2 hd46.1 (by norm_num)) (imul_nx (-74357/50000000) (74357/50000000) pt292.1 hd46.2 (by norm_num)) (by norm_num))
  have hr46 : (-252699981/10000000000) ≤ rr 46 σ t ∧ rr 46 σ t ≤ (-222680953/10000000000) := imul_px (-252699981/10000000000) (-222680953/10000000000) hp46 hc46 (by norm_num)
  have hi46 : (-1457052709/10000000000) ≤ ii 46 σ t ∧ ii 46 σ t ≤ (-286208079/2000000000) := imul_px (-1457052709/10000000000) (-286208079/2000000000) hp46 hs46 (by norm_num)
  have hS46 : (-12324836207/2500000000) ≤ SR 46 σ t ∧ SR 46 σ t ≤ (-47675626929/10000000000) := SR_step 45 hS45 hr46 (by norm_num)
  have hI46 : (-1854546013/2500000000) ≤ SI 46 σ t ∧ SI 46 σ t ≤ (-5795333537/10000000000) := SI_step 45 hI45 hi46 (by norm_num)
  have hL47 := logb47
  have hp47 : (602669/4194304) ≤ (((47:ℕ)):ℝ)^(-σ) ∧ (((47:ℕ)):ℝ)^(-σ) ≤ (2447211/16777216) := rpow_mid 47 (by norm_num) rp136 rp137 h1 h2
  have hx47 : (2393917/524288) ≤ t * Real.log (((47:ℕ)):ℝ) ∧ t * Real.log (((47:ℕ)):ℝ) ≤ (2403523/524288) := imul_nn (2393917/524288) (2403523/524288) hT hL47 (by norm_num)
  have hd47 := dtrig _ (4685/1024) (4803/524288) (by norm_num) hx47
  have hc47 : (-14583861/100000000) ≤ Real.cos (t * Real.log (((47:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((47:ℕ)):ℝ)) ≤ (-319207597/2500000000) := cos_encl2 _ (4685/1024) (isub (-14583861/100000000) (-319207597/2500000000) (imul_py (-1367636939/10000000000) (-1367579549/10000000000) pt293.1 hd47.1 (by norm_num)) (imul_nx (-90749161/10000000000) (90749161/10000000000) pt293.2 hd47.2 (by norm_num)) (by norm_num))
  have hs47 : (-396742637/400000000) ≤ Real.sin (t * Real.log (((47:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((47:ℕ)):ℝ)) ≤ (-1978618483/2000000000) := sin_encl2 _ (4685/1024) (iadd (-396742637/400000000) (-1978618483/2000000000) (imul_py (-9906037009/10000000000) (-9905621331/10000000000) pt293.2 hd47.1 (by norm_num)) (imul_nx (-3132229/2500000000) (3132229/2500000000) pt293.1 hd47.2 (by norm_num)) (by norm_num))
  have hr47 : (-212727697/10000000000) ≤ rr 47 σ t ∧ rr 47 σ t ≤ (-183464549/10000000000) := imul_px (-212727697/10000000000) (-183464549/10000000000) hp47 hc47 (by norm_num)
  have hi47 : (-1446773031/10000000000) ≤ ii 47 σ t ∧ ii 47 σ t ≤ (-88844599/625000000) := imul_px (-1446773031/10000000000) (-88844599/625000000) hp47 hs47 (by norm_num)
  have hS47 : (-1980482901/400000000) ≤ SR 47 σ t ∧ SR 47 σ t ≤ (-23929545739/5000000000) := SR_step 46 hS46 hr47 (by norm_num)
  have hI47 : (-8864957083/10000000000) ≤ SI 47 σ t ∧ SI 47 σ t ≤ (-7216847121/10000000000) := SI_step 46 hI46 hi47 (by norm_num)
  have hL48 := logb48
  have hp48 : (2385237/16777216) ≤ (((48:ℕ)):ℝ)^(-σ) ∧ (((48:ℕ)):ℝ)^(-σ) ≤ (2421585/16777216) := rpow_mid 48 (by norm_num) rp139 rp140 h1 h2
  have hx48 : (2407007/524288) ≤ t * Real.log (((48:ℕ)):ℝ) ∧ t * Real.log (((48:ℕ)):ℝ) ≤ (2416545/524288) := imul_nn (2407007/524288) (2416545/524288) hT hL48 (by norm_num)
  have hd48 := dtrig _ (9421/2048) (4769/524288) (by norm_num) hx48
  have hc48 : (-15136793/125000000) ≤ Real.cos (t * Real.log (((48:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((48:ℕ)):ℝ)) ≤ (-1030119927/10000000000) := cos_encl2 _ (9421/2048) (isub (-15136793/125000000) (-1030119927/10000000000) (imul_py (-1120554863/10000000000) (-140063563/1250000000) pt294.1 hd48.1 (by norm_num)) (imul_nx (-90388577/10000000000) (90388577/10000000000) pt294.2 hd48.2 (by norm_num)) (by norm_num))
  have hs48 : (-2486803061/2500000000) ≤ Real.sin (t * Real.log (((48:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((48:ℕ)):ℝ)) ≤ (-9926415687/10000000000) := sin_encl2 _ (9421/2048) (iadd (-2486803061/2500000000) (-9926415687/10000000000) (imul_py (-9937019513/10000000000) (-4968304209/5000000000) pt294.2 hd48.1 (by norm_num)) (imul_nx (-10192731/10000000000) (10192731/10000000000) pt294.1 hd48.2 (by norm_num)) (by norm_num))
  have hr48 : (-21848101/1250000000) ≤ rr 48 σ t ∧ rr 48 σ t ≤ (-14645339/1000000000) := imul_px (-21848101/1250000000) (-14645339/1000000000) hp48 hc48 (by norm_num)
  have hi48 : (-717878937/5000000000) ≤ ii 48 σ t ∧ ii 48 σ t ≤ (-141125047/1000000000) := imul_px (-717878937/5000000000) (-141125047/1000000000) hp48 hs48 (by norm_num)
  have hS48 : (-49686857333/10000000000) ≤ SR 48 σ t ∧ SR 48 σ t ≤ (-12001386217/2500000000) := SR_step 47 hS47 hr48 (by norm_num)
  have hI48 : (-10300714957/10000000000) ≤ SI 48 σ t ∧ SI 48 σ t ≤ (-8628097591/10000000000) := SI_step 47 hI47 hi48 (by norm_num)
  have hL49 := logb49
  have hp49 : (1180291/8388608) ≤ (((49:ℕ)):ℝ)^(-σ) ∧ (((49:ℕ)):ℝ)^(-σ) ≤ (599187/4194304) := rpow_mid 49 (by norm_num) rp142 rp143 h1 h2
  have hx49 : (2419759/524288) ≤ t * Real.log (((49:ℕ)):ℝ) ∧ t * Real.log (((49:ℕ)):ℝ) ≤ (2429393/524288) := imul_nn (2419759/524288) (2429393/524288) hT hL49 (by norm_num)
  have hd49 := dtrig _ (9471/2048) (4817/524288) (by norm_num) hx49
  have hc49 : (-969164469/10000000000) ≤ Real.cos (t * Real.log (((49:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((49:ℕ)):ℝ)) ≤ (-786082513/10000000000) := cos_encl2 _ (9471/2048) (isub (-969164469/10000000000) (-786082513/10000000000) (imul_py (-877642013/10000000000) (-877604969/10000000000) pt295.1 hd49.1 (by norm_num)) (imul_nx (-11440307/1250000000) (11440307/1250000000) pt295.2 hd49.2 (by norm_num)) (by norm_num))
  have hs49 : (-155773067/156250000) ≤ Real.sin (t * Real.log (((49:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((49:ℕ)):ℝ)) ≤ (-1244116103/1250000000) := sin_encl2 _ (9471/2048) (iadd (-155773067/156250000) (-1244116103/1250000000) (imul_py (-9961412777/10000000000) (-1992198467/2000000000) pt295.2 hd49.1 (by norm_num)) (imul_nx (-8063511/10000000000) (8063511/10000000000) pt295.1 hd49.2 (by norm_num)) (by norm_num))
  have hr49 : (-138452233/10000000000) ≤ rr 49 σ t ∧ rr 49 σ t ≤ (-110603107/10000000000) := imul_px (-138452233/10000000000) (-110603107/10000000000) hp49 hc49 (by norm_num)
  have hi49 : (-1424212597/10000000000) ≤ ii 49 σ t ∧ ii 49 σ t ≤ (-1400393523/10000000000) := imul_px (-1424212597/10000000000) (-1400393523/10000000000) hp49 hs49 (by norm_num)
  have hS49 : (-24912654783/5000000000) ≤ SR 49 σ t ∧ SR 49 σ t ≤ (-1924645919/400000000) := SR_step 48 hS48 hr49 (by norm_num)
  have hI49 : (-5862463777/5000000000) ≤ SI 49 σ t ∧ SI 49 σ t ≤ (-5014245557/5000000000) := SI_step 48 hI48 hi49 (by norm_num)
  have hL50 := logb50
  have hp50 : (73021/524288) ≤ (((50:ℕ)):ℝ)^(-σ) ∧ (((50:ℕ)):ℝ)^(-σ) ≤ (2372659/16777216) := rpow_mid 50 (by norm_num) rp145 rp146 h1 h2
  have hx50 : (608059/131072) ≤ t * Real.log (((50:ℕ)):ℝ) ∧ t * Real.log (((50:ℕ)):ℝ) ≤ (610501/131072) := imul_nn (608059/131072) (610501/131072) hT hL50 (by norm_num)
  have hd50 := dtrig _ (595/128) (1221/131072) (by norm_num) hx50
  have hc50 : (-732043461/10000000000) ≤ Real.cos (t * Real.log (((50:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((50:ℕ)):ℝ)) ≤ (-34130423/625000000) := cos_encl2 _ (595/128) (isub (-732043461/10000000000) (-34130423/625000000) (imul_py (-31953949/500000000) (-639051249/10000000000) pt296.1 hd50.1 (by norm_num)) (imul_nx (-92964481/10000000000) (92964481/10000000000) pt296.2 hd50.2 (by norm_num)) (by norm_num))
  have hs50 : (-1997102269/2000000000) ≤ Real.sin (t * Real.log (((50:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((50:ℕ)):ℝ)) ≤ (-9973171669/10000000000) := sin_encl2 _ (595/128) (iadd (-1997102269/2000000000) (-9973171669/10000000000) (imul_py (-997955801/1000000000) (-2494781251/2500000000) pt296.2 hd50.1 (by norm_num)) (imul_nx (-1190667/2000000000) (1190667/2000000000) pt296.1 hd50.2 (by norm_num)) (by norm_num))
  have hr50 : (-103526683/10000000000) ≤ rr 50 σ t ∧ rr 50 σ t ≤ (-2376783/312500000) := imul_px (-103526683/10000000000) (-2376783/312500000) hp50 hc50 (by norm_num)
  have hi50 : (-706082981/5000000000) ≤ ii 50 σ t ∧ ii 50 σ t ≤ (-1389028489/10000000000) := imul_px (-706082981/5000000000) (-1389028489/10000000000) hp50 hs50 (by norm_num)
  have hS50 : (-49928836249/10000000000) ≤ SR 50 σ t ∧ SR 50 σ t ≤ (-48192205031/10000000000) := SR_step 49 hS49 hr50 (by norm_num)
  have hI50 : (-3284273379/2500000000) ≤ SI 50 σ t ∧ SI 50 σ t ≤ (-11417519603/10000000000) := SI_step 49 hI49 hi50 (by norm_num)
  have hL51 := logb51
  have hp51 : (2313471/16777216) ≤ (((51:ℕ)):ℝ)^(-σ) ∧ (((51:ℕ)):ℝ)^(-σ) ≤ (2349283/16777216) := rpow_mid 51 (by norm_num) rp148 rp149 h1 h2
  have hx51 : (4888901/1048576) ≤ t * Real.log (((51:ℕ)):ℝ) ∧ t * Real.log (((51:ℕ)):ℝ) ≤ (4908731/1048576) := imul_nn (4888901/1048576) (4908731/1048576) hT hL51 (by norm_num)
  have hd51 := dtrig _ (299/64) (9915/1048576) (by norm_num) hx51
  have hc51 : (-2497541/50000000) ≤ Real.cos (t * Real.log (((51:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((51:ℕ)):ℝ)) ≤ (-38816457/1250000000) := cos_encl2 _ (299/64) (isub (-2497541/50000000) (-38816457/1250000000) (imul_py (-202514491/5000000000) (-202505437/5000000000) pt297.1 hd51.1 (by norm_num)) (imul_nx (-47239609/5000000000) (47239609/5000000000) pt297.2 hd51.2 (by norm_num)) (by norm_num))
  have hs51 : (-1999124807/2000000000) ≤ Real.sin (t * Real.log (((51:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((51:ℕ)):ℝ)) ≤ (-9987517701/10000000000) := sin_encl2 _ (299/64) (iadd (-1999124807/2000000000) (-9987517701/10000000000) (imul_py (-999179421/1000000000) (-4995673763/5000000000) pt297.2 hd51.1 (by norm_num)) (imul_nx (-153193/400000000) (153193/400000000) pt297.1 hd51.2 (by norm_num)) (by norm_num))
  have hr51 : (-8743153/1250000000) ≤ rr 51 σ t ∧ rr 51 σ t ≤ (-42820333/10000000000) := imul_px (-8743153/1250000000) (-42820333/10000000000) hp51 hc51 (by norm_num)
  have hi51 : (-1399669029/10000000000) ≤ ii 51 σ t ∧ ii 51 σ t ≤ (-688607471/5000000000) := imul_px (-1399669029/10000000000) (-688607471/5000000000) hp51 hs51 (by norm_num)
  have hS51 : (-49998781473/10000000000) ≤ SR 51 σ t ∧ SR 51 σ t ≤ (-12058756341/2500000000) := SR_step 50 hS50 hr51 (by norm_num)
  have hI51 : (-2907352509/2000000000) ≤ SI 51 σ t ∧ SI 51 σ t ≤ (-2558946909/2000000000) := SI_step 50 hI50 hi51 (by norm_num)
  have hL52 := logb52
  have hp52 : (2290945/16777216) ≤ (((52:ℕ)):ℝ)^(-σ) ∧ (((52:ℕ)):ℝ)^(-σ) ≤ (290823/2097152) := rpow_mid 52 (by norm_num) rp151 rp152 h1 h2
  have hx52 : (4913551/1048576) ≤ t * Real.log (((52:ℕ)):ℝ) ∧ t * Real.log (((52:ℕ)):ℝ) ≤ (4933233/1048576) := imul_nn (4913551/1048576) (4933233/1048576) hT hL52 (by norm_num)
  have hd52 := dtrig _ (601/128) (9841/1048576) (by norm_num) hx52
  have hc52 : (-33074239/1250000000) ≤ Real.cos (t * Real.log (((52:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((52:ℕ)):ℝ)) ≤ (-9613947/1250000000) := cos_encl2 _ (601/128) (isub (-33074239/1250000000) (-9613947/1250000000) (imul_py (-34151301/2000000000) (-170748983/10000000000) pt298.1 hd52.1 (by norm_num)) (imul_nx (-93837407/10000000000) (93837407/10000000000) pt298.2 hd52.2 (by norm_num)) (by norm_num))
  have hs52 : (-5000072287/5000000000) ≤ Real.sin (t * Real.log (((52:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((52:ℕ)):ℝ)) ≤ (-9996499097/10000000000) := sin_encl2 _ (601/128) (iadd (-5000072287/5000000000) (-9996499097/10000000000) (imul_py (-1999708401/2000000000) (-4999050833/5000000000) pt298.2 hd52.1 (by norm_num)) (imul_nx (-1602569/10000000000) (1602569/10000000000) pt298.1 hd52.2 (by norm_num)) (by norm_num))
  have hr52 : (-18346309/5000000000) ≤ rr 52 σ t ∧ rr 52 σ t ≤ (-10502349/10000000000) := imul_px (-18346309/5000000000) (-10502349/10000000000) hp52 hc52 (by norm_num)
  have hi52 : (-693386089/5000000000) ≤ ii 52 σ t ∧ ii 52 σ t ≤ (-1365031577/10000000000) := imul_px (-693386089/5000000000) (-1365031577/10000000000) hp52 hs52 (by norm_num)
  have hS52 : (-50035474091/10000000000) ≤ SR 52 σ t ∧ SR 52 σ t ≤ (-48245527713/10000000000) := SR_step 51 hS51 hr52 (by norm_num)
  have hI52 : (-15923534723/10000000000) ≤ SI 52 σ t ∧ SI 52 σ t ≤ (-7079883061/5000000000) := SI_step 51 hI51 hi52 (by norm_num)
  have hL53 := logb53
  have hp53 : (567265/4194304) ≤ (((53:ℕ)):ℝ)^(-σ) ∧ (((53:ℕ)):ℝ)^(-σ) ≤ (1152265/8388608) := rpow_mid 53 (by norm_num) rp154 rp155 h1 h2
  have hx53 : (2468567/524288) ≤ t * Real.log (((53:ℕ)):ℝ) ∧ t * Real.log (((53:ℕ)):ℝ) ≤ (2478377/524288) := imul_nn (2468567/524288) (2478377/524288) hT hL53 (by norm_num)
  have hd53 := dtrig _ (4831/1024) (4905/524288) (by norm_num) hx53
  have hc53 : (-19856071/5000000000) ≤ Real.cos (t * Real.log (((53:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((53:ℕ)):ℝ)) ≤ (73699203/5000000000) := cos_encl2 _ (4831/1024) (isub (-19856071/5000000000) (73699203/5000000000) (imul_nn (53841953/10000000000) (53844311/10000000000) pt299.1 hd53.1 (by norm_num)) (imul_nx (-18710819/2000000000) (18710819/2000000000) pt299.2 hd53.2 (by norm_num)) (by norm_num))
  have hs53 : (-5000179391/5000000000) ≤ Real.sin (t * Real.log (((53:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((53:ℕ)):ℝ)) ≤ (-999891367/1000000000) := sin_encl2 _ (4831/1024) (iadd (-5000179391/5000000000) (-999891367/1000000000) (imul_py (-9999855039/10000000000) (-9999417413/10000000000) pt299.2 hd53.1 (by norm_num)) (imul_px (-503743/10000000000) (503743/10000000000) pt299.1 hd53.2 (by norm_num)) (by norm_num))
  have hr53 : (-681861/1250000000) ≤ rr 53 σ t ∧ rr 53 σ t ≤ (5061687/2500000000) := imul_px (-681861/1250000000) (5061687/2500000000) hp53 hc53 (by norm_num)
  have hi53 : (-1373656203/10000000000) ≤ ii 53 σ t ∧ ii 53 σ t ≤ (-135231823/1000000000) := imul_px (-1373656203/10000000000) (-135231823/1000000000) hp53 hs53 (by norm_num)
  have hS53 : (-50040928979/10000000000) ≤ SR 53 σ t ∧ SR 53 σ t ≤ (-9645056193/2000000000) := SR_step 52 hS52 hr53 (by norm_num)
  have hI53 : (-8648595463/5000000000) ≤ SI 53 σ t ∧ SI 53 σ t ≤ (-121188159/78125000) := SI_step 52 hI52 hi53 (by norm_num)
  have e1 := imul_nx (11962130239/5000000000) (2502046449/1000000000) hM hS53 (by norm_num)
  have e2 := imul_px (-20594467947/10000000000) (-2299545317/1250000000) hT hI53 (by norm_num)
  have e3 := icmul (-36138633/1250000000) (268269411/2500000000) (((53:ℕ)):ℝ) (by positivity) hr53 (by norm_num)
  have hPR : (3040683467/10000000000) ≤ PRe 53 σ t ∧ PRe 53 σ t ≤ (3848589799/5000000000) := iadd (3040683467/10000000000) (3848589799/5000000000) (iadd (3329792531/10000000000) (3312050977/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-29789990533/5000000000) (-7149021143/1250000000) hT hS53 (by norm_num)
  have f2 := imul_nx (240482753/312500000) (8648595463/10000000000) hM hI53 (by norm_num)
  have f3 := icmul (-72803778759/10000000000) (-7167286619/1000000000) (((53:ℕ)):ℝ) (by positivity) hi53 (by norm_num)
  have hPI : (3444289661/10000000000) ≤ PIm 53 σ t ∧ PIm 53 σ t ≤ (7916161519/10000000000) := isub (3444289661/10000000000) (7916161519/10000000000) (isub (-68228576529/10000000000) (-1622190431/250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3040683467/10000000000)^2 ≤ PRe 53 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3444289661/10000000000)^2 ≤ PIm 53 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 53 σ t (1/2) (129/256) (381/320) (1152265/8388608) (3040683467/10000000000) (3444289661/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp53.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx3 (σ t : ℝ) (h1 : (129/256) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (759/640) ≤ t) (h4 : t ≤ (381/320)) : ZC σ t := by
  refine ⟨48, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (759/640) ≤ t ∧ t ≤ (381/320) := ⟨h3, h4⟩
  have hM : (-127/256) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1478901/2097152) := rpow_mid 2 (by norm_num) rp156 rp157 h1 h2
  have hx2 : (107745/131072) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (108191/131072) := imul_nn (107745/131072) (108191/131072) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1687/2048) (223/131072) (by norm_num) hx2
  have hc2 : (1356479413/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (6807372099/10000000000) := cos_encl2 _ (1687/2048) (isub (1356479413/2000000000) (6807372099/10000000000) (imul_nn (424679979/625000000) (13589779/20000000) pt248.1 hd2.1 (by norm_num)) (imul_px (-12482599/10000000000) (12482599/10000000000) pt248.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (7325286273/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (7348417933/10000000000) := sin_encl2 _ (1687/2048) (iadd (7325286273/10000000000) (7348417933/10000000000) (imul_nn (7336846793/10000000000) (7336857413/10000000000) pt248.2 hd2.1 (by norm_num)) (imul_px (-289013/250000000) (289013/250000000) pt248.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4769977381/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1200131107/2500000000) := imul_nn (4769977381/10000000000) (1200131107/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (5151784759/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2591033609/5000000000) := imul_nn (5151784759/10000000000) (2591033609/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (14769977381/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3700131107/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (5151784759/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2591033609/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9644853/16777216) := rpow_mid 3 (by norm_num) rp158 rp159 h1 h2
  have hx3 : (683087/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (686001/524288) := imul_nn (683087/524288) (686001/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1337/1024) (1457/524288) (by norm_num) hx3
  have hc3 : (2593539987/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2647188157/10000000000) := cos_encl2 _ (1337/1024) (isub (2593539987/10000000000) (2647188157/10000000000) (imul_nn (655089753/2500000000) (655092283/2500000000) pt249.1 hd3.1 (by norm_num)) (imul_px (-1072761/400000000) (1072761/400000000) pt249.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (482162961/500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9657860537/10000000000) := sin_encl2 _ (1337/1024) (iadd (482162961/500000000) (9657860537/10000000000) (imul_nn (1930108249/2000000000) (603161157/625000000) pt249.2 hd3.1 (by norm_num)) (imul_px (-291281/400000000) (291281/400000000) pt249.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (371145951/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (380452583/2500000000) := imul_nn (371145951/2500000000) (380452583/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (2759977971/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5552091907/10000000000) := imul_nn (2759977971/5000000000) (5552091907/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (3250912237/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (408058369/250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (10671740701/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (85873273/80000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8343307/16777216) := rpow_mid 4 (by norm_num) rp160 rp161 h1 h2
  have hx4 : (107745/65536) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (108191/65536) := imul_nn (107745/65536) (108191/65536) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1687/1024) (223/65536) (by norm_num) hx4
  have hc4 : (-199955623/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-731963751/10000000000) := cos_encl2 _ (1687/1024) (isub (-199955623/2500000000) (-731963751/10000000000) (imul_py (-765895339/10000000000) (-95736363/1250000000) pt250.1 hd4.1 (by norm_num)) (imul_px (-33927153/10000000000) (33927153/10000000000) pt250.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (1993592647/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9973233199/10000000000) := sin_encl2 _ (1687/1024) (iadd (1993592647/2000000000) (9973233199/10000000000) (imul_nn (1994113871/2000000000) (9970627079/10000000000) pt250.2 hd4.1 (by norm_num)) (imul_nx (-65153/250000000) (65153/250000000) pt250.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-198875803/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-72407887/2000000000) := imul_px (-198875803/5000000000) (-72407887/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (4930293029/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2479843687/5000000000) := imul_nn (4930293029/10000000000) (2479843687/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (15856809579/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (638411813/400000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1560203373/1000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (15693846499/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7455979/16777216) := rpow_mid 5 (by norm_num) rp162 rp163 h1 h2
  have hx5 : (2001409/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2009599/1048576) := imul_nn (2001409/1048576) (2009599/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3917/2048) (4095/1048576) (by norm_num) hx5
  have hc5 : (-423580183/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1657514107/5000000000) := cos_encl2 _ (3917/2048) (isub (-423580183/1250000000) (-1657514107/5000000000) (imul_py (-167592381/500000000) (-1675911029/5000000000) pt251.1 hd5.1 (by norm_num)) (imul_px (-9198461/2500000000) (9198461/2500000000) pt251.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9408362357/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4717307061/5000000000) := sin_encl2 _ (3917/2048) (iadd (9408362357/10000000000) (4717307061/5000000000) (imul_nn (2355363079/2500000000) (9421524163/10000000000) pt251.2 hd5.1 (by norm_num)) (imul_nx (-13089959/10000000000) (13089959/10000000000) pt251.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-752974737/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-146400111/1000000000) := imul_px (-752974737/5000000000) (-146400111/1000000000) hp5 hc5 (by norm_num)
  have hi5 : (4154973063/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2096423053/5000000000) := imul_nn (4154973063/10000000000) (2096423053/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (2870172021/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (2899258843/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (19757006793/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (3977338521/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6801501/16777216) := rpow_mid 6 (by norm_num) rp164 rp165 h1 h2
  have hx6 : (1113849/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1118471/524288) := imul_nn (1113849/524288) (1118471/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (545/256) (2311/524288) (by norm_num) hx6
  have hc6 : (-5333228929/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-131459927/250000000) := cos_encl2 _ (545/256) (isub (-5333228929/10000000000) (-131459927/250000000) (imul_py (-5295838729/10000000000) (-66197341/125000000) pt252.1 hd6.1 (by norm_num)) (imul_px (-186951/50000000) (186951/50000000) pt252.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (1691829991/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4252959617/5000000000) := sin_encl2 _ (545/256) (iadd (1691829991/2000000000) (4252959617/5000000000) (imul_nn (8482493391/10000000000) (4241287899/5000000000) pt252.2 hd6.1 (by norm_num)) (imul_nx (-5835859/2500000000) (5835859/2500000000) pt252.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1081048307/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-423377977/2000000000) := imul_px (-1081048307/5000000000) (-423377977/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (1702713651/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1724154299/5000000000) := imul_nn (1702713651/5000000000) (1724154299/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (12188763491/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1237940433/1000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (4632486819/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (23335001203/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (786647/2097152) := rpow_mid 7 (by norm_num) rp166 rp167 h1 h2
  have hx7 : (604957/262144) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (607459/262144) := imul_nn (604957/262144) (607459/262144) hT hL7 (by norm_num)
  have hd7 := dtrig _ (37/16) (1251/262144) (by norm_num) hx7
  have hc7 : (-6790636639/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1680046817/2500000000) := cos_encl2 _ (37/16) (isub (-6790636639/10000000000) (-1680046817/2500000000) (imul_py (-422215651/625000000) (-6755373491/10000000000) pt253.1 hd7.1 (by norm_num)) (imul_px (-35186223/10000000000) (35186223/10000000000) pt253.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (7340864987/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (3702712741/5000000000) := sin_encl2 _ (37/16) (iadd (7340864987/10000000000) (3702712741/5000000000) (imul_nn (1474620651/2000000000) (3686593607/5000000000) pt253.2 hd7.1 (by norm_num)) (imul_nx (-8059567/2500000000) (8059567/2500000000) pt253.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-636796229/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1250834579/5000000000) := imul_px (-636796229/2500000000) (-1250834579/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (42698809/156250000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (17361211/62500000) := imul_nn (42698809/156250000) (17361211/62500000) hp7 hs7 (by norm_num)
  have hS7 : (385663143/400000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2469433793/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (25895157871/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (26112794963/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2941829/8388608) := rpow_mid 8 (by norm_num) rp168 rp169 h1 h2
  have hx8 : (323235/131072) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (324573/131072) := imul_nn (323235/131072) (324573/131072) hT hL8 (by norm_num)
  have hd8 := dtrig _ (5061/2048) (669/131072) (by norm_num) hx8
  have hc8 : (-3933717959/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1950977673/2500000000) := cos_encl2 _ (5061/2048) (isub (-3933717959/5000000000) (-1950977673/2500000000) (imul_py (-7835724339/10000000000) (-7835622271/10000000000) pt254.1 hd8.1 (by norm_num)) (imul_px (-31711579/10000000000) (31711579/10000000000) pt254.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3086464729/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (78162481/125000000) := sin_encl2 _ (5061/2048) (iadd (3086464729/5000000000) (78162481/125000000) (imul_nn (388307719/625000000) (3106502217/5000000000) pt254.2 hd8.1 (by norm_num)) (imul_nx (-19997023/5000000000) (19997023/5000000000) pt254.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-137952871/500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-84832393/312500000) := imul_px (-137952871/500000000) (-84832393/312500000) hp8 hc8 (by norm_num)
  have hi8 : (214729009/1000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1096442477/5000000000) := imul_nn (214729009/1000000000) (1096442477/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (1376504231/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1790774649/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (28042447961/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (28305679917/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2772307/8388608) := rpow_mid 9 (by norm_num) rp170 rp171 h1 h2
  have hx9 : (2732179/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2743149/1048576) := imul_nn (2732179/1048576) (2743149/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5347/2048) (5485/1048576) (by norm_num) hx9
  have hc9 : (-8650740487/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8597666633/10000000000) := cos_encl2 _ (5347/2048) (isub (-8650740487/10000000000) (-8597666633/10000000000) (imul_py (-2156065639/2500000000) (-2156036141/2500000000) pt255.1 hd9.1 (by norm_num)) (imul_px (-26477931/10000000000) (26477931/10000000000) pt255.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (627080667/1250000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (5106939963/10000000000) := sin_encl2 _ (5347/2048) (iadd (627080667/1250000000) (5106939963/10000000000) (imul_nn (5061758023/10000000000) (1265456819/2500000000) pt255.2 hd9.1 (by norm_num)) (imul_nx (-45112687/10000000000) (45112687/10000000000) pt255.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2858937789/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2817112169/10000000000) := imul_px (-2858937789/10000000000) (-2817112169/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (1643754431/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1687765767/10000000000) := imul_nn (1643754431/10000000000) (1687765767/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (2011791683/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (4345986427/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (3710775299/1250000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (7498361421/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5257919/16777216) := rpow_mid 10 (by norm_num) rp172 rp173 h1 h2
  have hx10 : (2863369/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2875127/1048576) := imul_nn (2863369/1048576) (2875127/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (1401/512) (5879/1048576) (by norm_num) hx10
  have hc10 : (-9212086247/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-4583866013/5000000000) := cos_encl2 _ (1401/512) (isub (-9212086247/10000000000) (-4583866013/5000000000) (imul_py (-4594990679/5000000000) (-1837967383/2000000000) pt256.1 hd10.1 (by norm_num)) (imul_px (-22104889/10000000000) (22104889/10000000000) pt256.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (778206353/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (124816993/312500000) := sin_encl2 _ (1401/512) (iadd (778206353/2000000000) (124816993/312500000) (imul_nn (1971278393/5000000000) (788523751/2000000000) pt256.2 hd10.1 (by norm_num)) (imul_nx (-51525021/10000000000) (51525021/10000000000) pt256.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-1443517307/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-1423702257/5000000000) := imul_px (-1443517307/5000000000) (-1423702257/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (302128743/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (625875129/5000000000) := imul_nn (302128743/2500000000) (625875129/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (71034297/625000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1498581913/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (7723679341/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (15622597971/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5011363/16777216) := rpow_mid 11 (by norm_num) rp174 rp175 h1 h2
  have hx11 : (745473/262144) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (748543/262144) := imul_nn (745473/262144) (748543/262144) hT hL11 (by norm_num)
  have hd11 := dtrig _ (1459/512) (1535/262144) (by norm_num) hx11
  have hc11 : (-9593604039/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4779864573/5000000000) := cos_encl2 _ (1459/512) (isub (-9593604039/10000000000) (-4779864573/5000000000) (imul_py (-2394187171/2500000000) (-9576584501/10000000000) pt257.1 hd11.1 (by norm_num)) (imul_px (-3371071/2000000000) (3371071/2000000000) pt257.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (2822394681/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2934598491/10000000000) := sin_encl2 _ (1459/512) (iadd (2822394681/10000000000) (2934598491/10000000000) (imul_nn (2878471911/10000000000) (2878521261/10000000000) pt257.2 hd11.1 (by norm_num)) (imul_nx (-5607723/1000000000) (5607723/1000000000) pt257.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-1432807217/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2828870741/10000000000) := imul_px (-1432807217/5000000000) (-2828870741/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (13049843/156250000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (876566071/10000000000) := imul_nn (13049843/156250000) (876566071/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (-864532841/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (-332572207/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (7932476829/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (32121762013/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (149887/524288) := rpow_mid 12 (by norm_num) rp176 rp177 h1 h2
  have hx12 : (3089819/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (3102309/1048576) := imul_nn (3089819/1048576) (3102309/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (6047/2048) (6245/1048576) (by norm_num) hx12
  have hc12 : (-9833195603/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9810647819/10000000000) := cos_encl2 _ (6047/2048) (isub (-9833195603/10000000000) (-9810647819/10000000000) (imul_py (-9822008809/10000000000) (-9821834613/10000000000) pt258.1 hd12.1 (by norm_num)) (imul_px (-5593397/5000000000) (5593397/5000000000) pt258.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (363960989/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1936832059/10000000000) := sin_encl2 _ (6047/2048) (iadd (363960989/2000000000) (1936832059/10000000000) (imul_nn (375660369/2000000000) (1878335159/10000000000) pt258.2 hd12.1 (by norm_num)) (imul_nx (-584969/100000000) (584969/100000000) pt258.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-702795119/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-277763833/1000000000) := imul_px (-702795119/2500000000) (-277763833/1000000000) hp12 hc12 (by norm_num)
  have hi12 : (515232027/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (553714651/10000000000) := imul_nn (515232027/10000000000) (553714651/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-2270123079/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-2053963579/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (32245139343/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (4084434583/1250000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (575847/2097152) := rpow_mid 13 (by norm_num) rp178 rp179 h1 h2
  have hx13 : (3189569/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3202239/1048576) := imul_nn (3189569/1048576) (3202239/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (3121/1024) (6335/1048576) (by norm_num) hx13
  have hc13 : (-2490437577/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4975129201/5000000000) := cos_encl2 _ (3121/1024) (isub (-2490437577/2500000000) (-4975129201/5000000000) (imul_py (-1991219041/2000000000) (-1991182701/2000000000) pt259.1 hd13.1 (by norm_num)) (imul_px (-5655103/10000000000) (5655103/10000000000) pt259.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (175174303/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (996188631/10000000000) := sin_encl2 _ (3121/1024) (iadd (175174303/2000000000) (996188631/10000000000) (imul_nn (936021531/10000000000) (187207723/2000000000) pt259.2 hd13.1 (by norm_num)) (imul_nx (-234961/39062500) (234961/39062500) pt259.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-273534967/1000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2704953329/10000000000) := imul_px (-273534967/1000000000) (-2704953329/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (119051761/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (136769351/5000000000) := imul_nn (119051761/5000000000) (136769351/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1818898957/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-6812880487/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (6496648573/2000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (16474507683/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1109479/4194304) := rpow_mid 14 (by norm_num) rp180 rp181 h1 h2
  have hx14 : (410171/131072) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (411845/131072) := imul_nn (410171/131072) (411845/131072) hT hL14 (by norm_num)
  have hd14 := dtrig _ (3211/1024) (837/131072) (by norm_num) hx14
  have hc14 : (-10000202459/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9999251373/10000000000) := cos_encl2 _ (3211/1024) (isub (-10000202459/10000000000) (-9999251373/10000000000) (imul_py (-9999828861/10000000000) (-9999624971/10000000000) pt260.1 hd14.1 (by norm_num)) (imul_px (-186799/5000000000) (186799/5000000000) pt260.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (-2676903/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (30590317/2500000000) := sin_encl2 _ (3211/1024) (iadd (-2676903/5000000000) (30590317/2500000000) (imul_nn (29251567/5000000000) (7313041/1250000000) pt260.2 hd14.1 (by norm_num)) (imul_nx (-3192847/500000000) (3192847/500000000) pt260.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-1322628811/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-654469009/2500000000) := imul_px (-1322628811/5000000000) (-654469009/2500000000) hp14 hc14 (by norm_num)
  have hi14 : (-1416191/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (32367053/10000000000) := imul_px (-1416191/10000000000) (32367053/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-198417069/200000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-9430756523/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (16240913337/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (32981382419/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4241171/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4286279/16777216) := rpow_mid 15 (by norm_num) rp182 rp183 h1 h2
  have hx15 : (3367265/1048576) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (3380895/1048576) := imul_nn (3367265/1048576) (3380895/1048576) hT hL15 (by norm_num)
  have hd15 := dtrig _ (3295/1024) (6815/1048576) (by norm_num) hx15
  have hc15 : (-1995188579/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-311432483/312500000) := cos_encl2 _ (3295/1024) (isub (-1995188579/2000000000) (-311432483/312500000) (imul_py (-1246374559/1250000000) (-9970785879/10000000000) pt261.1 hd15.1 (by norm_num)) (imul_nx (-4946423/10000000000) (4946423/10000000000) pt261.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (-206468899/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-348125357/5000000000) := sin_encl2 _ (3295/1024) (iadd (-206468899/2500000000) (-348125357/5000000000) (imul_py (-761071193/10000000000) (-761055117/10000000000) pt261.2 hd15.1 (by norm_num)) (imul_nx (-64804403/10000000000) (64804403/10000000000) pt261.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-637168803/2500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-503859869/2000000000) := imul_px (-637168803/2500000000) (-503859869/2000000000) hp15 hc15 (by norm_num)
  have hi15 : (-210996463/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-5500239/312500000) := imul_px (-210996463/10000000000) (-5500239/312500000) hp15 hs15 (by norm_num)
  have hS15 : (-6234764331/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-2987513967/2500000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (32270830211/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (32805374771/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (2052213/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2074563/8388608) := rpow_mid 16 (by norm_num) rp184 rp185 h1 h2
  have hx16 : (3447459/1048576) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3461469/1048576) := imul_nn (3447459/1048576) (3461469/1048576) hT hL16 (by norm_num)
  have hd16 := dtrig _ (6747/2048) (7005/1048576) (by norm_num) hx16
  have hc16 : (-9893596251/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-2468258519/2500000000) := cos_encl2 _ (6747/2048) (isub (-9893596251/10000000000) (-2468258519/2500000000) (imul_py (-2470856359/2500000000) (-9883204891/10000000000) pt262.1 hd16.1 (by norm_num)) (imul_nx (-2034163/2000000000) (2034163/2000000000) pt262.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-1588491763/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-728202783/5000000000) := sin_encl2 _ (6747/2048) (iadd (-1588491763/10000000000) (-728202783/5000000000) (imul_py (-380616413/2500000000) (-1522431677/10000000000) pt262.2 hd16.1 (by norm_num)) (imul_nx (-66026111/10000000000) (66026111/10000000000) pt262.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-2446757403/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-2415367231/10000000000) := imul_px (-2446757403/10000000000) (-2415367231/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (-392845421/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-356299213/10000000000) := imul_px (-392845421/10000000000) (-356299213/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (-2983257213/2000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-14365423099/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (3187798479/1000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (16224537779/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3979993/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (2012145/8388608) := rpow_mid 17 (by norm_num) rp186 rp187 h1 h2
  have hx17 : (3523229/1048576) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (3537251/1048576) := imul_nn (3523229/1048576) (3537251/1048576) hT hL17 (by norm_num)
  have hd17 := dtrig _ (6895/2048) (7011/1048576) (by norm_num) hx17
  have hc17 : (-9762627569/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-4866280533/5000000000) := cos_encl2 _ (6895/2048) (isub (-9762627569/10000000000) (-4866280533/5000000000) (imul_py (-4873851631/5000000000) (-9747485373/10000000000) pt263.1 hd17.1 (by norm_num)) (imul_nx (-14924307/10000000000) (14924307/10000000000) pt263.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-1148638799/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-2166877307/10000000000) := sin_encl2 _ (6895/2048) (iadd (-1148638799/5000000000) (-2166877307/10000000000) (imul_py (-174383/781250) (-446410501/2000000000) pt263.2 hd17.1 (by norm_num)) (imul_nx (-32587599/5000000000) (32587599/5000000000) pt263.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-468345219/2000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-1154408601/5000000000) := imul_px (-468345219/2000000000) (-1154408601/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (-137759913/2500000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-102807957/2000000000) := imul_px (-137759913/2500000000) (-102807957/2000000000) hp17 hs17 (by norm_num)
  have hS17 : (-6741411/3906250) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-16674240301/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (15663472569/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (31935035773/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3866131/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1955017/8388608) := rpow_mid 18 (by norm_num) rp188 rp189 h1 h2
  have hx18 : (898575/262144) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (902129/262144) := imul_nn (898575/262144) (902129/262144) hT hL18 (by norm_num)
  have hd18 := dtrig _ (3517/1024) (1777/262144) (by norm_num) hx18
  have hc18 : (-959345883/1000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-4777042207/5000000000) := cos_encl2 _ (3517/1024) (isub (-959345883/1000000000) (-4777042207/5000000000) (imul_py (-1914776321/2000000000) (-9573661639/10000000000) pt264.1 hd18.1 (by norm_num)) (imul_nx (-783089/400000000) (783089/400000000) pt264.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-1476470701/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-176442361/625000000) := sin_encl2 _ (3517/1024) (iadd (-1476470701/5000000000) (-176442361/625000000) (imul_py (-2888042767/10000000000) (-2887976411/10000000000) pt264.2 hd18.1 (by norm_num)) (imul_nx (-12979727/2000000000) (12979727/2000000000) pt264.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-1117907471/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-275204643/1250000000) := imul_px (-1117907471/5000000000) (-275204643/1250000000) hp18 hc18 (by norm_num)
  have hi18 : (-344100633/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-650548249/10000000000) := imul_px (-344100633/5000000000) (-650548249/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (-9746913551/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-3775175489/2000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (478730373/156250000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (7821121881/2500000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1880713/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (237809/1048576) := rpow_mid 19 (by norm_num) rp190 rp191 h1 h2
  have hx19 : (457693/131072) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (459555/131072) := imul_nn (457693/131072) (459555/131072) hT hL19 (by norm_num)
  have hd19 := dtrig _ (3583/1024) (931/131072) (by norm_num) hx19
  have hc19 : (-9392839071/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-467145033/500000000) := cos_encl2 _ (3583/1024) (isub (-9392839071/10000000000) (-467145033/500000000) (imul_py (-374719521/400000000) (-4683875853/5000000000) pt265.1 hd19.1 (by norm_num)) (imul_nx (-12425523/5000000000) (12425523/5000000000) pt265.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-142609041/400000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-3432056757/10000000000) := sin_encl2 _ (3583/1024) (iadd (-142609041/400000000) (-3432056757/10000000000) (imul_py (-3498685521/10000000000) (-3498597261/10000000000) pt265.2 hd19.1 (by norm_num)) (imul_nx (-8317563/1250000000) (8317563/1250000000) pt265.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-213022391/1000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-418932789/2000000000) := imul_px (-213022391/1000000000) (-418932789/2000000000) hp19 hc19 (by norm_num)
  have hi19 : (-808565937/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-769461841/10000000000) := imul_px (-808565937/10000000000) (-769461841/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-5406012753/2500000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-2097054139/1000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (5966035587/2000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (30515025683/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (916179/4194304) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1853929/8388608) := rpow_mid 20 (by norm_num) rp192 rp193 h1 h2
  have hx20 : (3724905/1048576) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (3740055/1048576) := imul_nn (3724905/1048576) (3740055/1048576) hT hL20 (by norm_num)
  have hd20 := dtrig _ (3645/1024) (7575/1048576) (by norm_num) hx20
  have hc20 : (-573027533/625000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-9109555063/10000000000) := cos_encl2 _ (3645/1024) (isub (-573027533/625000000) (-9109555063/10000000000) (imul_py (-9139117033/10000000000) (-4569439279/5000000000) pt266.1 hd20.1 (by norm_num)) (imul_nx (-5864699/2000000000) (5864699/2000000000) pt266.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-1031288043/2500000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-3993002773/10000000000) := sin_encl2 _ (3645/1024) (iadd (-1031288043/2500000000) (-3993002773/10000000000) (imul_py (-63423913/156250000) (-4059024513/10000000000) pt266.2 hd20.1 (by norm_num)) (imul_nx (-3301087/500000000) (3301087/500000000) pt266.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-506569081/2500000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1989837419/10000000000) := imul_px (-506569081/2500000000) (-1989837419/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-455840781/5000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-218051987/2500000000) := imul_px (-455840781/5000000000) (-218051987/2500000000) hp20 hs20 (by norm_num)
  have hS20 : (-2956290917/1250000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-22960378809/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (28918496373/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (5928563547/2000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3575033/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3617809/16777216) := rpow_mid 21 (by norm_num) rp194 rp195 h1 h2
  have hx21 : (3785849/1048576) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (3800967/1048576) := imul_nn (3785849/1048576) (3800967/1048576) hT hL21 (by norm_num)
  have hd21 := dtrig _ (7409/2048) (7559/1048576) (by norm_num) hx21
  have hc21 : (-1115125823/1250000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-8854699357/10000000000) := cos_encl2 _ (7409/2048) (isub (-1115125823/1250000000) (-8854699357/10000000000) (imul_py (-4443984221/5000000000) (-8887737499/10000000000) pt267.1 hd21.1 (by norm_num)) (imul_nx (-16519071/5000000000) (16519071/5000000000) pt267.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-929417153/2000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-1129705769/2500000000) := sin_encl2 _ (7409/2048) (iadd (-929417153/2000000000) (-1129705769/2500000000) (imul_py (-4583013963/10000000000) (-2291447439/5000000000) pt267.2 hd21.1 (by norm_num)) (imul_nx (-32035901/5000000000) (32035901/5000000000) pt267.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-60115937/312500000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-1886835241/10000000000) := imul_px (-60115937/312500000) (-1886835241/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-125261163/1250000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-240727389/2500000000) := imul_px (-125261163/1250000000) (-240727389/2500000000) hp21 hs21 (by norm_num)
  have hS21 : (-639350933/250000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-496944281/200000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (27916407069/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (28679908179/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3491569/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (883497/4194304) := rpow_mid 22 (by norm_num) rp196 rp197 h1 h2
  have hx22 : (1921741/524288) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (1929523/524288) := imul_nn (1921741/524288) (1929523/524288) hT hL22 (by norm_num)
  have hd22 := dtrig _ (3761/1024) (3891/524288) (by norm_num) hx22
  have hc22 : (-8659298373/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-4291931761/5000000000) := cos_encl2 _ (3761/1024) (isub (-8659298373/10000000000) (-4291931761/5000000000) (imul_py (-4310849833/5000000000) (-8621462229/10000000000) pt268.1 hd22.1 (by norm_num)) (imul_nx (-37598707/10000000000) (37598707/10000000000) pt268.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-160318039/312500000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-5002065949/10000000000) := sin_encl2 _ (3761/1024) (iadd (-160318039/312500000) (-5002065949/10000000000) (imul_py (-5066191359/10000000000) (-2533025919/5000000000) pt268.2 hd22.1 (by norm_num)) (imul_nx (-63985889/10000000000) (63985889/10000000000) pt268.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-1824012789/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-893209927/5000000000) := imul_px (-1824012789/10000000000) (-893209927/5000000000) hp22 hc22 (by norm_num)
  have hi22 : (-540315653/5000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-520499301/5000000000) := imul_px (-540315653/5000000000) (-520499301/5000000000) hp22 hs22 (by norm_num)
  have hS22 : (-27398050109/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-1664602119/625000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (26835775763/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (27638909577/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (853409/4194304) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (863927/4194304) := rpow_mid 23 (by norm_num) rp198 rp199 h1 h2
  have hx23 : (1949565/524288) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (1957507/524288) := imul_nn (1949565/524288) (1957507/524288) hT hL23 (by norm_num)
  have hd23 := dtrig _ (7631/2048) (3971/524288) (by norm_num) hx23
  have hc23 : (-4190886911/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-1037244003/1250000000) := cos_encl2 _ (7631/2048) (isub (-4190886911/5000000000) (-1037244003/1250000000) (imul_py (-8339982533/10000000000) (-8339743313/10000000000) pt269.1 hd23.1 (by norm_num)) (imul_nx (-41791289/10000000000) (41791289/10000000000) pt269.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-1116167707/2000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-2727172427/5000000000) := sin_encl2 _ (7631/2048) (iadd (-1116167707/2000000000) (-2727172427/5000000000) (imul_py (-1379417707/2500000000) (-5517512561/10000000000) pt269.2 hd23.1 (by norm_num)) (imul_nx (-63167707/10000000000) (63167707/10000000000) pt269.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-863223161/5000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-1688372359/10000000000) := imul_px (-863223161/5000000000) (-1688372359/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-1149520181/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-1109787699/10000000000) := imul_px (-1149520181/10000000000) (-1109787699/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (-29124496431/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-28322006263/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (12843127791/5000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (13264560939/5000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3340651/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (1691193/8388608) := rpow_mid 24 (by norm_num) rp200 rp201 h1 h2
  have hx24 : (987985/262144) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (991919/262144) := imul_nn (987985/262144) (991919/262144) hT hL24 (by norm_num)
  have hd24 := dtrig _ (3867/1024) (1967/262144) (by norm_num) hx24
  have hc24 : (-4048274843/5000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (-4003665993/5000000000) := cos_encl2 _ (3867/1024) (isub (-4048274843/5000000000) (-4003665993/5000000000) (imul_py (-322082167/400000000) (-8051827497/10000000000) pt270.1 hd24.1 (by norm_num)) (imul_nx (-44495511/10000000000) (44495511/10000000000) pt270.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24 : (-5849979/9765625) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (-2934687113/5000000000) := sin_encl2 _ (3867/1024) (iadd (-5849979/9765625) (-2934687113/5000000000) (imul_py (-592995983/1000000000) (-1482448223/2500000000) pt270.2 hd24.1 (by norm_num)) (imul_nx (-30209333/5000000000) (30209333/5000000000) pt270.1 hd24.2 (by norm_num)) (by norm_num))
  have hr24 : (-1632312317/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (-797203231/5000000000) := imul_px (-1632312317/10000000000) (-797203231/5000000000) hp24 hc24 (by norm_num)
  have hi24 : (-241539149/2000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (-146087489/1250000000) := imul_px (-241539149/2000000000) (-146087489/1250000000) hp24 hs24 (by norm_num)
  have hS24 : (-7689202187/2500000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (-1196656509/400000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (24478559837/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (12680210983/5000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (204507/1048576) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (3313519/16777216) := rpow_mid 25 (by norm_num) rp202 rp203 h1 h2
  have hx25 : (4002351/1048576) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (4018641/1048576) := imul_nn (4002351/1048576) (4018641/1048576) hT hL25 (by norm_num)
  have hd25 := dtrig _ (7833/2048) (8145/1048576) (by norm_num) hx25
  have hc25 : (-7805137003/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (-3853421023/5000000000) := cos_encl2 _ (7833/2048) (isub (-7805137003/10000000000) (-3853421023/5000000000) (imul_py (-193902663/250000000) (-7755872529/10000000000) pt271.1 hd25.1 (by norm_num)) (imul_nx (-49030483/10000000000) (49030483/10000000000) pt271.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25 : (-6372363191/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (-6251678897/10000000000) := sin_encl2 _ (7833/2048) (iadd (-6372363191/10000000000) (-6251678897/10000000000) (imul_py (-3156058129/5000000000) (-631192583/1000000000) pt271.2 hd25.1 (by norm_num)) (imul_nx (-60246933/10000000000) (60246933/10000000000) pt271.1 hd25.2 (by norm_num)) (by norm_num))
  have hr25 : (-1541523323/10000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (-150308909/1000000000) := imul_px (-1541523323/10000000000) (-150308909/1000000000) hp25 hc25 (by norm_num)
  have hi25 : (-1258548887/10000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (-1219284149/10000000000) := imul_px (-1258548887/10000000000) (-1219284149/10000000000) hp25 hs25 (by norm_num)
  have hS25 : (-32298332071/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (-6283900363/2000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (464400219/200000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (24141137817/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (3207587/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (3248675/16777216) := rpow_mid 26 (by norm_num) rp204 rp205 h1 h2
  have hx26 : (4051591/1048576) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (4067705/1048576) := imul_nn (4051591/1048576) (4067705/1048576) hT hL26 (by norm_num)
  have hd26 := dtrig _ (7929/2048) (8057/1048576) (by norm_num) hx26
  have hc26 : (-60024439/80000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-1850088717/2500000000) := cos_encl2 _ (7929/2048) (isub (-60024439/80000000) (-1850088717/2500000000) (imul_py (-7451814861/10000000000) (-3725797441/5000000000) pt272.1 hd26.1 (by norm_num)) (imul_nx (-25620007/5000000000) (25620007/5000000000) pt272.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26 : (-1681468777/2500000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (-6611162423/10000000000) := sin_encl2 _ (7929/2048) (iadd (-1681468777/2500000000) (-6611162423/10000000000) (imul_py (-1333723439/2000000000) (-416776271/625000000) pt272.2 hd26.1 (by norm_num)) (imul_nx (-57257913/10000000000) (57257913/10000000000) pt272.1 hd26.2 (by norm_num)) (by norm_num))
  have hr26 : (-145286243/1000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-282970453/2000000000) := imul_px (-145286243/1000000000) (-282970453/2000000000) hp26 hc26 (by norm_num)
  have hi26 : (-325593089/2500000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (-1263968863/10000000000) := imul_px (-325593089/2500000000) (-1263968863/10000000000) hp26 hs26 (by norm_num)
  have hS26 : (-33751194501/10000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (-205214713/62500000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (10958819297/5000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (11438584477/5000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (3146699/16777216) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (3187477/16777216) := rpow_mid 27 (by norm_num) rp206 rp207 h1 h2
  have hx27 : (4098523/1048576) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (4114981/1048576) := imul_nn (4098523/1048576) (4114981/1048576) hT hL27 (by norm_num)
  have hd27 := dtrig _ (8021/2048) (8229/1048576) (by norm_num) hx27
  have hc27 : (-899967317/1250000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-7089704029/10000000000) := cos_encl2 _ (8021/2048) (isub (-899967317/1250000000) (-7089704029/10000000000) (imul_py (-1786207823/2500000000) (-7144611273/10000000000) pt273.1 hd27.1 (by norm_num)) (imul_nx (-13726811/2500000000) (13726811/2500000000) pt273.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27 : (-1763149451/2500000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (-3470120069/5000000000) := sin_encl2 _ (8021/2048) (iadd (-1763149451/2500000000) (-3470120069/5000000000) (imul_py (-6996526697/10000000000) (-1399262249/2000000000) pt273.2 hd27.1 (by norm_num)) (imul_nx (-56071107/10000000000) (56071107/10000000000) pt273.1 hd27.2 (by norm_num)) (by norm_num))
  have hr27 : (-341966763/2500000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-1329729829/10000000000) := imul_px (-341966763/2500000000) (-1329729829/10000000000) hp27 hc27 (by norm_num)
  have hi27 : (-267982403/2000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (-1301696699/10000000000) := imul_px (-267982403/2000000000) (-1301696699/10000000000) hp27 hs27 (by norm_num)
  have hS27 : (-35119061553/10000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (-34164083909/10000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (20577726579/10000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (4315094451/2000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (3089119/16777216) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (782399/4194304) := rpow_mid 28 (by norm_num) rp208 rp209 h1 h2
  have hx28 : (4143489/1048576) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (4160127/1048576) := imul_nn (4143489/1048576) (4160127/1048576) hT hL28 (by norm_num)
  have hd28 := dtrig _ (8109/2048) (8319/1048576) (by norm_num) hx28
  have hc28 : (-1723897109/2500000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-3389795189/5000000000) := cos_encl2 _ (8109/2048) (isub (-1723897109/2500000000) (-3389795189/5000000000) (imul_py (-6837697003/10000000000) (-6837481811/10000000000) pt274.1 hd28.1 (by norm_num)) (imul_nx (-57891433/10000000000) (57891433/10000000000) pt274.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28 : (-3675613237/5000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (-3621250747/5000000000) := sin_encl2 _ (8109/2048) (iadd (-3675613237/5000000000) (-3621250747/5000000000) (imul_py (-7296978807/10000000000) (-7296749161/10000000000) pt274.2 hd28.1 (by norm_num)) (imul_nx (-54247667/10000000000) (54247667/10000000000) pt274.1 hd28.2 (by norm_num)) (by norm_num))
  have hr28 : (-1286292433/10000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-1248297777/10000000000) := imul_px (-1286292433/10000000000) (-1248297777/10000000000) hp28 hc28 (by norm_num)
  have hi28 : (-27425729/200000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (-333382919/2500000000) := imul_px (-27425729/200000000) (-333382919/2500000000) hp28 hs28 (by norm_num)
  have hS28 : (-18202676993/5000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (-17706190843/5000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (19206440129/10000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (20241940579/10000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (3034559/16777216) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (3074743/16777216) := rpow_mid 29 (by norm_num) rp210 rp211 h1 h2
  have hx29 : (4187385/1048576) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (4204295/1048576) := imul_nn (4187385/1048576) (4204295/1048576) hT hL29 (by norm_num)
  have hd29 := dtrig _ (8195/2048) (8455/1048576) (by norm_num) hx29
  have hc29 : (-1317288749/2000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-404001911/625000000) := cos_encl2 _ (8195/2048) (isub (-1317288749/2000000000) (-404001911/625000000) (imul_py (-3262671613/5000000000) (-1305026219/2000000000) pt275.1 hd29.1 (by norm_num)) (imul_nx (-61100519/10000000000) (61100519/10000000000) pt275.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29 : (-1526041519/2000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (-7524729443/10000000000) := sin_encl2 _ (8195/2048) (iadd (-1526041519/2000000000) (-7524729443/10000000000) (imul_py (-947198961/1250000000) (-151546907/200000000) pt275.2 hd29.1 (by norm_num)) (imul_nx (-52615907/10000000000) (52615907/10000000000) pt275.1 hd29.2 (by norm_num)) (by norm_num))
  have hr29 : (-301772681/2500000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-584586923/5000000000) := imul_px (-301772681/2500000000) (-584586923/5000000000) hp29 hc29 (by norm_num)
  have hi29 : (-349595061/2500000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (-340256623/2500000000) := imul_px (-349595061/2500000000) (-340256623/2500000000) hp29 hs29 (by norm_num)
  have hS29 : (-3761244471/1000000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (-9145388883/2500000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (3561611977/2000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (18880914087/10000000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (745691/4194304) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (1511331/8388608) := rpow_mid 30 (by norm_num) rp212 rp213 h1 h2
  have hx30 : (2114693/524288) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (2123131/524288) := imul_nn (2114693/524288) (2123131/524288) hT hL30 (by norm_num)
  have hd30 := dtrig _ (8277/2048) (4219/524288) (by norm_num) hx30
  have hc30 : (-1569956383/2500000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-6153562861/10000000000) := cos_encl2 _ (8277/2048) (isub (-1569956383/2500000000) (-6153562861/10000000000) (imul_py (-6216794841/10000000000) (-388537097/625000000) pt276.1 hd30.1 (by norm_num)) (imul_nx (-63030691/10000000000) (63030691/10000000000) pt276.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30 : (-3941372299/5000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-7782436601/10000000000) := sin_encl2 _ (8277/2048) (iadd (-3941372299/5000000000) (-7782436601/10000000000) (imul_py (-1958179351/2500000000) (-1566492759/2000000000) pt276.2 hd30.1 (by norm_num)) (imul_nx (-25013597/5000000000) (25013597/5000000000) pt276.1 hd30.2 (by norm_num)) (by norm_num))
  have hr30 : (-1131402851/10000000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-1094020949/10000000000) := imul_px (-1131402851/10000000000) (-1094020949/10000000000) hp30 hc30 (by norm_num)
  have hi30 : (-56807691/400000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-691806427/5000000000) := imul_px (-56807691/400000000) (-691806427/5000000000) hp30 hs30 (by norm_num)
  have hS30 : (-38743847561/10000000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-37675576481/10000000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (1638786761/1000000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (17497301233/10000000000) := SI_step 29 hI29 hi30 (by norm_num)
  have hL31 := logb31
  have hp31 : (2933509/16777216) ≤ (((31:ℕ)):ℝ)^(-σ) ∧ (((31:ℕ)):ℝ)^(-σ) ≤ (2973129/16777216) := rpow_mid 31 (by norm_num) rp214 rp215 h1 h2
  have hx31 : (4270319/1048576) ≤ t * Real.log (((31:ℕ)):ℝ) ∧ t * Real.log (((31:ℕ)):ℝ) ≤ (4287249/1048576) := imul_nn (4270319/1048576) (4287249/1048576) hT hL31 (by norm_num)
  have hd31 := dtrig _ (8357/2048) (8465/1048576) (by norm_num) hx31
  have hc31 : (-597130877/1000000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ≤ (-5840828147/10000000000) := cos_encl2 _ (8357/2048) (isub (-597130877/1000000000) (-5840828147/10000000000) (imul_py (-5906164687/10000000000) (-590597223/1000000000) pt277.1 hd31.1 (by norm_num)) (imul_nx (-65144083/10000000000) (65144083/10000000000) pt277.2 hd31.2 (by norm_num)) (by norm_num))
  have hs31 : (-8117203669/10000000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ≤ (-4010790759/5000000000) := sin_encl2 _ (8357/2048) (iadd (-8117203669/10000000000) (-4010790759/5000000000) (imul_py (-8069524069/10000000000) (-4034630559/5000000000) pt277.2 hd31.1 (by norm_num)) (imul_nx (-119199/25000000) (119199/25000000) pt277.1 hd31.2 (by norm_num)) (by norm_num))
  have hr31 : (-1058189349/10000000000) ≤ rr 31 σ t ∧ rr 31 σ t ≤ (-1021273251/10000000000) := imul_px (-1058189349/10000000000) (-1021273251/10000000000) hp31 hc31 (by norm_num)
  have hi31 : (-287693663/2000000000) ≤ ii 31 σ t ∧ ii 31 σ t ≤ (-1402579639/10000000000) := imul_px (-287693663/2000000000) (-1402579639/10000000000) hp31 hs31 (by norm_num)
  have hS31 : (-3980203691/1000000000) ≤ SR 31 σ t ∧ SR 31 σ t ≤ (-9674212433/2500000000) := SR_step 30 hS30 hr31 (by norm_num)
  have hI31 : (2989879859/2000000000) ≤ SI 31 σ t ∧ SI 31 σ t ≤ (8047360797/5000000000) := SI_step 30 hI30 hi31 (by norm_num)
  have hL32 := logb32
  have hp32 : (2886593/16777216) ≤ (((32:ℕ)):ℝ)^(-σ) ∧ (((32:ℕ)):ℝ)^(-σ) ≤ (1462971/8388608) := rpow_mid 32 (by norm_num) rp216 rp217 h1 h2
  have hx32 : (1077395/262144) ≤ t * Real.log (((32:ℕ)):ℝ) ∧ t * Real.log (((32:ℕ)):ℝ) ≤ (1081709/262144) := imul_nn (1077395/262144) (1081709/262144) hT hL32 (by norm_num)
  have hd32 := dtrig _ (4217/1024) (2157/262144) (by norm_num) hx32
  have hc32 : (-5666845319/10000000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ≤ (-1106059843/2000000000) := cos_encl2 _ (4217/1024) (isub (-5666845319/10000000000) (-1106059843/2000000000) (imul_py (-699833379/1250000000) (-2799238751/5000000000) pt278.1 hd32.1 (by norm_num)) (imul_nx (-68178287/10000000000) (68178287/10000000000) pt278.2 hd32.2 (by norm_num)) (by norm_num))
  have hs32 : (-2082973607/2500000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ≤ (-8239478883/10000000000) := sin_encl2 _ (4217/1024) (iadd (-2082973607/2500000000) (-8239478883/10000000000) (imul_py (-1035728363/1250000000) (-8285546407/10000000000) pt278.2 hd32.1 (by norm_num)) (imul_nx (-11516881/2500000000) (11516881/2500000000) pt278.1 hd32.2 (by norm_num)) (by norm_num))
  have hr32 : (-494148157/5000000000) ≤ rr 32 σ t ∧ rr 32 σ t ≤ (-475756019/5000000000) := imul_px (-494148157/5000000000) (-475756019/5000000000) hp32 hc32 (by norm_num)
  have hi32 : (-1453080169/10000000000) ≤ ii 32 σ t ∧ ii 32 σ t ≤ (-708819093/5000000000) := imul_px (-1453080169/10000000000) (-708819093/5000000000) hp32 hs32 (by norm_num)
  have hS32 : (-5098791653/1250000000) ≤ SR 32 σ t ∧ SR 32 σ t ≤ (-3964836177/1000000000) := SR_step 31 hS31 hr32 (by norm_num)
  have hI32 : (6748159563/5000000000) ≤ SI 32 σ t ∧ SI 32 σ t ≤ (917317713/625000000) := SI_step 31 hI31 hi32 (by norm_num)
  have hL33 := logb33
  have hp33 : (2841837/16777216) ≤ (((33:ℕ)):ℝ)^(-σ) ∧ (((33:ℕ)):ℝ)^(-σ) ≤ (2880923/16777216) := rpow_mid 33 (by norm_num) rp218 rp219 h1 h2
  have hx33 : (4347963/1048576) ≤ t * Real.log (((33:ℕ)):ℝ) ∧ t * Real.log (((33:ℕ)):ℝ) ≤ (4365253/1048576) := imul_nn (4347963/1048576) (4365253/1048576) hT hL33 (by norm_num)
  have hd33 := dtrig _ (8509/2048) (8645/1048576) (by norm_num) hx33
  have hc33 : (-1072300367/2000000000) ≤ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ≤ (-5221408379/10000000000) := cos_encl2 _ (8509/2048) (isub (-1072300367/2000000000) (-5221408379/10000000000) (imul_py (-5291545027/10000000000) (-5291365187/10000000000) pt279.1 hd33.1 (by norm_num)) (imul_nx (-8744601/1250000000) (8744601/1250000000) pt279.2 hd33.2 (by norm_num)) (by norm_num))
  have hs33 : (-8528881151/10000000000) ≤ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ≤ (-844134033/1000000000) := sin_encl2 _ (8509/2048) (iadd (-8528881151/10000000000) (-844134033/1000000000) (imul_py (-8485254931/10000000000) (-169699331/200000000) pt279.2 hd33.1 (by norm_num)) (imul_nx (-2181311/500000000) (2181311/500000000) pt279.1 hd33.2 (by norm_num)) (by norm_num))
  have hr33 : (-115082219/1250000000) ≤ rr 33 σ t ∧ rr 33 σ t ≤ (-176887411/2000000000) := imul_px (-115082219/1250000000) (-176887411/2000000000) hp33 hc33 (by norm_num)
  have hi33 : (-14645487/100000000) ≤ ii 33 σ t ∧ ii 33 σ t ≤ (-714925327/5000000000) := imul_px (-14645487/100000000) (-714925327/5000000000) hp33 hs33 (by norm_num)
  have hS33 : (-325867117/78125000) ≤ SR 33 σ t ∧ SR 33 σ t ≤ (-1621311953/400000000) := SR_step 32 hS32 hr33 (by norm_num)
  have hI33 : (6015885213/5000000000) ≤ SI 33 σ t ∧ SI 33 σ t ≤ (6623616377/5000000000) := SI_step 32 hI32 hi33 (by norm_num)
  have hL34 := logb34
  have hp34 : (349885/2097152) ≤ (((34:ℕ)):ℝ)^(-σ) ∧ (((34:ℕ)):ℝ)^(-σ) ≤ (2837909/16777216) := rpow_mid 34 (by norm_num) rp220 rp221 h1 h2
  have hx34 : (2192595/524288) ≤ t * Real.log (((34:ℕ)):ℝ) ∧ t * Real.log (((34:ℕ)):ℝ) ≤ (2201389/524288) := imul_nn (2192595/524288) (2201389/524288) hT hL34 (by norm_num)
  have hd34 := dtrig _ (4291/1024) (4397/524288) (by norm_num) hx34
  have hc34 : (-5058493791/10000000000) ≤ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ≤ (-4912920769/10000000000) := cos_encl2 _ (4291/1024) (isub (-5058493791/10000000000) (-4912920769/10000000000) (imul_py (-99715899/200000000) (-498561961/1000000000) pt280.1 hd34.1 (by norm_num)) (imul_nx (-72698841/10000000000) (72698841/10000000000) pt280.2 hd34.2 (by norm_num)) (by norm_num))
  have hs34 : (-8710253737/10000000000) ≤ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ≤ (-8626321031/10000000000) := sin_encl2 _ (4291/1024) (iadd (-8710253737/10000000000) (-8626321031/10000000000) (imul_py (-8668439809/10000000000) (-8668134959/10000000000) pt280.2 hd34.1 (by norm_num)) (imul_nx (-5226741/1250000000) (5226741/1250000000) pt280.1 hd34.2 (by norm_num)) (by norm_num))
  have hr34 : (-213914291/2500000000) ≤ rr 34 σ t ∧ rr 34 σ t ≤ (-409831353/5000000000) := imul_px (-213914291/2500000000) (-409831353/5000000000) hp34 hc34 (by norm_num)
  have hi34 : (-14733617/100000000) ≤ ii 34 σ t ∧ ii 34 σ t ≤ (-719599803/5000000000) := imul_px (-14733617/100000000) (-719599803/5000000000) hp34 hs34 (by norm_num)
  have hS34 : (-2128332407/500000000) ≤ SR 34 σ t ∧ SR 34 σ t ≤ (-41352461531/10000000000) := SR_step 33 hS33 hr34 (by norm_num)
  have hI34 : (5279204363/5000000000) ≤ SI 34 σ t ∧ SI 34 σ t ≤ (2952008287/2500000000) := SI_step 33 hI33 hi34 (by norm_num)
  have hL35 := logb35
  have hp35 : (2758179/16777216) ≤ (((35:ℕ)):ℝ)^(-σ) ∧ (((35:ℕ)):ℝ)^(-σ) ≤ (2796757/16777216) := rpow_mid 35 (by norm_num) rp222 rp223 h1 h2
  have hx35 : (4420935/1048576) ≤ t * Real.log (((35:ℕ)):ℝ) ∧ t * Real.log (((35:ℕ)):ℝ) ≤ (4438713/1048576) := imul_nn (4420935/1048576) (4438713/1048576) hT hL35 (by norm_num)
  have hd35 := dtrig _ (2163/512) (8889/1048576) (by norm_num) hx35
  have hc35 : (-952308329/2000000000) ≤ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ≤ (-4611602007/10000000000) := cos_encl2 _ (2163/512) (isub (-952308329/2000000000) (-4611602007/10000000000) (imul_py (-2343328013/5000000000) (-2343243813/5000000000) pt281.1 hd35.1 (by norm_num)) (imul_nx (-74885619/10000000000) (74885619/10000000000) pt281.2 hd35.2 (by norm_num)) (by norm_num))
  have hs35 : (-8873486353/10000000000) ≤ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ≤ (-1758741879/2000000000) := sin_encl2 _ (2163/512) (iadd (-8873486353/10000000000) (-1758741879/2000000000) (imul_py (-441687829/500000000) (-138022487/156250000) pt281.2 hd35.1 (by norm_num)) (imul_nx (-39729773/10000000000) (39729773/10000000000) pt281.1 hd35.2 (by norm_num)) (by norm_num))
  have hr35 : (-1984369/25000000) ≤ rr 35 σ t ∧ rr 35 σ t ≤ (-379074329/5000000000) := imul_px (-1984369/25000000) (-379074329/5000000000) hp35 hc35 (by norm_num)
  have hi35 : (-73960379/500000000) ≤ ii 35 σ t ∧ ii 35 σ t ≤ (-722844141/5000000000) := imul_px (-73960379/500000000) (-722844141/5000000000) hp35 hs35 (by norm_num)
  have hS35 : (-2168019787/500000000) ≤ SR 35 σ t ∧ SR 35 σ t ≤ (-42110610189/10000000000) := SR_step 34 hS34 hr35 (by norm_num)
  have hI35 : (4539600573/5000000000) ≤ SI 35 σ t ∧ SI 35 σ t ≤ (5181172433/5000000000) := SI_step 34 hI34 hi35 (by norm_num)
  have hL36 := logb36
  have hp36 : (2719003/16777216) ≤ (((36:ℕ)):ℝ)^(-σ) ∧ (((36:ℕ)):ℝ)^(-σ) ≤ (344667/2097152) := rpow_mid 36 (by norm_num) rp224 rp225 h1 h2
  have hx36 : (4456269/1048576) ≤ t * Real.log (((36:ℕ)):ℝ) ∧ t * Real.log (((36:ℕ)):ℝ) ≤ (4474035/1048576) := imul_nn (4456269/1048576) (4474035/1048576) hT hL36 (by norm_num)
  have hd36 := dtrig _ (8721/2048) (8883/1048576) (by norm_num) hx36
  have hc36 : (-4462560959/10000000000) ≤ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ≤ (-4310143563/10000000000) := cos_encl2 _ (8721/2048) (isub (-4462560959/10000000000) (-4310143563/10000000000) (imul_py (-4386430961/10000000000) (-4386273561/10000000000) pt282.1 hd36.1 (by norm_num)) (imul_nx (-38064999/5000000000) (38064999/5000000000) pt282.2 hd36.2 (by norm_num)) (by norm_num))
  have hs36 : (-9023773171/10000000000) ≤ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ≤ (-4474565749/5000000000) := sin_encl2 _ (8721/2048) (iadd (-9023773171/10000000000) (-4474565749/5000000000) (imul_py (-8986613569/10000000000) (-89862911/100000000) pt282.2 hd36.1 (by norm_num)) (imul_nx (-18579801/5000000000) (18579801/5000000000) pt282.1 hd36.2 (by norm_num)) (by norm_num))
  have hr36 : (-733422041/10000000000) ≤ rr 36 σ t ∧ rr 36 σ t ≤ (-87315539/1250000000) := imul_px (-733422041/10000000000) (-87315539/1250000000) hp36 hc36 (by norm_num)
  have hi36 : (-1483057417/10000000000) ≤ ii 36 σ t ∧ ii 36 σ t ≤ (-1450342857/10000000000) := imul_px (-1483057417/10000000000) (-1450342857/10000000000) hp36 hs36 (by norm_num)
  have hS36 : (-44093817781/10000000000) ≤ SR 36 σ t ∧ SR 36 σ t ≤ (-42809134501/10000000000) := SR_step 35 hS35 hr36 (by norm_num)
  have hI36 : (7596143729/10000000000) ≤ SI 36 σ t ∧ SI 36 σ t ≤ (8912002009/10000000000) := SI_step 35 hI35 hi36 (by norm_num)
  have hL37 := logb37
  have hp37 : (1340717/8388608) ≤ (((37:ℕ)):ℝ)^(-σ) ∧ (((37:ℕ)):ℝ)^(-σ) ≤ (2719529/16777216) := rpow_mid 37 (by norm_num) rp226 rp227 h1 h2
  have hx37 : (4490341/1048576) ≤ t * Real.log (((37:ℕ)):ℝ) ∧ t * Real.log (((37:ℕ)):ℝ) ≤ (4508571/1048576) := imul_nn (4490341/1048576) (4508571/1048576) hT hL37 (by norm_num)
  have hd37 := dtrig _ (2197/512) (9115/1048576) (by norm_num) hx37
  have hc37 : (-833892869/2000000000) ≤ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ≤ (-1002665599/2500000000) := cos_encl2 _ (2197/512) (isub (-833892869/2000000000) (-1002665599/2500000000) (imul_py (-2045070319/5000000000) (-4089986103/10000000000) pt283.1 hd37.1 (by norm_num)) (imul_nx (-79323707/10000000000) (79323707/10000000000) pt283.2 hd37.2 (by norm_num)) (by norm_num))
  have hs37 : (-9160835329/10000000000) ≤ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ≤ (-9089381487/10000000000) := sin_encl2 _ (2197/512) (iadd (-9160835329/10000000000) (-9089381487/10000000000) (imul_py (-4562640397/5000000000) (-4562468011/5000000000) pt283.2 hd37.1 (by norm_num)) (imul_nx (-7110907/2000000000) (7110907/2000000000) pt283.1 hd37.2 (by norm_num)) (by norm_num))
  have hr37 : (-168963957/2500000000) ≤ rr 37 σ t ∧ rr 37 σ t ≤ (-641007811/10000000000) := imul_px (-168963957/2500000000) (-641007811/10000000000) hp37 hc37 (by norm_num)
  have hi37 : (-742469947/5000000000) ≤ ii 37 σ t ∧ ii 37 σ t ≤ (-90794923/625000000) := imul_px (-742469947/5000000000) (-90794923/625000000) hp37 hs37 (by norm_num)
  have hS37 : (-44769673609/10000000000) ≤ SR 37 σ t ∧ SR 37 σ t ≤ (-5431267789/1250000000) := SR_step 36 hS36 hr37 (by norm_num)
  have hI37 : (1222240767/2000000000) ≤ SI 37 σ t ∧ SI 37 σ t ≤ (7459283241/10000000000) := SI_step 36 hI36 hi37 (by norm_num)
  have hL38 := logb38
  have hp38 : (2645365/16777216) ≤ (((38:ℕ)):ℝ)^(-σ) ∧ (((38:ℕ)):ℝ)^(-σ) ≤ (2683227/16777216) := rpow_mid 38 (by norm_num) rp228 rp229 h1 h2
  have hx38 : (565383/131072) ≤ t * Real.log (((38:ℕ)):ℝ) ∧ t * Real.log (((38:ℕ)):ℝ) ≤ (567673/131072) := imul_nn (565383/131072) (567673/131072) hT hL38 (by norm_num)
  have hd38 := dtrig _ (2213/512) (1145/131072) (by norm_num) hx38
  have hc38 : (-485477229/1250000000) ≤ Real.cos (t * Real.log (((38:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((38:ℕ)):ℝ)) ≤ (-744417431/2000000000) := cos_encl2 _ (2213/512) (isub (-485477229/1250000000) (-744417431/2000000000) (imul_py (-475378131/1250000000) (-3802879939/10000000000) pt284.1 hd38.1 (by norm_num)) (imul_nx (-5049549/625000000) (5049549/625000000) pt284.2 hd38.2 (by norm_num)) (by norm_num))
  have hs38 : (-2320460867/2500000000) ≤ Real.sin (t * Real.log (((38:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((38:ℕ)):ℝ)) ≤ (-9215046733/10000000000) := sin_encl2 _ (2213/512) (iadd (-2320460867/2500000000) (-9215046733/10000000000) (imul_py (-4624310773/5000000000) (-1849653731/2000000000) pt284.2 hd38.1 (by norm_num)) (imul_nx (-16610961/5000000000) (16610961/5000000000) pt284.1 hd38.2 (by norm_num)) (by norm_num))
  have hr38 : (-621149831/10000000000) ≤ rr 38 σ t ∧ rr 38 σ t ≤ (-586883967/10000000000) := imul_px (-621149831/10000000000) (-586883967/10000000000) hp38 hc38 (by norm_num)
  have hi38 : (-1484471143/10000000000) ≤ ii 38 σ t ∧ ii 38 σ t ≤ (-1452992087/10000000000) := imul_px (-1484471143/10000000000) (-1452992087/10000000000) hp38 hs38 (by norm_num)
  have hS38 : (-567385293/125000000) ≤ SR 38 σ t ∧ SR 38 σ t ≤ (-44037026279/10000000000) := SR_step 37 hS37 hr38 (by norm_num)
  have hI38 : (1156683173/2500000000) ≤ SI 38 σ t ∧ SI 38 σ t ≤ (3003145577/5000000000) := SI_step 37 hI37 hi38 (by norm_num)
  have hL39 := logb39
  have hp39 : (652675/4194304) ≤ (((39:ℕ)):ℝ)^(-σ) ∧ (((39:ℕ)):ℝ)^(-σ) ≤ (2648335/16777216) := rpow_mid 39 (by norm_num) rp230 rp231 h1 h2
  have hx39 : (4555805/1048576) ≤ t * Real.log (((39:ℕ)):ℝ) ∧ t * Real.log (((39:ℕ)):ℝ) ≤ (4574179/1048576) := imul_nn (4555805/1048576) (4574179/1048576) hT hL39 (by norm_num)
  have hd39 := dtrig _ (2229/512) (9187/1048576) (by norm_num) hx39
  have hc39 : (-359422831/1000000000) ≤ Real.cos (t * Real.log (((39:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((39:ℕ)):ℝ)) ≤ (-214376789/625000000) := cos_encl2 _ (2229/512) (isub (-359422831/1000000000) (-214376789/625000000) (imul_py (-3512195869/10000000000) (-702412213/2000000000) pt285.1 hd39.1 (by norm_num)) (imul_nx (-82032441/10000000000) (82032441/10000000000) pt285.2 hd39.2 (by norm_num)) (by norm_num))
  have hs39 : (-9393702949/10000000000) ≤ Real.sin (t * Real.log (((39:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((39:ℕ)):ℝ)) ≤ (-233295001/250000000) := sin_encl2 _ (2229/512) (iadd (-9393702949/10000000000) (-233295001/250000000) (imul_py (-374517247/400000000) (-4681285907/5000000000) pt285.2 hd39.1 (by norm_num)) (imul_nx (-15385887/5000000000) (15385887/5000000000) pt285.1 hd39.2 (by norm_num)) (by norm_num))
  have hr39 : (-283679981/5000000000) ≤ rr 39 σ t ∧ rr 39 σ t ≤ (-266873113/5000000000) := imul_px (-283679981/5000000000) (-266873113/5000000000) hp39 hc39 (by norm_num)
  have hi39 : (-1482824821/10000000000) ≤ ii 39 σ t ∧ ii 39 σ t ≤ (-45378749/312500000) := imul_px (-1482824821/10000000000) (-45378749/312500000) hp39 hs39 (by norm_num)
  have hS39 : (-22979091701/5000000000) ≤ SR 39 σ t ∧ SR 39 σ t ≤ (-8914154501/2000000000) := SR_step 38 hS38 hr39 (by norm_num)
  have hI39 : (3143907871/10000000000) ≤ SI 39 σ t ∧ SI 39 σ t ≤ (2277085593/5000000000) := SI_step 38 hI38 hi39 (by norm_num)
  have hL40 := logb40
  have hp40 : (1288675/8388608) ≤ (((40:ℕ)):ℝ)^(-σ) ∧ (((40:ℕ)):ℝ)^(-σ) ≤ (2614763/16777216) := rpow_mid 40 (by norm_num) rp232 rp233 h1 h2
  have hx40 : (2293513/524288) ≤ t * Real.log (((40:ℕ)):ℝ) ∧ t * Real.log (((40:ℕ)):ℝ) ≤ (2302711/524288) := imul_nn (2293513/524288) (2302711/524288) hT hL40 (by norm_num)
  have hd40 := dtrig _ (8977/2048) (4599/524288) (by norm_num) hx40
  have hc40 : (-1657407327/5000000000) ≤ Real.cos (t * Real.log (((40:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((40:ℕ)):ℝ)) ≤ (-3148666839/10000000000) := cos_encl2 _ (8977/2048) (isub (-1657407327/5000000000) (-3148666839/10000000000) (imul_py (-807950729/2500000000) (-3231678577/10000000000) pt286.1 hd40.1 (by norm_num)) (imul_nx (-41505869/5000000000) (41505869/5000000000) pt286.2 hd40.2 (by norm_num)) (by norm_num))
  have hs40 : (-9491723171/10000000000) ≤ Real.sin (t * Real.log (((40:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((40:ℕ)):ℝ)) ≤ (-4717330501/5000000000) := sin_encl2 _ (8977/2048) (iadd (-9491723171/10000000000) (-4717330501/5000000000) (imul_py (-946337413/1000000000) (-9463010043/10000000000) pt286.2 hd40.1 (by norm_num)) (imul_nx (-28349041/10000000000) (28349041/10000000000) pt286.1 hd40.2 (by norm_num)) (by norm_num))
  have hr40 : (-6457757/125000000) ≤ rr 40 σ t ∧ rr 40 σ t ≤ (-96740919/2000000000) := imul_px (-6457757/125000000) (-96740919/2000000000) hp40 hc40 (by norm_num)
  have hi40 : (-369826057/2500000000) ≤ ii 40 σ t ∧ ii 40 σ t ≤ (-724685893/5000000000) := imul_px (-369826057/2500000000) (-724685893/5000000000) hp40 hs40 (by norm_num)
  have hS40 : (-23237401981/5000000000) ≤ SR 40 σ t ∧ SR 40 σ t ≤ (-450544771/100000000) := SR_step 39 hS39 hr40 (by norm_num)
  have hI40 : (1664603643/10000000000) ≤ SI 40 σ t ∧ SI 40 σ t ≤ (15523997/50000000) := SI_step 39 hI39 hi40 (by norm_num)
  have hL41 := logb41
  have hp41 : (1272617/8388608) ≤ (((41:ℕ)):ℝ)^(-σ) ∧ (((41:ℕ)):ℝ)^(-σ) ≤ (2582429/16777216) := rpow_mid 41 (by norm_num) rp234 rp235 h1 h2
  have hx41 : (2308819/524288) ≤ t * Real.log (((41:ℕ)):ℝ) ∧ t * Real.log (((41:ℕ)):ℝ) ≤ (2318125/524288) := imul_nn (2308819/524288) (2318125/524288) hT hL41 (by norm_num)
  have hd41 := dtrig _ (9037/2048) (4653/524288) (by norm_num) hx41
  have hc41 : (-3037999011/10000000000) ≤ Real.cos (t * Real.log (((41:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((41:ℕ)):ℝ)) ≤ (-2868301577/10000000000) := cos_encl2 _ (9037/2048) (isub (-3037999011/10000000000) (-2868301577/10000000000) (imul_py (-1476604223/5000000000) (-1476546071/5000000000) pt287.1 hd41.1 (by norm_num)) (imul_nx (-16958113/2000000000) (16958113/2000000000) pt287.2 hd41.2 (by norm_num)) (by norm_num))
  have hs41 : (-9580190773/10000000000) ≤ Real.sin (t * Real.log (((41:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((41:ℕ)):ℝ)) ≤ (-4763697849/5000000000) := sin_encl2 _ (9037/2048) (iadd (-9580190773/10000000000) (-4763697849/5000000000) (imul_py (-9553981363/10000000000) (-2388401277/2500000000) pt287.2 hd41.1 (by norm_num)) (imul_nx (-2620941/1000000000) (2620941/1000000000) pt287.1 hd41.2 (by norm_num)) (by norm_num))
  have hr41 : (-467623279/10000000000) ≤ rr 41 σ t ∧ rr 41 σ t ≤ (-435143631/10000000000) := imul_px (-467623279/10000000000) (-435143631/10000000000) hp41 hc41 (by norm_num)
  have hi41 : (-1474628597/10000000000) ≤ ii 41 σ t ∧ ii 41 σ t ≤ (-72268997/500000000) := imul_px (-1474628597/10000000000) (-72268997/500000000) hp41 hs41 (by norm_num)
  have hS41 : (-46942427241/10000000000) ≤ SR 41 σ t ∧ SR 41 σ t ≤ (-45489620731/10000000000) := SR_step 40 hS40 hr41 (by norm_num)
  have hI41 : (94987523/5000000000) ≤ SI 41 σ t ∧ SI 41 σ t ≤ (82970973/500000000) := SI_step 40 hI40 hi41 (by norm_num)
  have hL42 := logb42
  have hp42 : (2514277/16777216) ≤ (((42:ℕ)):ℝ)^(-σ) ∧ (((42:ℕ)):ℝ)^(-σ) ≤ (2551261/16777216) := rpow_mid 42 (by norm_num) rp236 rp237 h1 h2
  have hx42 : (2323981/524288) ≤ t * Real.log (((42:ℕ)):ℝ) ∧ t * Real.log (((42:ℕ)):ℝ) ≤ (2333171/524288) := imul_nn (2323981/524288) (2333171/524288) hT hL42 (by norm_num)
  have hd42 := dtrig _ (1137/256) (4595/524288) (by norm_num) hx42
  have hc42 : (-690307197/2500000000) ≤ Real.cos (t * Real.log (((42:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((42:ℕ)):ℝ)) ≤ (-2592237099/10000000000) := cos_encl2 _ (1137/256) (isub (-690307197/2500000000) (-2592237099/10000000000) (imul_py (-2676784347/10000000000) (-133834077/500000000) pt288.1 hd42.1 (by norm_num)) (imul_nx (-84444441/10000000000) (84444441/10000000000) pt288.2 hd42.2 (by norm_num)) (by norm_num))
  have hs42 : (-9658543113/10000000000) ≤ Real.sin (t * Real.log (((42:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((42:ℕ)):ℝ)) ≤ (-9611252959/10000000000) := sin_encl2 _ (1137/256) (iadd (-9658543113/10000000000) (-9611252959/10000000000) (imul_py (-481754153/500000000) (-2408678253/2500000000) pt288.2 hd42.1 (by norm_num)) (imul_nx (-23460053/10000000000) (23460053/10000000000) pt288.1 hd42.2 (by norm_num)) (by norm_num))
  have hr42 : (-209945897/5000000000) ≤ rr 42 σ t ∧ rr 42 σ t ≤ (-194239679/5000000000) := imul_px (-209945897/5000000000) (-194239679/5000000000) hp42 hc42 (by norm_num)
  have hi42 : (-146874573/1000000000) ≤ ii 42 σ t ∧ ii 42 σ t ≤ (-1440367237/10000000000) := imul_px (-146874573/1000000000) (-1440367237/10000000000) hp42 hs42 (by norm_num)
  have hS42 : (-9472463807/2000000000) ≤ SR 42 σ t ∧ SR 42 σ t ≤ (-45878100089/10000000000) := SR_step 41 hS41 hr42 (by norm_num)
  have hI42 : (-319692671/2500000000) ≤ SI 42 σ t ∧ SI 42 σ t ≤ (219052223/10000000000) := SI_step 41 hI41 hi42 (by norm_num)
  have hL43 := logb43
  have hp43 : (2484413/16777216) ≤ (((43:ℕ)):ℝ)^(-σ) ∧ (((43:ℕ)):ℝ)^(-σ) ≤ (2521189/16777216) := rpow_mid 43 (by norm_num) rp238 rp239 h1 h2
  have hx43 : (4676961/1048576) ≤ t * Real.log (((43:ℕ)):ℝ) ∧ t * Real.log (((43:ℕ)):ℝ) ≤ (4695711/1048576) := imul_nn (4676961/1048576) (4695711/1048576) hT hL43 (by norm_num)
  have hd43 := dtrig _ (9153/2048) (9375/1048576) (by norm_num) hx43
  have hc43 : (-498879069/2000000000) ≤ Real.cos (t * Real.log (((43:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((43:ℕ)):ℝ)) ≤ (-580186283/2500000000) := cos_encl2 _ (9153/2048) (isub (-498879069/2000000000) (-580186283/2500000000) (imul_py (-2407618353/10000000000) (-601880531/2500000000) pt289.1 hd43.1 (by norm_num)) (imul_nx (-2711781/312500000) (2711781/312500000) pt289.2 hd43.2 (by norm_num)) (by norm_num))
  have hs43 : (-9727368041/10000000000) ≤ Real.sin (t * Real.log (((43:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((43:ℕ)):ℝ)) ≤ (-302622767/312500000) := sin_encl2 _ (9153/2048) (iadd (-9727368041/10000000000) (-302622767/312500000) (imul_py (-1941168451/2000000000) (-970545433/1000000000) pt289.2 hd43.1 (by norm_num)) (imul_nx (-10762893/5000000000) (10762893/5000000000) pt289.1 hd43.2 (by norm_num)) (by norm_num))
  have hr43 : (-1874221/50000000) ≤ rr 43 σ t ∧ rr 43 σ t ≤ (-343661867/10000000000) := imul_px (-1874221/50000000) (-343661867/10000000000) hp43 hc43 (by norm_num)
  have hi43 : (-45680503/312500000) ≤ ii 43 σ t ∧ ii 43 σ t ≤ (-717010437/5000000000) := imul_px (-45680503/312500000) (-717010437/5000000000) hp43 hs43 (by norm_num)
  have hS43 : (-9547432647/2000000000) ≤ SR 43 σ t ∧ SR 43 σ t ≤ (-11555440489/2500000000) := SR_step 42 hS42 hr43 (by norm_num)
  have hI43 : (-137027339/500000000) ≤ SI 43 σ t ∧ SI 43 σ t ≤ (-1214968651/10000000000) := SI_step 42 hI42 hi43 (by norm_num)
  have hL44 := logb44
  have hp44 : (2455577/16777216) ≤ (((44:ℕ)):ℝ)^(-σ) ∧ (((44:ℕ)):ℝ)^(-σ) ≤ (1246075/8388608) := rpow_mid 44 (by norm_num) rp240 rp241 h1 h2
  have hx44 : (4705603/1048576) ≤ t * Real.log (((44:ℕ)):ℝ) ∧ t * Real.log (((44:ℕ)):ℝ) ≤ (4724413/1048576) := imul_nn (4705603/1048576) (4724413/1048576) hT hL44 (by norm_num)
  have hd44 := dtrig _ (9209/2048) (9405/1048576) (by norm_num) hx44
  have hc44 : (-2228969833/10000000000) ≤ Real.cos (t * Real.log (((44:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((44:ℕ)):ℝ)) ≤ (-2053658613/10000000000) := cos_encl2 _ (9209/2048) (isub (-2228969833/10000000000) (-2053658613/10000000000) (imul_py (-2141357291/10000000000) (-428254231/2000000000) pt290.1 hd44.1 (by norm_num)) (imul_nx (-43806271/5000000000) (43806271/5000000000) pt290.2 hd44.2 (by norm_num)) (by norm_num))
  have hs44 : (-611702853/625000000) ≤ Real.sin (t * Real.log (((44:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((44:ℕ)):ℝ)) ≤ (-9748439753/10000000000) := sin_encl2 _ (9209/2048) (iadd (-611702853/625000000) (-9748439753/10000000000) (imul_py (-9768039157/10000000000) (-2441911561/2500000000) pt290.2 hd44.1 (by norm_num)) (imul_nx (-19206491/10000000000) (19206491/10000000000) pt290.1 hd44.2 (by norm_num)) (by norm_num))
  have hr44 : (-331099461/10000000000) ≤ rr 44 σ t ∧ rr 44 σ t ≤ (-300581267/10000000000) := imul_px (-331099461/10000000000) (-300581267/10000000000) hp44 hc44 (by norm_num)
  have hi44 : (-1453833833/10000000000) ≤ ii 44 σ t ∧ ii 44 σ t ≤ (-285363727/2000000000) := imul_px (-1453833833/10000000000) (-285363727/2000000000) hp44 hs44 (by norm_num)
  have hS44 : (-6008532837/1250000000) ≤ SR 44 σ t ∧ SR 44 σ t ≤ (-46522343223/10000000000) := SR_step 43 hS43 hr44 (by norm_num)
  have hI44 : (-4194380613/10000000000) ≤ SI 44 σ t ∧ SI 44 σ t ≤ (-1320893643/5000000000) := SI_step 43 hI43 hi44 (by norm_num)
  have hL45 := logb45
  have hp45 : (1213857/8388608) ≤ (((45:ℕ)):ℝ)^(-σ) ∧ (((45:ℕ)):ℝ)^(-σ) ≤ (308011/2097152) := rpow_mid 45 (by norm_num) rp242 rp243 h1 h2
  have hx45 : (2366879/524288) ≤ t * Real.log (((45:ℕ)):ℝ) ∧ t * Real.log (((45:ℕ)):ℝ) ≤ (2376289/524288) := imul_nn (2366879/524288) (2376289/524288) hT hL45 (by norm_num)
  have hd45 := dtrig _ (579/128) (4705/524288) (by norm_num) hx45
  have hc45 : (-1966434929/10000000000) ≤ Real.cos (t * Real.log (((45:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((45:ℕ)):ℝ)) ≤ (-7160289/40000000) := cos_encl2 _ (579/128) (isub (-1966434929/10000000000) (-7160289/40000000) (imul_py (-1878291407/10000000000) (-469553943/2500000000) pt291.1 hd45.1 (by norm_num)) (imul_nx (-44071761/5000000000) (44071761/5000000000) pt291.2 hd45.2 (by norm_num)) (by norm_num))
  have hs45 : (-1967774621/2000000000) ≤ Real.sin (t * Real.log (((45:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((45:ℕ)):ℝ)) ≤ (-4902382871/5000000000) := sin_encl2 _ (579/128) (iadd (-1967774621/2000000000) (-4902382871/5000000000) (imul_py (-1227752147/1250000000) (-9821621671/10000000000) pt291.2 hd45.1 (by norm_num)) (imul_nx (-16855929/10000000000) (16855929/10000000000) pt291.1 hd45.2 (by norm_num)) (by norm_num))
  have hr45 : (-144406221/5000000000) ≤ rr 45 σ t ∧ rr 45 σ t ≤ (-259028879/10000000000) := imul_px (-144406221/5000000000) (-259028879/10000000000) hp45 hc45 (by norm_num)
  have hi45 : (-1445046017/10000000000) ≤ ii 45 σ t ∧ ii 45 σ t ≤ (-1418779317/10000000000) := imul_px (-1445046017/10000000000) (-1418779317/10000000000) hp45 hs45 (by norm_num)
  have hS45 : (-24178537569/5000000000) ≤ SR 45 σ t ∧ SR 45 σ t ≤ (-23390686051/5000000000) := SR_step 44 hS44 hr45 (by norm_num)
  have hI45 : (-563942663/1000000000) ≤ SI 45 σ t ∧ SI 45 σ t ≤ (-4060566603/10000000000) := SI_step 44 hI44 hi45 (by norm_num)
  have hL46 := logb46
  have hp46 : (4689/32768) ≤ (((46:ℕ)):ℝ)^(-σ) ∧ (((46:ℕ)):ℝ)^(-σ) ≤ (609237/4194304) := rpow_mid 46 (by norm_num) rp244 rp245 h1 h2
  have hx46 : (4760699/1048576) ≤ t * Real.log (((46:ℕ)):ℝ) ∧ t * Real.log (((46:ℕ)):ℝ) ≤ (4779909/1048576) := imul_nn (4760699/1048576) (4779909/1048576) hT hL46 (by norm_num)
  have hd46 := dtrig _ (9317/2048) (9605/1048576) (by norm_num) hx46
  have hc46 : (-342778591/2000000000) ≤ Real.cos (t * Real.log (((46:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((46:ℕ)):ℝ)) ≤ (-153305451/1000000000) := cos_encl2 _ (9317/2048) (isub (-342778591/2000000000) (-153305451/1000000000) (imul_py (-1623507789/10000000000) (-405859919/2500000000) pt292.1 hd46.1 (by norm_num)) (imul_nx (-45192583/5000000000) (45192583/5000000000) pt292.2 hd46.2 (by norm_num)) (by norm_num))
  have hs46 : (-9882202471/10000000000) ≤ Real.sin (t * Real.log (((46:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((46:ℕ)):ℝ)) ≤ (-1231505713/1250000000) := sin_encl2 _ (9317/2048) (iadd (-9882202471/10000000000) (-1231505713/1250000000) (imul_py (-9867331071/10000000000) (-616682319/625000000) pt292.2 hd46.1 (by norm_num)) (imul_nx (-74357/50000000) (74357/50000000) pt292.1 hd46.2 (by norm_num)) (by norm_num))
  have hr46 : (-124474407/5000000000) ≤ rr 46 σ t ∧ rr 46 σ t ≤ (-27421923/1250000000) := imul_px (-124474407/5000000000) (-27421923/1250000000) hp46 hc46 (by norm_num)
  have hi46 : (-287084741/2000000000) ≤ ii 46 σ t ∧ ii 46 σ t ≤ (-1409797433/10000000000) := imul_px (-287084741/2000000000) (-1409797433/10000000000) hp46 hs46 (by norm_num)
  have hS46 : (-3037876497/625000000) ≤ SR 46 σ t ∧ SR 46 σ t ≤ (-23500373743/5000000000) := SR_step 45 hS45 hr46 (by norm_num)
  have hI46 : (-1414970067/2000000000) ≤ SI 46 σ t ∧ SI 46 σ t ≤ (-1367591009/2500000000) := SI_step 45 hI45 hi46 (by norm_num)
  have hL47 := logb47
  have hp47 : (593673/4194304) ≤ (((47:ℕ)):ℝ)^(-σ) ∧ (((47:ℕ)):ℝ)^(-σ) ≤ (2410681/16777216) := rpow_mid 47 (by norm_num) rp246 rp247 h1 h2
  have hx47 : (2393917/524288) ≤ t * Real.log (((47:ℕ)):ℝ) ∧ t * Real.log (((47:ℕ)):ℝ) ≤ (2403523/524288) := imul_nn (2393917/524288) (2403523/524288) hT hL47 (by norm_num)
  have hd47 := dtrig _ (4685/1024) (4803/524288) (by norm_num) hx47
  have hc47 : (-14583861/100000000) ≤ Real.cos (t * Real.log (((47:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((47:ℕ)):ℝ)) ≤ (-319207597/2500000000) := cos_encl2 _ (4685/1024) (isub (-14583861/100000000) (-319207597/2500000000) (imul_py (-1367636939/10000000000) (-1367579549/10000000000) pt293.1 hd47.1 (by norm_num)) (imul_nx (-90749161/10000000000) (90749161/10000000000) pt293.2 hd47.2 (by norm_num)) (by norm_num))
  have hs47 : (-396742637/400000000) ≤ Real.sin (t * Real.log (((47:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((47:ℕ)):ℝ)) ≤ (-1978618483/2000000000) := sin_encl2 _ (4685/1024) (iadd (-396742637/400000000) (-1978618483/2000000000) (imul_py (-9906037009/10000000000) (-9905621331/10000000000) pt293.2 hd47.1 (by norm_num)) (imul_nx (-3132229/2500000000) (3132229/2500000000) pt293.1 hd47.2 (by norm_num)) (by norm_num))
  have hr47 : (-52388067/2500000000) ≤ rr 47 σ t ∧ rr 47 σ t ≤ (-90362993/5000000000) := imul_px (-52388067/2500000000) (-90362993/5000000000) hp47 hc47 (by norm_num)
  have hi47 : (-285035353/2000000000) ≤ ii 47 σ t ∧ ii 47 σ t ≤ (-280058949/2000000000) := imul_px (-285035353/2000000000) (-280058949/2000000000) hp47 hs47 (by norm_num)
  have hS47 : (-2440778811/500000000) ≤ SR 47 σ t ∧ SR 47 σ t ≤ (-737210523/156250000) := SR_step 46 hS46 hr47 (by norm_num)
  have hI47 : (-85000271/100000000) ≤ SI 47 σ t ∧ SI 47 σ t ≤ (-6870658781/10000000000) := SI_step 46 hI46 hi47 (by norm_num)
  have hL48 := logb48
  have hp48 : (2349439/16777216) ≤ (((48:ℕ)):ℝ)^(-σ) ∧ (((48:ℕ)):ℝ)^(-σ) ≤ (1192621/8388608) := rpow_mid 48 (by norm_num) rp300 rp301 h1 h2
  have hx48 : (2407007/524288) ≤ t * Real.log (((48:ℕ)):ℝ) ∧ t * Real.log (((48:ℕ)):ℝ) ≤ (2416545/524288) := imul_nn (2407007/524288) (2416545/524288) hT hL48 (by norm_num)
  have hd48 := dtrig _ (9421/2048) (4769/524288) (by norm_num) hx48
  have hc48 : (-15136793/125000000) ≤ Real.cos (t * Real.log (((48:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((48:ℕ)):ℝ)) ≤ (-1030119927/10000000000) := cos_encl2 _ (9421/2048) (isub (-15136793/125000000) (-1030119927/10000000000) (imul_py (-1120554863/10000000000) (-140063563/1250000000) pt294.1 hd48.1 (by norm_num)) (imul_nx (-90388577/10000000000) (90388577/10000000000) pt294.2 hd48.2 (by norm_num)) (by norm_num))
  have hs48 : (-2486803061/2500000000) ≤ Real.sin (t * Real.log (((48:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((48:ℕ)):ℝ)) ≤ (-9926415687/10000000000) := sin_encl2 _ (9421/2048) (iadd (-2486803061/2500000000) (-9926415687/10000000000) (imul_py (-9937019513/10000000000) (-4968304209/5000000000) pt294.2 hd48.1 (by norm_num)) (imul_nx (-10192731/10000000000) (10192731/10000000000) pt294.1 hd48.2 (by norm_num)) (by norm_num))
  have hr48 : (-10760103/625000000) ≤ rr 48 σ t ∧ rr 48 σ t ≤ (-28851079/2000000000) := imul_px (-10760103/625000000) (-28851079/2000000000) hp48 hc48 (by norm_num)
  have hi48 : (-1414210107/10000000000) ≤ ii 48 σ t ∧ ii 48 σ t ≤ (-21719847/156250000) := imul_px (-1414210107/10000000000) (-21719847/156250000) hp48 hs48 (by norm_num)
  have hS48 : (-12246934467/2500000000) ≤ SR 48 σ t ∧ SR 48 σ t ≤ (-47325728867/10000000000) := SR_step 47 hS47 hr48 (by norm_num)
  have hI48 : (-9914237207/10000000000) ≤ SI 48 σ t ∧ SI 48 σ t ≤ (-8260728989/10000000000) := SI_step 47 hI47 hi48 (by norm_num)
  have e1 := imul_nx (1455820761/625000000) (24302510583/10000000000) hM hS48 (by norm_num)
  have e2 := imul_px (-472165547/400000000) (-1959341657/2000000000) hT hI48 (by norm_num)
  have e3 := icmul (-32280309/39062500) (-86553237/125000000) (((48:ℕ)):ℝ) (by positivity) hr48 (by norm_num)
  have hPR : (3225234397/10000000000) ≤ PRe 48 σ t ∧ PRe 48 σ t ≤ (3790771669/5000000000) := iadd (3225234397/10000000000) (3790771669/5000000000) (iadd (11488993501/10000000000) (7252901149/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-291630127/50000000) (-28062678289/5000000000) hT hS48 (by norm_num)
  have f2 := imul_nx (4065827549/10000000000) (983678223/2000000000) hM hI48 (by norm_num)
  have f3 := icmul (-4242630321/625000000) (-65159541/9765625) (((48:ℕ)):ℝ) (by positivity) hi48 (by norm_num)
  have hPI : (3478953469/10000000000) ≤ PIm 48 σ t ∧ PIm 48 σ t ≤ (7690901009/10000000000) := isub (3478953469/10000000000) (7690901009/10000000000) (isub (-12648883303/2000000000) (-60191184127/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3225234397/10000000000)^2 ≤ PRe 48 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3478953469/10000000000)^2 ≤ PIm 48 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 48 σ t (129/256) (65/128) (381/320) (1192621/8388608) (3225234397/10000000000) (3478953469/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp48.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx4 (σ t : ℝ) (h1 : (65/128) ≤ σ) (h2 : σ ≤ (131/256)) (h3 : (189/160) ≤ t) (h4 : t ≤ (759/640)) : ZC σ t := by
  refine ⟨41, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (189/160) ≤ t ∧ t ≤ (759/640) := ⟨h3, h4⟩
  have hM : (-63/128) ≤ σ - 1 ∧ σ - 1 ≤ (-125/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2941827/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11799217/16777216) := rpow_mid 2 (by norm_num) rp302 rp303 h1 h2
  have hx2 : (858359/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (861961/1048576) := imul_nn (858359/1048576) (861961/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (105/128) (1801/1048576) (by norm_num) hx2
  have hc2 : (1361471053/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3416244247/5000000000) := cos_encl2 _ (105/128) (isub (1361471053/2000000000) (3416244247/5000000000) (imul_nn (6819916849/10000000000) (681992691/1000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-785099/625000000) (785099/625000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (114091647/156250000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (7325303567/10000000000) := sin_encl2 _ (105/128) (iadd (114091647/156250000) (7325303567/10000000000) (imul_nn (7313579093/10000000000) (3656794941/5000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-2342737/2000000000) (2342737/2000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4774585131/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4805208111/10000000000) := imul_nn (4774585131/10000000000) (4805208111/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (320089233/625000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2575899553/5000000000) := imul_nn (320089233/625000000) (2575899553/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (14774585131/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14805208111/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (320089233/625000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2575899553/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4781211/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (300111/524288) := rpow_mid 3 (by norm_num) rp304 rp305 h1 h2
  have hx3 : (1360737/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1366175/1048576) := imul_nn (1360737/1048576) (1366175/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2663/2048) (2719/1048576) (by norm_num) hx3
  have hc3 : (1323584389/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2697152733/10000000000) := cos_encl2 _ (2663/2048) (isub (1323584389/5000000000) (2697152733/10000000000) (imul_nn (2672156263/10000000000) (20876291/78125000) pt3.1 hd3.1 (by norm_num)) (imul_px (-4997497/2000000000) (4997497/2000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4814701849/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4821647081/5000000000) := sin_encl2 _ (2663/2048) (iadd (4814701849/5000000000) (4821647081/5000000000) (imul_nn (9636332731/10000000000) (9636365129/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-6929033/10000000000) (6929033/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (754396467/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1543894203/10000000000) := imul_nn (754396467/5000000000) (1543894203/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (548842083/1000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2759989409/5000000000) := imul_nn (548842083/1000000000) (2759989409/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (3256675613/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8174551157/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (5304924279/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2667944481/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2063357/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8298249/16777216) := rpow_mid 4 (by norm_num) rp306 rp307 h1 h2
  have hx4 : (1716719/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1723921/1048576) := imul_nn (1716719/1048576) (1723921/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (105/64) (3601/1048576) (by norm_num) hx4
  have hc4 : (-91497189/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-331728577/5000000000) := cos_encl2 _ (105/64) (isub (-91497189/1250000000) (-331728577/5000000000) (imul_py (-697719391/10000000000) (-27908611/400000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-34258121/10000000000) (34258121/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4986587383/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4989012891/5000000000) := sin_encl2 _ (105/64) (iadd (4986587383/5000000000) (4989012891/5000000000) (imul_nn (9975570861/10000000000) (9975629687/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_nx (-479219/2000000000) (479219/2000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-18102323/500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-163191433/5000000000) := imul_px (-18102323/500000000) (-163191433/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (1226557491/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (123381827/250000000) := imul_nn (1226557491/2500000000) (123381827/250000000) hp4 hs4 (by norm_num)
  have hS4 : (3184266321/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2002839931/1250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (7758039261/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3901762751/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1840703/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1852313/4194304) := rpow_mid 5 (by norm_num) rp308 rp309 h1 h2
  have hx5 : (996607/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1000705/524288) := imul_nn (996607/524288) (1000705/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3901/2048) (2049/524288) (by norm_num) hx5
  have hc5 : (-828765609/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-324119337/1000000000) := cos_encl2 _ (3901/2048) (isub (-828765609/2500000000) (-324119337/1000000000) (imul_py (-3278140421/10000000000) (-655623077/2000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-7384403/2000000000) (7384403/2000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4717269523/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4730117087/5000000000) := sin_encl2 _ (3901/2048) (iadd (4717269523/5000000000) (4730117087/5000000000) (imul_nn (1889470107/2000000000) (1889484537/2000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-12811489/10000000000) (12811489/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-366004303/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1422422971/10000000000) := imul_px (-366004303/2500000000) (-1422422971/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (4140420991/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4177883803/10000000000) := imul_nn (4140420991/10000000000) (4177883803/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (14457314393/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (14600296477/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (19656499513/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19784934807/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6706951/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6754063/16777216) := rpow_mid 6 (by norm_num) rp310 rp311 h1 h2
  have hx6 : (2219097/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2228135/1048576) := imul_nn (2219097/1048576) (2228135/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4343/2048) (4519/1048576) (by norm_num) hx6
  have hc6 : (-5261990241/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-5188451399/10000000000) := cos_encl2 _ (4343/2048) (isub (-5261990241/10000000000) (-5188451399/10000000000) (imul_py (-5225245083/10000000000) (-5225196557/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-18372579/5000000000) (18372579/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (340145779/400000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (1068595207/1250000000) := sin_encl2 _ (4343/2048) (iadd (340145779/400000000) (1068595207/1250000000) (imul_nn (341046539/400000000) (266445083/312500000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-22519/10000000) (22519/10000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-423667593/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1037081757/5000000000) := imul_px (-423667593/2000000000) (-1037081757/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (1699731553/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1720752561/5000000000) := imul_nn (1699731553/5000000000) (1720752561/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (3084744107/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (12526132963/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (23055962619/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (23226439929/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6198223/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3122761/8388608) := rpow_mid 7 (by norm_num) rp312 rp313 h1 h2
  have hx7 : (2410263/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2419945/1048576) := imul_nn (2410263/1048576) (2419945/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4717/2048) (4841/1048576) (by norm_num) hx7
  have hc7 : (-840135629/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-6652357883/10000000000) := cos_encl2 _ (4717/2048) (isub (-840135629/1250000000) (-6652357883/10000000000) (imul_py (-6686757089/10000000000) (-3343342913/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-34327943/10000000000) (34327943/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (3702295703/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (7466412653/10000000000) := sin_encl2 _ (4717/2048) (iadd (3702295703/5000000000) (7466412653/10000000000) (imul_nn (929432801/1250000000) (7435541651/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-15435501/5000000000) (15435501/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-500401073/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-153604141/625000000) := imul_px (-500401073/2000000000) (-153604141/625000000) hp7 hc7 (by norm_num)
  have hi7 : (109422943/400000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (555892521/2000000000) := imul_nn (109422943/400000000) (555892521/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (9836971063/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (10068466707/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (12895768097/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (13002951267/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5788841/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5836059/16777216) := rpow_mid 8 (by norm_num) rp314 rp315 h1 h2
  have hx8 : (2575659/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2586325/1048576) := imul_nn (2575659/1048576) (2586325/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (5041/2048) (5333/1048576) (by norm_num) hx8
  have hc8 : (-3903332233/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-309703623/400000000) := cos_encl2 _ (5041/2048) (isub (-3903332233/5000000000) (-309703623/400000000) (imul_py (-3887338899/5000000000) (-7774577243/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-7996667/2500000000) (7996667/2500000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (6249604779/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (1582192323/2500000000) := sin_encl2 _ (5041/2048) (iadd (6249604779/10000000000) (1582192323/2500000000) (imul_nn (1572286591/2500000000) (6289227707/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-7908317/2000000000) (7908317/2000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-135779841/500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2671517477/10000000000) := imul_px (-135779841/500000000) (-2671517477/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (2156374953/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1100750893/5000000000) := imul_nn (2156374953/10000000000) (1100750893/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (7121374243/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (739694923/1000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (27947911147/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (176296277/62500000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1362561/4194304) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5497229/16777216) := rpow_mid 9 (by norm_num) rp316 rp317 h1 h2
  have hx9 : (2721475/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2732349/1048576) := imul_nn (2721475/1048576) (2732349/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (2663/1024) (5437/1048576) (by norm_num) hx9
  have hc9 : (-8598609943/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8545087983/10000000000) := cos_encl2 _ (2663/1024) (isub (-8598609943/10000000000) (-8545087983/10000000000) (imul_py (-8571906579/10000000000) (-8571791347/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-6675841/2500000000) (6675841/2500000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (5105476343/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (5194438429/10000000000) := sin_encl2 _ (2663/1024) (iadd (5105476343/10000000000) (5194438429/10000000000) (imul_nn (514992277/1000000000) (2574996001/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-44446427/10000000000) (44446427/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2817423817/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-86748627/312500000) := imul_px (-2817423817/10000000000) (-86748627/312500000) hp9 hc9 (by norm_num)
  have hi9 : (1658564317/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1702011679/10000000000) := imul_nn (1658564317/10000000000) (1702011679/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (2151975213/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2310496583/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (3700809433/1250000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (29909415999/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5164175/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2605419/8388608) := rpow_mid 10 (by norm_num) rp318 rp319 h1 h2
  have hx10 : (1425787/524288) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (1431685/524288) := imul_nn (1425787/524288) (1431685/524288) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5581/2048) (2949/524288) (by norm_num) hx10
  have hc10 : (-458394037/500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-2280556299/2500000000) := cos_encl2 _ (5581/2048) (isub (-458394037/500000000) (-2280556299/2500000000) (imul_py (-4572562651/5000000000) (-4572490317/5000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-11377719/5000000000) (11377719/5000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (1997036261/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (819402999/2000000000) := sin_encl2 _ (5581/2048) (iadd (1997036261/5000000000) (819402999/2000000000) (imul_nn (4045511759/10000000000) (2022787879/5000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-51439237/10000000000) (51439237/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-711863359/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-140395067/500000000) := imul_px (-711863359/2500000000) (-140395067/500000000) hp10 hc10 (by norm_num)
  have hi10 : (245882147/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (636246247/5000000000) := imul_nn (245882147/2000000000) (636246247/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (145649699/1000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (906545913/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (30835886199/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (31181908493/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4918351/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4964641/16777216) := rpow_mid 11 (by norm_num) rp320 rp321 h1 h2
  have hx11 : (2969595/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2981893/1048576) := imul_nn (2969595/1048576) (2981893/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (1453/512) (6149/1048576) (by norm_num) hx11
  have hc11 : (-1194987027/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-952465813/1000000000) := cos_encl2 _ (1453/512) (isub (-1194987027/1250000000) (-952465813/1000000000) (imul_py (-954235921/1000000000) (-149096799/156250000) pt27.1 hd11.1 (by norm_num)) (imul_px (-8768503/5000000000) (8768503/5000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (1467269691/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (3046506329/10000000000) := sin_encl2 _ (1453/512) (iadd (1467269691/5000000000) (3046506329/10000000000) (imul_nn (598099429/2000000000) (1495274283/5000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-55957763/10000000000) (55957763/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-282892303/1000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-698054013/2500000000) := imul_px (-282892303/1000000000) (-698054013/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (430139741/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (901508941/10000000000) := imul_nn (430139741/5000000000) (901508941/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (-34310651/250000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (-489562113/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (31696165681/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (16041708717/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4704163/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1187513/4194304) := rpow_mid 12 (by norm_num) rp322 rp323 h1 h2
  have hx12 : (3077457/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (3090095/1048576) := imul_nn (3077457/1048576) (3090095/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (6023/2048) (6319/1048576) (by norm_num) hx12
  have hc12 : (-9811335349/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2446783257/2500000000) := cos_encl2 _ (6023/2048) (isub (-9811335349/10000000000) (-2446783257/2500000000) (imul_py (-9799323157/10000000000) (-489957261/500000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-375381/312500000) (375381/312500000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (241776959/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (513089641/2500000000) := sin_encl2 _ (6023/2048) (iadd (241776959/1250000000) (513089641/2500000000) (imul_nn (99663451/500000000) (15572697/78125000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-14763337/2500000000) (14763337/2500000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-347229489/1250000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2744213883/10000000000) := imul_px (-347229489/1250000000) (-2744213883/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (542334663/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (36317147/625000000) := imul_nn (542334663/10000000000) (36317147/625000000) hp12 hs12 (by norm_num)
  have hS12 : (-64847843/156250000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-3723338109/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (4029812543/1250000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (16332245893/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (282211/1048576) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2280425/8388608) := rpow_mid 13 (by norm_num) rp324 rp325 h1 h2
  have hx13 : (24817/8192) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (24919/8192) := imul_nn (24817/8192) (24919/8192) hT hL13 (by norm_num)
  have hd13 := dtrig _ (6217/2048) (51/8192) (by norm_num) hx13
  have hc13 : (-9950511017/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1987430239/2000000000) := cos_encl2 _ (6217/2048) (isub (-9950511017/10000000000) (-1987430239/2000000000) (imul_py (-4971963729/5000000000) (-4971867377/5000000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-6583559/10000000000) (6583559/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (124446619/1250000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (1119406997/10000000000) := sin_encl2 _ (6217/2048) (iadd (124446619/1250000000) (1119406997/10000000000) (imul_nn (1057479727/10000000000) (528750111/5000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-2476271/400000000) (2476271/400000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-338128121/1250000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1337229431/5000000000) := imul_px (-338128121/1250000000) (-1337229431/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (133972949/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (304308379/10000000000) := imul_nn (133972949/5000000000) (304308379/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-171382173/250000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-6397796971/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (16253223121/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (6593760033/2000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1086837/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4392401/16777216) := rpow_mid 14 (by norm_num) rp326 rp327 h1 h2
  have hx14 : (3268739/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3281789/1048576) := imul_nn (3268739/1048576) (3281789/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (6397/2048) (6525/1048576) (by norm_num) hx14
  have hc14 : (-9999493287/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-999705249/1000000000) := cos_encl2 _ (6397/2048) (isub (-9999493287/10000000000) (-999705249/1000000000) (imul_py (-9998369679/10000000000) (-4999088049/5000000000) pt36.1 hd14.1 (by norm_num)) (imul_px (-140451/1250000000) (140451/1250000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (118344559/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (121391133/5000000000) := sin_encl2 _ (6397/2048) (iadd (118344559/10000000000) (121391133/5000000000) (imul_nn (705319/39062500) (180565161/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-12443421/2000000000) (12443421/2000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-163621397/625000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-2590457567/10000000000) := imul_px (-163621397/625000000) (-2590457567/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (15332847/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (63562219/10000000000) := imul_nn (15332847/5000000000) (63562219/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-1184153659/1250000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-4494127269/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (254196187/78125000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (2064522649/625000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4196543/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (530147/2097152) := rpow_mid 15 (by norm_num) rp328 rp329 h1 h2
  have hx15 : (104811/32768) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (105237/32768) := imul_nn (104811/32768) (105237/32768) hT hL15 (by norm_num)
  have hd15 := dtrig _ (1641/512) (213/32768) (by norm_num) hx15
  have hc15 : (-9983978683/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-9975519961/10000000000) := cos_encl2 _ (1641/512) (isub (-9983978683/10000000000) (-9975519961/10000000000) (imul_py (-9979854743/10000000000) (-9979643901/10000000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-206197/500000000) (206197/500000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (-136582/1953125) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-569543449/10000000000) := sin_encl2 _ (1641/512) (iadd (-136582/1953125) (-569543449/10000000000) (imul_py (-634428347/10000000000) (-317207471/5000000000) pt39.2 hd15.1 (by norm_num)) (imul_nx (-64871493/10000000000) (64871493/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-12619439/50000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-2495211271/10000000000) := imul_px (-12619439/50000000) (-2495211271/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-176778657/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-14246187/1000000000) := imul_px (-176778657/10000000000) (-14246187/1000000000) hp15 hs15 (by norm_num)
  have hS15 : (-749819817/625000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-11483465809/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (32360333279/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (16444950257/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4060213/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (4104431/16777216) := rpow_mid 16 (by norm_num) rp330 rp331 h1 h2
  have hx16 : (858553/262144) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (862023/262144) := imul_nn (858553/262144) (862023/262144) hT hL16 (by norm_num)
  have hd16 := dtrig _ (6721/2048) (1735/262144) (by norm_num) hx16
  have hc16 : (-9911201849/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-4946247281/5000000000) := cos_encl2 _ (6721/2048) (isub (-9911201849/10000000000) (-4946247281/5000000000) (imul_py (-2475489161/2500000000) (-9901739767/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_nx (-1849041/2000000000) (1849041/2000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-1462409259/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-1331306467/10000000000) := sin_encl2 _ (6721/2048) (iadd (-1462409259/10000000000) (-1331306467/10000000000) (imul_py (-1396873161/10000000000) (-279368513/2000000000) pt42.2 hd16.1 (by norm_num)) (imul_nx (-32768049/5000000000) (32768049/5000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-2424707659/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-2394058407/10000000000) := imul_px (-2424707659/10000000000) (-2394058407/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (-357768411/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-322186221/10000000000) := imul_px (-357768411/10000000000) (-322186221/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (-14421824731/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-1734690527/1250000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (8000641217/2500000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (32567714293/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (984047/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1989999/8388608) := rpow_mid 17 (by norm_num) rp332 rp333 h1 h2
  have hx17 : (438663/131072) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (440441/131072) := imul_nn (438663/131072) (440441/131072) hT hL17 (by norm_num)
  have hd17 := dtrig _ (1717/512) (889/131072) (by norm_num) hx17
  have hc17 : (-9790548837/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-488089559/500000000) := cos_encl2 _ (1717/512) (isub (-9790548837/10000000000) (-488089559/500000000) (imul_py (-9776282443/10000000000) (-4888028787/5000000000) pt45.1 hd17.1 (by norm_num)) (imul_nx (-7133197/5000000000) (7133197/5000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-1084855167/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-2037046059/10000000000) := sin_encl2 _ (1717/512) (iadd (-1084855167/5000000000) (-2037046059/10000000000) (imul_py (-525850597/2500000000) (-420670801/2000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-33153973/5000000000) (33153973/5000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-580644083/2500000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-2290263491/10000000000) := imul_px (-580644083/2500000000) (-2290263491/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (-41177/800000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-477921739/10000000000) := imul_px (-41177/800000) (-477921739/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (-16744401063/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-16167787707/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1967990773/625000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (16044896277/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (1911363/8388608) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (483267/2097152) := rpow_mid 18 (by norm_num) rp334 rp335 h1 h2
  have hx18 : (1789917/524288) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1797155/524288) := imul_nn (1789917/524288) (1797155/524288) hT hL18 (by norm_num)
  have hd18 := dtrig _ (3503/1024) (3619/524288) (by norm_num) hx18
  have hc18 : (-4815750251/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9593211639/10000000000) := cos_encl2 _ (3503/1024) (isub (-4815750251/5000000000) (-9593211639/10000000000) (imul_py (-9612470573/10000000000) (-300382549/312500000) pt48.1 hd18.1 (by norm_num)) (imul_nx (-19029929/10000000000) (19029929/10000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-2823235969/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-2690466389/10000000000) := sin_encl2 _ (3503/1024) (iadd (-2823235969/10000000000) (-2690466389/10000000000) (imul_py (-2756884019/10000000000) (-2756818339/10000000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-1327039/200000000) (1327039/200000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-221947973/1000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-2185834619/10000000000) := imul_px (-221947973/1000000000) (-2185834619/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (-325292773/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-613028753/10000000000) := imul_px (-325292773/5000000000) (-613028753/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (-18963880793/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-9176811163/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (15418633411/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (31476763801/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3718411/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3761431/16777216) := rpow_mid 19 (by norm_num) rp336 rp337 h1 h2
  have hx19 : (3646743/1048576) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (3661545/1048576) := imul_nn (3646743/1048576) (3661545/1048576) hT hL19 (by norm_num)
  have hd19 := dtrig _ (7137/2048) (7401/1048576) (by norm_num) hx19
  have hc19 : (-4720172317/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-293518721/312500000) := cos_encl2 _ (7137/2048) (isub (-4720172317/5000000000) (-293518721/312500000) (imul_py (-9416589131/10000000000) (-376654183/400000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-23755503/10000000000) (23755503/10000000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-429018833/1250000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-65982791/200000000) := sin_encl2 _ (7137/2048) (iadd (-429018833/1250000000) (-65982791/200000000) (imul_py (-134627481/400000000) (-3365603189/10000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-66463639/10000000000) (66463639/10000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-529128387/2500000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1040862313/5000000000) := imul_px (-529128387/2500000000) (-1040862313/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (-769483919/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-182800841/2500000000) := imul_px (-769483919/10000000000) (-182800841/2500000000) hp19 hs19 (by norm_num)
  have hS19 : (-21080394341/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-2554418369/1250000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (30067782903/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (30745560437/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3622081/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3664721/16777216) := rpow_mid 20 (by norm_num) rp338 rp339 h1 h2
  have hx20 : (3710605/1048576) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (3725683/1048576) := imul_nn (3710605/1048576) (3725683/1048576) hT hL20 (by norm_num)
  have hd20 := dtrig _ (3631/1024) (7539/1048576) (by norm_num) hx20
  have hc20 : (-1844408037/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-9165236387/10000000000) := cos_encl2 _ (3631/1024) (isub (-1844408037/2000000000) (-9165236387/10000000000) (imul_py (-9193757099/10000000000) (-9193519473/10000000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-14141543/5000000000) (14141543/5000000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-3999906921/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-3867603601/10000000000) := sin_encl2 _ (3631/1024) (iadd (-3999906921/10000000000) (-3867603601/10000000000) (imul_py (-3933806099/10000000000) (-3933704423/10000000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-33050411/5000000000) (33050411/5000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-1007205377/5000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-247338627/1250000000) := imul_px (-1007205377/5000000000) (-247338627/1250000000) hp20 hc20 (by norm_num)
  have hi20 : (-436858621/5000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-834987969/10000000000) := imul_px (-436858621/5000000000) (-834987969/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-4618961019/2000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-700439249/312500000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (29194065661/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (7477643117/2500000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3532769/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1787519/8388608) := rpow_mid 21 (by norm_num) rp340 rp341 h1 h2
  have hx21 : (1885519/524288) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1893041/524288) := imul_nn (1885519/524288) (1893041/524288) hT hL21 (by norm_num)
  have hd21 := dtrig _ (1845/512) (3761/524288) (by norm_num) hx21
  have hc21 : (-4491970877/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-35679083/40000000) := cos_encl2 _ (1845/512) (isub (-4491970877/5000000000) (-35679083/40000000) (imul_py (-8951971419/10000000000) (-1790348217/2000000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-6394067/2000000000) (6394067/2000000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-904184199/2000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4392371703/10000000000) := sin_encl2 _ (1845/512) (iadd (-904184199/2000000000) (-4392371703/10000000000) (imul_py (-891340737/2000000000) (-4456589013/10000000000) pt57.2 hd21.1 (by norm_num)) (imul_nx (-6421731/1000000000) (6421731/1000000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-1914377997/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-1878231143/10000000000) := imul_px (-1914377997/10000000000) (-1878231143/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-963357947/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-184979851/2000000000) := imul_px (-963357947/10000000000) (-184979851/2000000000) hp21 hs21 (by norm_num)
  have hS21 : (-6252295773/2500000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-24292287111/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (14115353857/5000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (28985673213/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3449663/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (1745787/8388608) := rpow_mid 22 (by norm_num) rp342 rp343 h1 h2
  have hx22 : (3828659/1048576) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (3844173/1048576) := imul_nn (3828659/1048576) (3844173/1048576) hT hL22 (by norm_num)
  have hd22 := dtrig _ (7493/2048) (7757/1048576) (by norm_num) hx22
  have hc22 : (-8729142029/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-865576207/1000000000) := cos_encl2 _ (7493/2048) (isub (-8729142029/10000000000) (-865576207/1000000000) (imul_py (-271642843/312500000) (-8692333123/10000000000) pt60.1 hd22.1 (by norm_num)) (imul_nx (-36571053/10000000000) (36571053/10000000000) pt60.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-1001581507/2000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-2439581519/5000000000) := sin_encl2 _ (7493/2048) (iadd (-1001581507/2000000000) (-2439581519/5000000000) (imul_py (-2471801461/5000000000) (-4943467651/10000000000) pt60.2 hd22.1 (by norm_num)) (imul_nx (-64304613/10000000000) (64304613/10000000000) pt60.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-1816656909/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-889881317/5000000000) := imul_px (-1816656909/10000000000) (-889881317/5000000000) hp22 hc22 (by norm_num)
  have hi22 : (-1042215809/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1003233683/10000000000) := imul_px (-1042215809/10000000000) (-1003233683/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-26825840001/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-5214409949/2000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (5437698381/2000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (2798243953/1000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (210755/1048576) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (3413641/16777216) := rpow_mid 23 (by norm_num) rp344 rp345 h1 h2
  have hx23 : (3883269/1048576) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (3899131/1048576) := imul_nn (3883269/1048576) (3899131/1048576) hT hL23 (by norm_num)
  have hd23 := dtrig _ (475/128) (7931/1048576) (by norm_num) hx23
  have hc23 : (-4231658599/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-838152861/1000000000) := cos_encl2 _ (475/128) (isub (-4231658599/5000000000) (-838152861/1000000000) (imul_py (-2105635841/2500000000) (-2105575611/2500000000) pt63.1 hd23.1 (by norm_num)) (imul_nx (-20386917/5000000000) (20386917/5000000000) pt63.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-272725413/500000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-665868089/1250000000) := sin_encl2 _ (475/128) (iadd (-272725413/500000000) (-665868089/1250000000) (imul_py (-2695401793/5000000000) (-2695324693/5000000000) pt63.2 hd23.1 (by norm_num)) (imul_nx (-31852337/5000000000) (31852337/5000000000) pt63.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-215252687/1250000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-1684617101/10000000000) := imul_px (-215252687/1250000000) (-1684617101/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-554911287/5000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-1070671303/10000000000) := imul_px (-554911287/5000000000) (-1070671303/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (-28547861497/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-13878333423/5000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (26078669331/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (26911768227/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3299435/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (208791/1048576) := rpow_mid 24 (by norm_num) rp346 rp347 h1 h2
  have hx24 : (1968217/524288) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (1976231/524288) := imul_nn (1968217/524288) (1976231/524288) hT hL24 (by norm_num)
  have hd24 := dtrig _ (963/256) (4007/524288) (by norm_num) hx24
  have hc24 : (-8182466723/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (-8093399273/10000000000) := cos_encl2 _ (963/256) (isub (-8182466723/10000000000) (-8093399273/10000000000) (imul_py (-4069025919/5000000000) (-4068907079/5000000000) pt66.1 hd24.1 (by norm_num)) (imul_nx (-8882977/2000000000) (8882977/2000000000) pt66.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24 : (-2936787447/5000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (-5749011041/10000000000) := sin_encl2 _ (963/256) (iadd (-2936787447/5000000000) (-5749011041/10000000000) (imul_py (-5811377831/10000000000) (-726401013/1250000000) pt66.2 hd24.1 (by norm_num)) (imul_nx (-62197063/10000000000) (62197063/10000000000) pt66.1 hd24.2 (by norm_num)) (by norm_num))
  have hr24 : (-325856287/2000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (-99478829/625000000) := imul_px (-325856287/2000000000) (-99478829/625000000) hp24 hc24 (by norm_num)
  have hi24 : (-584769047/5000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (-1130610003/10000000000) := imul_px (-584769047/5000000000) (-1130610003/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (-7544285733/2500000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (-2934832811/1000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (24909131237/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (1611322389/625000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (3231227/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (3272117/16777216) := rpow_mid 25 (by norm_num) rp348 rp349 h1 h2
  have hx25 : (3986997/1048576) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (4003275/1048576) := imul_nn (3986997/1048576) (4003275/1048576) hT hL25 (by norm_num)
  have hd25 := dtrig _ (7803/2048) (8139/1048576) (by norm_num) hx25
  have hc25 : (-1579168199/2000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (-7799390057/10000000000) := cos_encl2 _ (7803/2048) (isub (-1579168199/2000000000) (-7799390057/10000000000) (imul_py (-7847733729/10000000000) (-7847497323/10000000000) pt69.1 hd25.1 (by norm_num)) (imul_nx (-24053633/5000000000) (24053633/5000000000) pt69.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25 : (-3129371017/5000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (-6136727811/10000000000) := sin_encl2 _ (7803/2048) (iadd (-3129371017/5000000000) (-6136727811/10000000000) (imul_py (-247913131/400000000) (-619764157/1000000000) pt69.2 hd25.1 (by norm_num)) (imul_nx (-60913759/10000000000) (60913759/10000000000) pt69.1 hd25.2 (by norm_num)) (by norm_num))
  have hr25 : (-153995249/1000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (-3755331/25000000) := imul_px (-153995249/1000000000) (-3755331/25000000) hp25 hc25 (by norm_num)
  have hi25 : (-30516589/250000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (-1181910073/10000000000) := imul_px (-30516589/250000000) (-1181910073/10000000000) hp25 hs25 (by norm_num)
  have hS25 : (-15858547711/5000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (-3085046051/1000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (23688467677/10000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (24599248151/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (3167023/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (400949/2097152) := rpow_mid 26 (by norm_num) rp350 rp351 h1 h2
  have hx26 : (4035577/1048576) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (4051975/1048576) := imul_nn (4035577/1048576) (4051975/1048576) hT hL26 (by norm_num)
  have hd26 := dtrig _ (3949/1024) (8199/1048576) (by norm_num) hx26
  have hc26 : (-3801576751/5000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-1500082457/2000000000) := cos_encl2 _ (3949/1024) (isub (-3801576751/5000000000) (-1500082457/2000000000) (imul_py (-1887974581/2500000000) (-7551667463/10000000000) pt72.1 hd26.1 (by norm_num)) (imul_nx (-25627589/5000000000) (25627589/5000000000) pt72.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26 : (-1322822231/2000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (-259832461/400000000) := sin_encl2 _ (3949/1024) (iadd (-1322822231/2000000000) (-259832461/400000000) (imul_py (-3277530767/5000000000) (-3277430573/5000000000) pt72.2 hd26.1 (by norm_num)) (imul_nx (-59049621/10000000000) (59049621/10000000000) pt72.1 hd26.2 (by norm_num)) (by norm_num))
  have hr26 : (-363406753/2500000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-1415847433/10000000000) := imul_px (-363406753/2500000000) (-1415847433/10000000000) hp26 hc26 (by norm_num)
  have hi26 : (-252906919/2000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (-122620967/1000000000) := imul_px (-252906919/2000000000) (-122620967/1000000000) hp26 hs26 (by norm_num)
  have hS26 : (-16585361217/5000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (-32266307943/10000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (11211966541/5000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (23373038481/10000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (1553223/8388608) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (196669/1048576) := rpow_mid 27 (by norm_num) rp352 rp353 h1 h2
  have hx27 : (1020553/262144) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (1024631/262144) := imul_nn (1020553/262144) (1024631/262144) hT hL27 (by norm_num)
  have hd27 := dtrig _ (7989/2048) (2039/262144) (by norm_num) hx27
  have hc27 : (-913352579/1250000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-1439902159/2000000000) := cos_encl2 _ (7989/2048) (isub (-913352579/1250000000) (-1439902159/2000000000) (imul_py (-362663771/500000000) (-7253056007/10000000000) pt75.1 hd27.1 (by norm_num)) (imul_nx (-13386303/2500000000) (13386303/2500000000) pt75.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27 : (-867557049/1250000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (-6827413763/10000000000) := sin_encl2 _ (7989/2048) (iadd (-867557049/1250000000) (-6827413763/10000000000) (imul_py (-6884039199/10000000000) (-1720957739/2500000000) pt75.2 hd27.1 (by norm_num)) (imul_nx (-56417193/10000000000) (56417193/10000000000) pt75.1 hd27.2 (by norm_num)) (by norm_num))
  have hr27 : (-1370453937/10000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-1333051413/10000000000) := imul_px (-1370453937/10000000000) (-1333051413/10000000000) hp27 hc27 (by norm_num)
  have hi27 : (-1301739329/10000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (-316038611/2500000000) := imul_px (-1301739329/10000000000) (-316038611/2500000000) hp27 hs27 (by norm_num)
  have hS27 : (-34541176371/10000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (-8399839839/2500000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (21122193753/10000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (22108884037/10000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (1524585/8388608) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (772281/4194304) := rpow_mid 28 (by norm_num) rp354 rp355 h1 h2
  have hx28 : (4127099/1048576) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (4143749/1048576) := imul_nn (4127099/1048576) (4143749/1048576) hT hL28 (by norm_num)
  have hd28 := dtrig _ (8077/2048) (8325/1048576) (by norm_num) hx28
  have hc28 : (-7007950913/10000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-861697001/1250000000) := cos_encl2 _ (8077/2048) (isub (-7007950913/10000000000) (-861697001/1250000000) (imul_py (-1390174599/2000000000) (-3475326963/5000000000) pt78.1 hd28.1 (by norm_num)) (imul_nx (-28538959/5000000000) (28538959/5000000000) pt78.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28 : (-7244438747/10000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (-1426768299/2000000000) := sin_encl2 _ (8077/2048) (iadd (-7244438747/10000000000) (-1426768299/2000000000) (imul_py (-1797313353/2500000000) (-718902683/1000000000) pt78.2 hd28.1 (by norm_num)) (imul_nx (-11037067/2000000000) (11037067/2000000000) pt78.1 hd28.2 (by norm_num)) (by norm_num))
  have hr28 : (-645173471/5000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-1252870867/10000000000) := imul_px (-645173471/5000000000) (-1252870867/10000000000) hp28 hc28 (by norm_num)
  have hi28 : (-666945267/5000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (-324134461/2500000000) := imul_px (-666945267/5000000000) (-324134461/2500000000) hp28 hs28 (by norm_num)
  have hS28 : (-35831523313/10000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (-34852230223/10000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (19788303219/10000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (20812346193/10000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (2994905/16777216) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (758641/4194304) := rpow_mid 29 (by norm_num) rp356 rp357 h1 h2
  have hx29 : (2085251/524288) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (2093693/524288) := imul_nn (2085251/524288) (2093693/524288) hT hL29 (by norm_num)
  have hd29 := dtrig _ (4081/1024) (4221/524288) (by norm_num) hx29
  have hc29 : (-3353371447/5000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-3293111563/5000000000) := cos_encl2 _ (4081/1024) (isub (-3353371447/5000000000) (-3293111563/5000000000) (imul_py (-3323295357/5000000000) (-3323187653/5000000000) pt81.1 hd29.1 (by norm_num)) (imul_nx (-3007609/500000000) (3007609/500000000) pt81.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29 : (-1504995803/2000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (-7417714551/10000000000) := sin_encl2 _ (4081/1024) (iadd (-1504995803/2000000000) (-7417714551/10000000000) (imul_py (-3735733927/5000000000) (-466951607/625000000) pt81.2 hd29.1 (by norm_num)) (imul_nx (-53511161/10000000000) (53511161/10000000000) pt81.1 hd29.2 (by norm_num)) (by norm_num))
  have hr29 : (-303269037/2500000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-1175708327/10000000000) := imul_px (-303269037/2500000000) (-1175708327/10000000000) hp29 hc29 (by norm_num)
  have hi29 : (-1361073877/10000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (-331034517/2500000000) := imul_px (-1361073877/10000000000) (-331034517/2500000000) hp29 hs29 (by norm_num)
  have hS29 : (-37044599461/10000000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (-720558771/200000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (9213614671/5000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (31181133/16000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (2943397/16777216) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (2982769/16777216) := rpow_mid 30 (by norm_num) rp358 rp359 h1 h2
  have hx30 : (2106413/524288) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (2115027/524288) := imul_nn (2106413/524288) (2115027/524288) hT hL30 (by norm_num)
  have hd30 := dtrig _ (8245/2048) (4307/524288) (by norm_num) hx30
  have hc30 : (-1280391357/2000000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-784332967/1250000000) := cos_encl2 _ (8245/2048) (isub (-1280391357/2000000000) (-784332967/1250000000) (imul_py (-6338417199/10000000000) (-3169101661/5000000000) pt84.1 hd30.1 (by norm_num)) (imul_nx (-31769793/5000000000) (31769793/5000000000) pt84.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30 : (-3893348799/5000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-7682297041/10000000000) := sin_encl2 _ (8245/2048) (iadd (-3893348799/5000000000) (-7682297041/10000000000) (imul_py (-3867313907/5000000000) (-309374673/400000000) pt84.2 hd30.1 (by norm_num)) (imul_nx (-6508723/1250000000) (6508723/1250000000) pt84.1 hd30.2 (by norm_num)) (by norm_num))
  have hr30 : (-569091983/5000000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-1100827837/10000000000) := imul_px (-569091983/5000000000) (-1100827837/10000000000) hp30 hc30 (by norm_num)
  have hi30 : (-346093181/2500000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-1347783211/10000000000) := imul_px (-346093181/2500000000) (-1347783211/10000000000) hp30 hs30 (by norm_num)
  have hS30 : (-38182783427/10000000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-37128766387/10000000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (8521428309/5000000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (9070212457/5000000000) := SI_step 29 hI29 hi30 (by norm_num)
  have hL31 := logb31
  have hp31 : (1447211/8388608) ≤ (((31:ℕ)):ℝ)^(-σ) ∧ (((31:ℕ)):ℝ)^(-σ) ≤ (1466757/8388608) := rpow_mid 31 (by norm_num) rp360 rp361 h1 h2
  have hx31 : (16615/4096) ≤ t * Real.log (((31:ℕ)):ℝ) ∧ t * Real.log (((31:ℕ)):ℝ) ≤ (16681/4096) := imul_nn (16615/4096) (16681/4096) hT hL31 (by norm_num)
  have hd31 := dtrig _ (2081/512) (33/4096) (by norm_num) hx31
  have hc31 : (-6099656973/10000000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ≤ (-298549243/500000000) := cos_encl2 _ (2081/512) (isub (-6099656973/10000000000) (-298549243/500000000) (imul_py (-754427357/1250000000) (-6035222977/10000000000) pt87.1 hd31.1 (by norm_num)) (imul_nx (-64238117/10000000000) (64238117/10000000000) pt87.2 hd31.2 (by norm_num)) (by norm_num))
  have hs31 : (-8021938141/10000000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ≤ (-3962214483/5000000000) := sin_encl2 _ (2081/512) (iadd (-8021938141/10000000000) (-3962214483/5000000000) (imul_py (-398665647/500000000) (-7973054167/10000000000) pt87.2 hd31.1 (by norm_num)) (imul_nx (-48625201/10000000000) (48625201/10000000000) pt87.1 hd31.2 (by norm_num)) (by norm_num))
  have hr31 : (-1066531487/10000000000) ≤ rr 31 σ t ∧ rr 31 σ t ≤ (-4120481/40000000) := imul_px (-1066531487/10000000000) (-4120481/40000000) hp31 hc31 (by norm_num)
  have hi31 : (-1402644387/10000000000) ≤ ii 31 σ t ∧ ii 31 σ t ≤ (-1367130371/10000000000) := imul_px (-1402644387/10000000000) (-1367130371/10000000000) hp31 hs31 (by norm_num)
  have hS31 : (-19624657457/5000000000) ≤ SR 31 σ t ∧ SR 31 σ t ≤ (-38158886637/10000000000) := SR_step 30 hS30 hr31 (by norm_num)
  have hI31 : (15640212231/10000000000) ≤ SI 31 σ t ∧ SI 31 σ t ≤ (16773294543/10000000000) := SI_step 30 hI30 hi31 (by norm_num)
  have hL32 := logb32
  have hp32 : (2847777/16777216) ≤ (((32:ℕ)):ℝ)^(-σ) ∧ (((32:ℕ)):ℝ)^(-σ) ≤ (1443299/8388608) := rpow_mid 32 (by norm_num) rp362 rp363 h1 h2
  have hx32 : (4292765/1048576) ≤ t * Real.log (((32:ℕ)):ℝ) ∧ t * Real.log (((32:ℕ)):ℝ) ≤ (4309859/1048576) := imul_nn (4292765/1048576) (4309859/1048576) hT hL32 (by norm_num)
  have hd32 := dtrig _ (8401/2048) (8547/1048576) (by norm_num) hx32
  have hc32 : (-1449560119/2500000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ≤ (-5664461757/10000000000) := cos_encl2 _ (8401/2048) (isub (-1449560119/2500000000) (-5664461757/10000000000) (imul_py (-1432861579/2500000000) (-5731255917/10000000000) pt90.1 hd32.1 (by norm_num)) (imul_nx (-834927/125000000) (834927/125000000) pt90.2 hd32.2 (by norm_num)) (by norm_num))
  have hs32 : (-1030157451/1250000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ≤ (-8147552723/10000000000) := sin_encl2 _ (8401/2048) (iadd (-1030157451/1250000000) (-8147552723/10000000000) (imul_py (-8194542277/10000000000) (-4097135027/5000000000) pt90.2 hd32.1 (by norm_num)) (imul_nx (-46717331/10000000000) (46717331/10000000000) pt90.1 hd32.2 (by norm_num)) (by norm_num))
  have hr32 : (-997614227/10000000000) ≤ rr 32 σ t ∧ rr 32 σ t ≤ (-96148991/1000000000) := imul_px (-997614227/10000000000) (-96148991/1000000000) hp32 hc32 (by norm_num)
  have hi32 : (-56717881/400000000) ≤ ii 32 σ t ∧ ii 32 σ t ≤ (-1382971599/10000000000) := imul_px (-56717881/400000000) (-1382971599/10000000000) hp32 hs32 (by norm_num)
  have hS32 : (-40246929141/10000000000) ≤ SR 32 σ t ∧ SR 32 σ t ≤ (-39120376547/10000000000) := SR_step 31 hS31 hr32 (by norm_num)
  have hI32 : (7111132603/5000000000) ≤ SI 32 σ t ∧ SI 32 σ t ≤ (60118449/39062500) := SI_step 31 hI31 hi32 (by norm_num)
  have hL33 := logb33
  have hp33 : (1401643/8388608) ≤ (((33:ℕ)):ℝ)^(-σ) ∧ (((33:ℕ)):ℝ)^(-σ) ≤ (1420921/8388608) := rpow_mid 33 (by norm_num) rp364 rp365 h1 h2
  have hx33 : (33835/8192) ≤ t * Real.log (((33:ℕ)):ℝ) ∧ t * Real.log (((33:ℕ)):ℝ) ≤ (33973/8192) := imul_nn (33835/8192) (33973/8192) hT hL33 (by norm_num)
  have hd33 := dtrig _ (2119/512) (69/8192) (by norm_num) hx33
  have hc33 : (-5498320111/10000000000) ≤ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ≤ (-5356642323/10000000000) := cos_encl2 _ (2119/512) (isub (-5498320111/10000000000) (-5356642323/10000000000) (imul_py (-2713788741/5000000000) (-678423119/1250000000) pt93.1 hd33.1 (by norm_num)) (imul_nx (-70742629/10000000000) (70742629/10000000000) pt93.2 hd33.2 (by norm_num)) (by norm_num))
  have hs33 : (-527788039/625000000) ≤ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ≤ (-1670575867/2000000000) := sin_encl2 _ (2119/512) (iadd (-527788039/625000000) (-1670575867/2000000000) (imul_py (-524930809/625000000) (-1679719003/2000000000) pt93.2 hd33.1 (by norm_num)) (imul_nx (-285723/62500000) (285723/62500000) pt93.1 hd33.2 (by norm_num)) (by norm_num))
  have hr33 : (-186268771/2000000000) ≤ rr 33 σ t ∧ rr 33 σ t ≤ (-223758823/2500000000) := imul_px (-186268771/2000000000) (-223758823/2500000000) hp33 hc33 (by norm_num)
  have hi33 : (-1430406777/10000000000) ≤ ii 33 σ t ∧ ii 33 σ t ≤ (-1395673137/10000000000) := imul_px (-1430406777/10000000000) (-1395673137/10000000000) hp33 hs33 (by norm_num)
  have hS33 : (-10294568249/2500000000) ≤ SR 33 σ t ∧ SR 33 σ t ≤ (-40015411839/10000000000) := SR_step 32 hS32 hr33 (by norm_num)
  have hI33 : (12791858429/10000000000) ≤ SI 33 σ t ∧ SI 33 σ t ≤ (13994649807/10000000000) := SI_step 32 hI32 hi33 (by norm_num)
  have hL34 := logb34
  have hp34 : (690197/4194304) ≤ (((34:ℕ)):ℝ)^(-σ) ∧ (((34:ℕ)):ℝ)^(-σ) ≤ (2799085/16777216) := rpow_mid 34 (by norm_num) rp366 rp367 h1 h2
  have hx34 : (4367857/1048576) ≤ t * Real.log (((34:ℕ)):ℝ) ∧ t * Real.log (((34:ℕ)):ℝ) ≤ (4385295/1048576) := imul_nn (4367857/1048576) (4385295/1048576) hT hL34 (by norm_num)
  have hd34 := dtrig _ (2137/512) (8719/1048576) (by norm_num) hx34
  have hc34 : (-2600195799/5000000000) ≤ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ≤ (-5057452947/10000000000) := cos_encl2 _ (2137/512) (isub (-2600195799/5000000000) (-5057452947/10000000000) (imul_py (-5129010929/10000000000) (-320552101/625000000) pt96.1 hd34.1 (by norm_num)) (imul_nx (-71380669/10000000000) (71380669/10000000000) pt96.2 hd34.2 (by norm_num)) (by norm_num))
  have hs34 : (-8627125259/10000000000) ≤ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ≤ (-8541532151/10000000000) := sin_encl2 _ (2137/512) (iadd (-8627125259/10000000000) (-8541532151/10000000000) (imul_py (-858447709/1000000000) (-53651127/62500000) pt96.2 hd34.1 (by norm_num)) (imul_nx (-42648169/10000000000) (42648169/10000000000) pt96.1 hd34.2 (by norm_num)) (by norm_num))
  have hr34 : (-867625363/10000000000) ≤ rr 34 σ t ∧ rr 34 σ t ≤ (-166446631/2000000000) := imul_px (-867625363/10000000000) (-166446631/2000000000) hp34 hc34 (by norm_num)
  have hi34 : (-719668177/5000000000) ≤ ii 34 σ t ∧ ii 34 σ t ≤ (-702779277/5000000000) := imul_px (-719668177/5000000000) (-702779277/5000000000) hp34 hs34 (by norm_num)
  have hS34 : (-42045898359/10000000000) ≤ SR 34 σ t ∧ SR 34 σ t ≤ (-20423822497/5000000000) := SR_step 33 hS33 hr34 (by norm_num)
  have hI34 : (454100883/400000000) ≤ SI 34 σ t ∧ SI 34 σ t ≤ (12589091253/10000000000) := SI_step 33 hI33 hi34 (by norm_num)
  have hL35 := logb35
  have hp35 : (1360069/8388608) ≤ (((35:ℕ)):ℝ)^(-σ) ∧ (((35:ℕ)):ℝ)^(-σ) ≤ (344773/2097152) := rpow_mid 35 (by norm_num) rp368 rp369 h1 h2
  have hx35 : (2201797/524288) ≤ t * Real.log (((35:ℕ)):ℝ) ∧ t * Real.log (((35:ℕ)):ℝ) ≤ (2210619/524288) := imul_nn (2201797/524288) (2210619/524288) hT hL35 (by norm_num)
  have hd35 := dtrig _ (4309/1024) (4411/524288) (by norm_num) hx35
  have hc35 : (-613289247/1250000000) ≤ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ≤ (-4758830219/10000000000) := cos_encl2 _ (4309/1024) (isub (-613289247/1250000000) (-4758830219/10000000000) (imul_py (-4832657617/10000000000) (-2416243289/5000000000) pt99.1 hd35.1 (by norm_num)) (imul_nx (-73656359/10000000000) (73656359/10000000000) pt99.2 hd35.2 (by norm_num)) (by norm_num))
  have hs35 : (-1759079139/2000000000) ≤ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ≤ (-4356884253/5000000000) := sin_encl2 _ (4309/1024) (iadd (-1759079139/2000000000) (-4356884253/5000000000) (imul_py (-350189481/400000000) (-1094303397/1250000000) pt99.2 hd35.1 (by norm_num)) (imul_nx (-4065867/1000000000) (4065867/1000000000) pt99.1 hd35.2 (by norm_num)) (by norm_num))
  have hr35 : (-201650213/2500000000) ≤ rr 35 σ t ∧ rr 35 σ t ≤ (-771562749/10000000000) := imul_px (-201650213/2500000000) (-771562749/10000000000) hp35 hc35 (by norm_num)
  have hi35 : (-361492033/2500000000) ≤ ii 35 σ t ∧ ii 35 σ t ≤ (-706394101/5000000000) := imul_px (-361492033/2500000000) (-706394101/5000000000) hp35 hs35 (by norm_num)
  have hS35 : (-42852499211/10000000000) ≤ SR 35 σ t ∧ SR 35 σ t ≤ (-41619207743/10000000000) := SR_step 34 hS34 hr35 (by norm_num)
  have hI35 : (9906553943/10000000000) ≤ SI 35 σ t ∧ SI 35 σ t ≤ (11176303051/10000000000) := SI_step 34 hI34 hi35 (by norm_num)
  have hL36 := logb36
  have hp36 : (2681207/16777216) ≤ (((36:ℕ)):ℝ)^(-σ) ∧ (((36:ℕ)):ℝ)^(-σ) ≤ (84969/524288) := rpow_mid 36 (by norm_num) rp370 rp371 h1 h2
  have hx36 : (2219097/524288) ≤ t * Real.log (((36:ℕ)):ℝ) ∧ t * Real.log (((36:ℕ)):ℝ) ≤ (2228135/524288) := imul_nn (2219097/524288) (2228135/524288) hT hL36 (by norm_num)
  have hd36 := dtrig _ (4343/1024) (4519/524288) (by norm_num) hx36
  have hc36 : (-4616163749/10000000000) ≤ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ≤ (-4462393161/10000000000) := cos_encl2 _ (4343/1024) (isub (-4616163749/10000000000) (-4462393161/10000000000) (imul_py (-2269681383/5000000000) (-141849817/312500000) pt102.1 hd36.1 (by norm_num)) (imul_nx (-76800983/10000000000) (76800983/10000000000) pt102.2 hd36.2 (by norm_num)) (by norm_num))
  have hs36 : (-8949467671/10000000000) ≤ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ≤ (-2217721087/2500000000) := sin_encl2 _ (4343/1024) (iadd (-8949467671/10000000000) (-2217721087/2500000000) (imul_py (-8910341503/10000000000) (-2227502629/2500000000) pt102.2 hd36.1 (by norm_num)) (imul_nx (-4890771/1250000000) (4890771/1250000000) pt102.1 hd36.2 (by norm_num)) (by norm_num))
  have hr36 : (-374060457/5000000000) ≤ rr 36 σ t ∧ rr 36 σ t ≤ (-713145719/10000000000) := imul_px (-374060457/5000000000) (-713145719/10000000000) hp36 hc36 (by norm_num)
  have hi36 : (-1450400007/10000000000) ≤ ii 36 σ t ∧ ii 36 σ t ≤ (-354419309/2500000000) := imul_px (-1450400007/10000000000) (-354419309/2500000000) hp36 hs36 (by norm_num)
  have hS36 : (-348804961/80000000) ≤ SR 36 σ t ∧ SR 36 σ t ≤ (-21166176731/5000000000) := SR_step 35 hS35 hr36 (by norm_num)
  have hI36 : (528509621/625000000) ≤ SI 36 σ t ∧ SI 36 σ t ≤ (1951725163/2000000000) := SI_step 35 hI35 hi36 (by norm_num)
  have hL37 := logb37
  have hp37 : (2643877/16777216) ≤ (((37:ℕ)):ℝ)^(-σ) ∧ (((37:ℕ)):ℝ)^(-σ) ≤ (2681439/16777216) := rpow_mid 37 (by norm_num) rp372 rp373 h1 h2
  have hx37 : (279537/65536) ≤ t * Real.log (((37:ℕ)):ℝ) ∧ t * Real.log (((37:ℕ)):ℝ) ≤ (280655/65536) := imul_nn (279537/65536) (280655/65536) hT hL37 (by norm_num)
  have hd37 := dtrig _ (8753/2048) (559/65536) (by norm_num) hx37
  have hc37 : (-4322713407/10000000000) ≤ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ≤ (-4168102941/10000000000) := cos_encl2 _ (8753/2048) (isub (-4322713407/10000000000) (-4168102941/10000000000) (imul_py (-849097079/2000000000) (-4245330953/10000000000) pt105.1 hd37.1 (by norm_num)) (imul_nx (-19307003/2500000000) (19307003/2500000000) pt105.2 hd37.2 (by norm_num)) (by norm_num))
  have hs37 : (-2272566087/2500000000) ≤ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ≤ (-450875493/500000000) := sin_encl2 _ (8753/2048) (iadd (-2272566087/2500000000) (-450875493/500000000) (imul_py (-9054051787/10000000000) (-9053722421/10000000000) pt105.2 hd37.1 (by norm_num)) (imul_nx (-36212561/10000000000) (36212561/10000000000) pt105.1 hd37.2 (by norm_num)) (by norm_num))
  have hr37 : (-690882941/10000000000) ≤ rr 37 σ t ∧ rr 37 σ t ≤ (-328420147/5000000000) := imul_px (-690882941/10000000000) (-328420147/5000000000) hp37 hc37 (by norm_num)
  have hi37 : (-726431291/5000000000) ≤ ii 37 σ t ∧ ii 37 σ t ≤ (-1421045477/10000000000) := imul_px (-726431291/5000000000) (-1421045477/10000000000) hp37 hs37 (by norm_num)
  have hS37 : (-22145751533/5000000000) ≤ SR 37 σ t ∧ SR 37 σ t ≤ (-10747298439/2500000000) := SR_step 36 hS36 hr37 (by norm_num)
  have hI37 : (3501645677/5000000000) ≤ SI 37 σ t ∧ SI 37 σ t ≤ (4168790169/5000000000) := SI_step 36 hI36 hi37 (by norm_num)
  have hL38 := logb38
  have hp38 : (1304021/8388608) ≤ (((38:ℕ)):ℝ)^(-σ) ∧ (((38:ℕ)):ℝ)^(-σ) ≤ (1322685/8388608) := rpow_mid 38 (by norm_num) rp374 rp375 h1 h2
  have hx38 : (563203/131072) ≤ t * Real.log (((38:ℕ)):ℝ) ∧ t * Real.log (((38:ℕ)):ℝ) ≤ (565501/131072) := imul_nn (563203/131072) (565501/131072) hT hL38 (by norm_num)
  have hd38 := dtrig _ (4409/1024) (1149/131072) (by norm_num) hx38
  have hc38 : (-1009136479/2500000000) ≤ Real.cos (t * Real.log (((38:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((38:ℕ)):ℝ)) ≤ (-242210817/625000000) := cos_encl2 _ (4409/1024) (isub (-1009136479/2500000000) (-242210817/625000000) (imul_py (-494504437/1250000000) (-988970873/2500000000) pt108.1 hd38.1 (by norm_num)) (imul_nx (-4025521/500000000) (4025521/500000000) pt108.2 hd38.2 (by norm_num)) (by norm_num))
  have hs38 : (-9218893099/10000000000) ≤ Real.sin (t * Real.log (((38:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((38:ℕ)):ℝ)) ≤ (-9149181619/10000000000) := sin_encl2 _ (4409/1024) (iadd (-9218893099/10000000000) (-9149181619/10000000000) (imul_py (-4592106901/5000000000) (-2295965229/2500000000) pt108.2 hd38.1 (by norm_num)) (imul_nx (-34679297/10000000000) (34679297/10000000000) pt108.1 hd38.2 (by norm_num)) (by norm_num))
  have hr38 : (-636467783/10000000000) ≤ rr 38 σ t ∧ rr 38 σ t ≤ (-120486447/2000000000) := imul_px (-636467783/10000000000) (-120486447/2000000000) hp38 hc38 (by norm_num)
  have hi38 : (-290720263/2000000000) ≤ ii 38 σ t ∧ ii 38 σ t ≤ (-711126623/5000000000) := imul_px (-290720263/2000000000) (-711126623/5000000000) hp38 hs38 (by norm_num)
  have hS38 : (-44927970849/10000000000) ≤ SR 38 σ t ∧ SR 38 σ t ≤ (-43591625991/10000000000) := SR_step 37 hS37 hr38 (by norm_num)
  have hI38 : (5549690039/10000000000) ≤ SI 38 σ t ∧ SI 38 σ t ≤ (1728831773/2500000000) := SI_step 37 hI37 hi38 (by norm_num)
  have hL39 := logb39
  have hp39 : (2573605/16777216) ≤ (((39:ℕ)):ℝ)^(-σ) ∧ (((39:ℕ)):ℝ)^(-σ) ≤ (2610705/16777216) := rpow_mid 39 (by norm_num) rp376 rp377 h1 h2
  have hx39 : (2268657/524288) ≤ t * Real.log (((39:ℕ)):ℝ) ∧ t * Real.log (((39:ℕ)):ℝ) ≤ (2277903/524288) := imul_nn (2268657/524288) (2277903/524288) hT hL39 (by norm_num)
  have hd39 := dtrig _ (555/128) (4623/524288) (by norm_num) hx39
  have hc39 : (-3758229717/10000000000) ≤ Real.cos (t * Real.log (((39:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((39:ℕ)):ℝ)) ≤ (-1797041247/5000000000) := cos_encl2 _ (555/128) (isub (-3758229717/10000000000) (-1797041247/5000000000) (imul_py (-919056891/2500000000) (-3676084647/10000000000) pt111.1 hd39.1 (by norm_num)) (imul_nx (-82002153/10000000000) (82002153/10000000000) pt111.2 hd39.2 (by norm_num)) (by norm_num))
  have hs39 : (-4666082909/5000000000) ≤ Real.sin (t * Real.log (((39:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((39:ℕ)):ℝ)) ≤ (-4633486369/5000000000) := sin_encl2 _ (555/128) (iadd (-4666082909/5000000000) (-4633486369/5000000000) (imul_py (-4649875023/5000000000) (-929938851/1000000000) pt111.2 hd39.1 (by norm_num)) (imul_nx (-8103943/2500000000) (8103943/2500000000) pt111.1 hd39.2 (by norm_num)) (by norm_num))
  have hr39 : (-146204667/2500000000) ≤ rr 39 σ t ∧ rr 39 σ t ≤ (-34457999/625000000) := imul_px (-146204667/2500000000) (-34457999/625000000) hp39 hc39 (by norm_num)
  have hi39 : (-1452179669/10000000000) ≤ ii 39 σ t ∧ ii 39 σ t ≤ (-1421542607/10000000000) := imul_px (-1452179669/10000000000) (-1421542607/10000000000) hp39 hs39 (by norm_num)
  have hS39 : (-45512789517/10000000000) ≤ SR 39 σ t ∧ SR 39 σ t ≤ (-1765718159/400000000) := SR_step 38 hS38 hr39 (by norm_num)
  have hI39 : (409751037/1000000000) ≤ SI 39 σ t ∧ SI 39 σ t ≤ (1098756897/2000000000) := SI_step 38 hI38 hi39 (by norm_num)
  have hL40 := logb40
  have hp40 : (2540477/16777216) ≤ (((40:ℕ)):ℝ)^(-σ) ∧ (((40:ℕ)):ℝ)^(-σ) ≤ (2577355/16777216) := rpow_mid 40 (by norm_num) rp378 rp379 h1 h2
  have hx40 : (2284579/524288) ≤ t * Real.log (((40:ℕ)):ℝ) ∧ t * Real.log (((40:ℕ)):ℝ) ≤ (2293725/524288) := imul_nn (2284579/524288) (2293725/524288) hT hL40 (by norm_num)
  have hd40 := dtrig _ (4471/1024) (4573/524288) (by norm_num) hx40
  have hc40 : (-3475099363/10000000000) ≤ Real.cos (t * Real.log (((40:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((40:ℕ)):ℝ)) ≤ (-1655436479/5000000000) := cos_encl2 _ (4471/1024) (isub (-3475099363/10000000000) (-1655436479/5000000000) (imul_py (-424131337/1250000000) (-27143373/80000000) pt114.1 hd40.1 (by norm_num)) (imul_nx (-82048667/10000000000) (82048667/10000000000) pt114.2 hd40.2 (by norm_num)) (by norm_num))
  have hs40 : (-9436359121/10000000000) ≤ Real.sin (t * Real.log (((40:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((40:ℕ)):ℝ)) ≤ (-9376810843/10000000000) := sin_encl2 _ (4471/1024) (iadd (-9436359121/10000000000) (-9376810843/10000000000) (imul_py (-1175845487/1250000000) (-2351601517/2500000000) pt114.2 hd40.1 (by norm_num)) (imul_nx (-1183809/400000000) (1183809/400000000) pt114.1 hd40.2 (by norm_num)) (by norm_num))
  have hr40 : (-533852859/10000000000) ≤ rr 40 σ t ∧ rr 40 σ t ≤ (-100269277/2000000000) := imul_px (-533852859/10000000000) (-100269277/2000000000) hp40 hc40 (by norm_num)
  have hi40 : (-362408867/2500000000) ≤ ii 40 σ t ∧ ii 40 σ t ≤ (-1419876353/10000000000) := imul_px (-362408867/2500000000) (-1419876353/10000000000) hp40 hs40 (by norm_num)
  have hS40 : (-5755830297/1250000000) ≤ SR 40 σ t ∧ SR 40 σ t ≤ (-1116107509/250000000) := SR_step 39 hS39 hr40 (by norm_num)
  have hI40 : (1323937451/5000000000) ≤ SI 40 σ t ∧ SI 40 σ t ≤ (1018477033/2500000000) := SI_step 39 hI39 hi40 (by norm_num)
  have hL41 := logb41
  have hp41 : (2508579/16777216) ≤ (((41:ℕ)):ℝ)^(-σ) ∧ (((41:ℕ)):ℝ)^(-σ) ≤ (2545239/16777216) := rpow_mid 41 (by norm_num) rp380 rp381 h1 h2
  have hx41 : (4599743/1048576) ≤ t * Real.log (((41:ℕ)):ℝ) ∧ t * Real.log (((41:ℕ)):ℝ) ≤ (4618305/1048576) := imul_nn (4599743/1048576) (4618305/1048576) hT hL41 (by norm_num)
  have hd41 := dtrig _ (4501/1024) (9281/1048576) (by norm_num) hx41
  have hc41 : (-1600074519/5000000000) ≤ Real.cos (t * Real.log (((41:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((41:ℕ)):ℝ)) ≤ (-606363899/2000000000) := cos_encl2 _ (4501/1024) (isub (-1600074519/5000000000) (-606363899/2000000000) (imul_py (-194752831/625000000) (-3115923237/10000000000) pt117.1 hd41.1 (by norm_num)) (imul_nx (-42051871/5000000000) (42051871/5000000000) pt117.2 hd41.2 (by norm_num)) (by norm_num))
  have hs41 : (-9529699079/10000000000) ≤ Real.sin (t * Real.log (((41:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((41:ℕ)):ℝ)) ≤ (-118427079/125000000) := sin_encl2 _ (4501/1024) (iadd (-9529699079/10000000000) (-118427079/125000000) (imul_py (-4751059401/5000000000) (-9501746597/10000000000) pt117.2 hd41.1 (by norm_num)) (imul_nx (-27580277/10000000000) (27580277/10000000000) pt117.1 hd41.2 (by norm_num)) (by norm_num))
  have hr41 : (-485488423/10000000000) ≤ rr 41 σ t ∧ rr 41 σ t ≤ (-3626613/80000000) := imul_px (-485488423/10000000000) (-3626613/80000000) hp41 hc41 (by norm_num)
  have hi41 : (-722866111/5000000000) ≤ ii 41 σ t ∧ ii 41 σ t ≤ (-1416605393/10000000000) := imul_px (-722866111/5000000000) (-1416605393/10000000000) hp41 hs41 (by norm_num)
  have hS41 : (-46532130799/10000000000) ≤ SR 41 σ t ∧ SR 41 σ t ≤ (-9019525397/2000000000) := SR_step 40 hS40 hr41 (by norm_num)
  have hI41 : (30053567/250000000) ≤ SI 41 σ t ∧ SI 41 σ t ≤ (2657302739/10000000000) := SI_step 40 hI40 hi41 (by norm_num)
  have e1 := imul_nx (5505081419/2500000000) (2862816641/1250000000) hM hS41 (by norm_num)
  have e2 := imul_nn (4437597/31250000) (393924371/1250000000) hT hI41 (by norm_num)
  have e3 := icmul (-19905025343/10000000000) (-148691133/80000000) (((41:ℕ)):ℝ) (by positivity) hr41 (by norm_num)
  have hPR : (3535331373/10000000000) ≤ PRe 41 σ t ∧ PRe 41 σ t ≤ (7467536471/10000000000) := iadd (3535331373/10000000000) (7467536471/10000000000) (iadd (5860089179/2500000000) (814185253/312500000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-5518419887/1000000000) (-13317892969/2500000000) hT hS41 (by norm_num)
  have f2 := imul_py (-163486399/1250000000) (-58698373/1000000000) hM hI41 (by norm_num)
  have f3 := icmul (-29637510551/5000000000) (-58080821113/10000000000) (((41:ℕ)):ℝ) (by positivity) hi41 (by norm_num)
  have hPI : (3483605973/10000000000) ≤ PIm 41 σ t ∧ PIm 41 σ t ≤ (3655670209/5000000000) := isub (3483605973/10000000000) (3655670209/5000000000) (isub (-2729860757/500000000) (-12990920171/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3535331373/10000000000)^2 ≤ PRe 41 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3483605973/10000000000)^2 ≤ PIm 41 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 41 σ t (65/128) (131/256) (759/640) (2545239/16777216) (3535331373/10000000000) (3483605973/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp41.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx5 (σ t : ℝ) (h1 : (131/256) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (189/160) ≤ t) (h4 : t ≤ (759/640)) : ZC σ t := by
  refine ⟨37, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (189/160) ≤ t ∧ t ≤ (759/640) := ⟨h3, h4⟩
  have hM : (-125/256) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11767313/16777216) := rpow_mid 2 (by norm_num) rp382 rp383 h1 h2
  have hx2 : (858359/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (861961/1048576) := imul_nn (858359/1048576) (861961/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (105/128) (1801/1048576) (by norm_num) hx2
  have hc2 : (1361471053/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3416244247/5000000000) := cos_encl2 _ (105/128) (isub (1361471053/2000000000) (3416244247/5000000000) (imul_nn (6819916849/10000000000) (681992691/1000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-785099/625000000) (785099/625000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (114091647/156250000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (7325303567/10000000000) := sin_encl2 _ (105/128) (iadd (114091647/156250000) (7325303567/10000000000) (imul_nn (7313579093/10000000000) (3656794941/5000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-2342737/2000000000) (2342737/2000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2380837489/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4792215269/10000000000) := imul_nn (2380837489/5000000000) (4792215269/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (638447467/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2568934557/5000000000) := imul_nn (638447467/1250000000) (2568934557/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (7380837489/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14792215269/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (638447467/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2568934557/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9562427/16777216) := rpow_mid 3 (by norm_num) rp384 rp385 h1 h2
  have hx3 : (1360737/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1366175/1048576) := imul_nn (1360737/1048576) (1366175/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2663/2048) (2719/1048576) (by norm_num) hx3
  have hc3 : (1323584389/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2697152733/10000000000) := cos_encl2 _ (2663/2048) (isub (1323584389/5000000000) (2697152733/10000000000) (imul_nn (2672156263/10000000000) (20876291/78125000) pt3.1 hd3.1 (by norm_num)) (imul_px (-4997497/2000000000) (4997497/2000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4814701849/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4821647081/5000000000) := sin_encl2 _ (2663/2048) (iadd (4814701849/5000000000) (4821647081/5000000000) (imul_nn (9636332731/10000000000) (9636365129/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-6929033/10000000000) (6929033/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (300466371/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (96080177/625000000) := imul_nn (300466371/2000000000) (96080177/625000000) hp3 hc3 (by norm_num)
  have hi3 : (5464917857/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (274817039/500000000) := imul_nn (5464917857/10000000000) (274817039/500000000) hp3 hs3 (by norm_num)
  have hS3 : (16264006833/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16329498101/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (10572497593/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (5317104947/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8253433/16777216) := rpow_mid 4 (by norm_num) rp386 rp387 h1 h2
  have hx4 : (1716719/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1723921/1048576) := imul_nn (1716719/1048576) (1723921/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (105/64) (3601/1048576) (by norm_num) hx4
  have hc4 : (-91497189/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-331728577/5000000000) := cos_encl2 _ (105/64) (isub (-91497189/1250000000) (-331728577/5000000000) (imul_py (-697719391/10000000000) (-27908611/400000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-34258121/10000000000) (34258121/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4986587383/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4989012891/5000000000) := sin_encl2 _ (105/64) (iadd (4986587383/5000000000) (4989012891/5000000000) (imul_nn (9975570861/10000000000) (9975629687/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_nx (-479219/2000000000) (479219/2000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-360091171/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-324620221/10000000000) := imul_px (-360091171/10000000000) (-324620221/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (2439866827/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (30678871/62500000) := imul_nn (2439866827/5000000000) (30678871/62500000) hp4 hs4 (by norm_num)
  have hS4 : (7951957831/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (400121947/250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (15452231247/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7771414627/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7362817/16777216) := rpow_mid 5 (by norm_num) rp388 rp389 h1 h2
  have hx5 : (996607/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1000705/524288) := imul_nn (996607/524288) (1000705/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3901/2048) (2049/524288) (by norm_num) hx5
  have hc5 : (-828765609/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-324119337/1000000000) := cos_encl2 _ (3901/2048) (isub (-828765609/2500000000) (-324119337/1000000000) (imul_py (-3278140421/10000000000) (-655623077/2000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-7384403/2000000000) (7384403/2000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4717269523/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4730117087/5000000000) := sin_encl2 _ (3901/2048) (iadd (4717269523/5000000000) (4730117087/5000000000) (imul_nn (1889470107/2000000000) (1889484537/2000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-12811489/10000000000) (12811489/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-58193679/400000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-353377101/2500000000) := imul_px (-58193679/400000000) (-353377101/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (822894453/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2075850159/5000000000) := imul_nn (822894453/2000000000) (2075850159/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (14449073687/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (3647842369/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2445837939/1250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (4923632393/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1676739/4194304) := rpow_mid 6 (by norm_num) rp390 rp391 h1 h2
  have hx6 : (2219097/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2228135/1048576) := imul_nn (2219097/1048576) (2228135/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4343/2048) (4519/1048576) (by norm_num) hx6
  have hc6 : (-5261990241/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-5188451399/10000000000) := cos_encl2 _ (4343/2048) (isub (-5261990241/10000000000) (-5188451399/10000000000) (imul_py (-5225245083/10000000000) (-5225196557/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-18372579/5000000000) (18372579/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (340145779/400000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (1068595207/1250000000) := sin_encl2 _ (4343/2048) (iadd (340145779/400000000) (1068595207/1250000000) (imul_nn (341046539/400000000) (266445083/312500000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-22519/10000000) (22519/10000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-210356337/1000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1029848573/5000000000) := imul_px (-210356337/1000000000) (-1029848573/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (3375753363/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (427187743/1250000000) := imul_nn (3375753363/10000000000) (427187743/1250000000) hp6 hs6 (by norm_num)
  have hS6 : (12345510317/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1253167233/1000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (36707931/16000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (5778007879/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1549557/4194304) := rpow_mid 7 (by norm_num) rp392 rp393 h1 h2
  have hx7 : (2410263/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2419945/1048576) := imul_nn (2410263/1048576) (2419945/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4717/2048) (4841/1048576) (by norm_num) hx7
  have hc7 : (-840135629/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-6652357883/10000000000) := cos_encl2 _ (4717/2048) (isub (-840135629/1250000000) (-6652357883/10000000000) (imul_py (-6686757089/10000000000) (-3343342913/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-34327943/10000000000) (34327943/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (3702295703/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (7466412653/10000000000) := sin_encl2 _ (4717/2048) (iadd (3702295703/5000000000) (7466412653/10000000000) (imul_nn (929432801/1250000000) (7435541651/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-15435501/5000000000) (15435501/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-310382377/1250000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-304881999/1250000000) := imul_px (-310382377/1250000000) (-304881999/1250000000) hp7 hc7 (by norm_num)
  have hi7 : (542971781/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2758415221/10000000000) := imul_nn (542971781/2000000000) (2758415221/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (9862451301/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (5046308169/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1282865789/500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (25870446737/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2894423/8388608) := rpow_mid 8 (by norm_num) rp394 rp395 h1 h2
  have hx8 : (2575659/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2586325/1048576) := imul_nn (2575659/1048576) (2586325/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (5041/2048) (5333/1048576) (by norm_num) hx8
  have hc8 : (-3903332233/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-309703623/400000000) := cos_encl2 _ (5041/2048) (isub (-3903332233/5000000000) (-309703623/400000000) (imul_py (-3887338899/5000000000) (-7774577243/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-7996667/2500000000) (7996667/2500000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (6249604779/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (1582192323/2500000000) := sin_encl2 _ (5041/2048) (iadd (6249604779/10000000000) (1582192323/2500000000) (imul_nn (1572286591/2500000000) (6289227707/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-7908317/2000000000) (7908317/2000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-336703497/1250000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-529981047/2000000000) := imul_px (-336703497/1250000000) (-529981047/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (42778603/200000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2183691907/10000000000) := imul_nn (42778603/200000000) (2183691907/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (286752933/400000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (7442711103/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2779624593/1000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (7013534661/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5450249/16777216) := rpow_mid 9 (by norm_num) rp396 rp397 h1 h2
  have hx9 : (2721475/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2732349/1048576) := imul_nn (2721475/1048576) (2732349/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (2663/1024) (5437/1048576) (by norm_num) hx9
  have hc9 : (-8598609943/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8545087983/10000000000) := cos_encl2 _ (2663/1024) (isub (-8598609943/10000000000) (-8545087983/10000000000) (imul_py (-8571906579/10000000000) (-8571791347/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-6675841/2500000000) (6675841/2500000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (5105476343/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (5194438429/10000000000) := sin_encl2 _ (2663/1024) (iadd (5105476343/10000000000) (5194438429/10000000000) (imul_nn (514992277/1000000000) (2574996001/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-44446427/10000000000) (44446427/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-698336441/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-22017857/80000000) := imul_px (-698336441/2500000000) (-22017857/80000000) hp9 hc9 (by norm_num)
  have hi9 : (1644389857/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1687466077/10000000000) := imul_nn (1644389857/10000000000) (1687466077/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (4375477561/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2345239489/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (29440635787/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (29741604721/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1291045/4194304) := rpow_mid 10 (by norm_num) rp398 rp399 h1 h2
  have hx10 : (1425787/524288) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (1431685/524288) := imul_nn (1425787/524288) (1431685/524288) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5581/2048) (2949/524288) (by norm_num) hx10
  have hc10 : (-458394037/500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-2280556299/2500000000) := cos_encl2 _ (5581/2048) (isub (-458394037/500000000) (-2280556299/2500000000) (imul_py (-4572562651/5000000000) (-4572490317/5000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-11377719/5000000000) (11377719/5000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (1997036261/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (819402999/2000000000) := sin_encl2 _ (5581/2048) (iadd (1997036261/5000000000) (819402999/2000000000) (imul_nn (4045511759/10000000000) (2022787879/5000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-51439237/10000000000) (51439237/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2821957253/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-139137943/500000000) := imul_px (-2821957253/10000000000) (-139137943/500000000) hp10 hc10 (by norm_num)
  have hi10 : (1218402359/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (630549279/5000000000) := imul_nn (1218402359/10000000000) (630549279/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (388380077/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (953860059/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (15329519073/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (31002703279/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (1229589/4194304) := rpow_mid 11 (by norm_num) rp400 rp401 h1 h2
  have hx11 : (2969595/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2981893/1048576) := imul_nn (2969595/1048576) (2981893/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (1453/512) (6149/1048576) (by norm_num) hx11
  have hc11 : (-1194987027/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-952465813/1000000000) := cos_encl2 _ (1453/512) (isub (-1194987027/1250000000) (-952465813/1000000000) (imul_py (-954235921/1000000000) (-149096799/156250000) pt27.1 hd11.1 (by norm_num)) (imul_px (-8768503/5000000000) (8768503/5000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (1467269691/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (3046506329/10000000000) := sin_encl2 _ (1453/512) (iadd (1467269691/5000000000) (3046506329/10000000000) (imul_nn (598099429/2000000000) (1495274283/5000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-55957763/10000000000) (55957763/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2802549179/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2766184101/10000000000) := imul_px (-2802549179/10000000000) (-2766184101/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (852259059/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (893104237/10000000000) := imul_nn (852259059/10000000000) (893104237/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (-1249028871/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (-858463983/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (6302259441/2000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (7973951879/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (588021/2097152) := rpow_mid 12 (by norm_num) rp402 rp403 h1 h2
  have hx12 : (3077457/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (3090095/1048576) := imul_nn (3077457/1048576) (3090095/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (6023/2048) (6319/1048576) (by norm_num) hx12
  have hc12 : (-9811335349/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2446783257/2500000000) := cos_encl2 _ (6023/2048) (isub (-9811335349/10000000000) (-2446783257/2500000000) (imul_py (-9799323157/10000000000) (-489957261/500000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-375381/312500000) (375381/312500000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (241776959/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (513089641/2500000000) := sin_encl2 _ (6023/2048) (iadd (241776959/1250000000) (513089641/2500000000) (imul_nn (99663451/500000000) (15572697/78125000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-14763337/2500000000) (14763337/2500000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-550200579/2000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-543541097/2000000000) := imul_px (-550200579/2000000000) (-543541097/2000000000) hp12 hc12 (by norm_num)
  have hi12 : (10741917/200000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (575461357/10000000000) := imul_nn (10741917/200000000) (575461357/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-2000015883/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-894042367/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (6409678611/2000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (32471268873/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4515381/16777216) := rpow_mid 13 (by norm_num) rp404 rp405 h1 h2
  have hx13 : (24817/8192) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (24919/8192) := imul_nn (24817/8192) (24919/8192) hT hL13 (by norm_num)
  have hd13 := dtrig _ (6217/2048) (51/8192) (by norm_num) hx13
  have hc13 : (-9950511017/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1987430239/2000000000) := cos_encl2 _ (6217/2048) (isub (-9950511017/10000000000) (-1987430239/2000000000) (imul_py (-4971963729/5000000000) (-4971867377/5000000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-6583559/10000000000) (6583559/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (124446619/1250000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (1119406997/10000000000) := sin_encl2 _ (6217/2048) (iadd (124446619/1250000000) (1119406997/10000000000) (imul_nn (1057479727/10000000000) (528750111/5000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-2476271/400000000) (2476271/400000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-167378591/625000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2647796461/10000000000) := imul_px (-167378591/625000000) (-2647796461/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (265274673/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (301274603/10000000000) := imul_nn (265274673/10000000000) (301274603/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-3339044611/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-6223965929/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (2019604233/625000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (8193135869/2500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4347353/16777216) := rpow_mid 14 (by norm_num) rp406 rp407 h1 h2
  have hx14 : (3268739/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3281789/1048576) := imul_nn (3268739/1048576) (3281789/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (6397/2048) (6525/1048576) (by norm_num) hx14
  have hc14 : (-9999493287/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-999705249/1000000000) := cos_encl2 _ (6397/2048) (isub (-9999493287/10000000000) (-999705249/1000000000) (imul_py (-9998369679/10000000000) (-4999088049/5000000000) pt36.1 hd14.1 (by norm_num)) (imul_px (-140451/1250000000) (140451/1250000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (118344559/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (121391133/5000000000) := sin_encl2 _ (6397/2048) (iadd (118344559/10000000000) (121391133/5000000000) (imul_nn (705319/39062500) (180565161/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-12443421/2000000000) (12443421/2000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-2591093013/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-2563890669/10000000000) := imul_px (-2591093013/10000000000) (-2563890669/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (30351197/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (15727583/2500000000) := imul_nn (30351197/10000000000) (15727583/2500000000) hp14 hs14 (by norm_num)
  have hS14 : (-1853836447/2000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-4393928299/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (1293760757/400000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (2052215863/625000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1049137/4194304) := rpow_mid 15 (by norm_num) rp408 rp409 h1 h2
  have hx15 : (104811/32768) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (105237/32768) := imul_nn (104811/32768) (105237/32768) hT hL15 (by norm_num)
  have hd15 := dtrig _ (1641/512) (213/32768) (by norm_num) hx15
  have hc15 : (-9983978683/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-9975519961/10000000000) := cos_encl2 _ (1641/512) (isub (-9983978683/10000000000) (-9975519961/10000000000) (imul_py (-9979854743/10000000000) (-9979643901/10000000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-206197/500000000) (206197/500000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (-136582/1953125) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-569543449/10000000000) := sin_encl2 _ (1641/512) (iadd (-136582/1953125) (-569543449/10000000000) (imul_py (-634428347/10000000000) (-317207471/5000000000) pt39.2 hd15.1 (by norm_num)) (imul_nx (-64871493/10000000000) (64871493/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-2497330057/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-617238871/2500000000) := imul_px (-2497330057/10000000000) (-617238871/2500000000) hp15 hc15 (by norm_num)
  have hi15 : (-87459247/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-140962819/10000000000) := imul_px (-87459247/5000000000) (-140962819/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (-2941628073/2500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-5628406041/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (32169100431/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (32694490989/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2030109/8388608) := rpow_mid 16 (by norm_num) rp410 rp411 h1 h2
  have hx16 : (858553/262144) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (862023/262144) := imul_nn (858553/262144) (862023/262144) hT hL16 (by norm_num)
  have hd16 := dtrig _ (6721/2048) (1735/262144) (by norm_num) hx16
  have hc16 : (-9911201849/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-4946247281/5000000000) := cos_encl2 _ (6721/2048) (isub (-9911201849/10000000000) (-4946247281/5000000000) (imul_py (-2475489161/2500000000) (-9901739767/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_nx (-1849041/2000000000) (1849041/2000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-1462409259/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-1331306467/10000000000) := sin_encl2 _ (6721/2048) (iadd (-1462409259/10000000000) (-1331306467/10000000000) (imul_py (-1396873161/10000000000) (-279368513/2000000000) pt42.2 hd16.1 (by norm_num)) (imul_nx (-32768049/5000000000) (32768049/5000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-2398588667/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-592067493/2500000000) := imul_px (-2398588667/10000000000) (-592067493/2500000000) hp16 hc16 (by norm_num)
  have hi16 : (-353914523/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-318715679/10000000000) := imul_px (-353914523/10000000000) (-318715679/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (-14165100959/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-6812541027/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (7953796477/2500000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (3237577531/1000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3892865/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3936193/16777216) := rpow_mid 17 (by norm_num) rp412 rp413 h1 h2
  have hx17 : (438663/131072) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (440441/131072) := imul_nn (438663/131072) (440441/131072) hT hL17 (by norm_num)
  have hd17 := dtrig _ (1717/512) (889/131072) (by norm_num) hx17
  have hc17 : (-9790548837/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-488089559/500000000) := cos_encl2 _ (1717/512) (isub (-9790548837/10000000000) (-488089559/500000000) (imul_py (-9776282443/10000000000) (-4888028787/5000000000) pt45.1 hd17.1 (by norm_num)) (imul_nx (-7133197/5000000000) (7133197/5000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-1084855167/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-2037046059/10000000000) := sin_encl2 _ (1717/512) (iadd (-1084855167/5000000000) (-2037046059/10000000000) (imul_py (-525850597/2500000000) (-420670801/2000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-33153973/5000000000) (33153973/5000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-229701339/1000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-1132528043/5000000000) := imul_px (-229701339/1000000000) (-1132528043/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (-509047427/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-472661573/10000000000) := imul_px (-509047427/10000000000) (-472661573/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (-16462114349/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-794506907/500000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (31306138481/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (31903113737/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (118119/524288) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3822731/16777216) := rpow_mid 18 (by norm_num) rp414 rp415 h1 h2
  have hx18 : (1789917/524288) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1797155/524288) := imul_nn (1789917/524288) (1797155/524288) hT hL18 (by norm_num)
  have hd18 := dtrig _ (3503/1024) (3619/524288) (by norm_num) hx18
  have hc18 : (-4815750251/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9593211639/10000000000) := cos_encl2 _ (3503/1024) (isub (-4815750251/5000000000) (-9593211639/10000000000) (imul_py (-9612470573/10000000000) (-300382549/312500000) pt48.1 hd18.1 (by norm_num)) (imul_nx (-19029929/10000000000) (19029929/10000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-2823235969/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-2690466389/10000000000) := sin_encl2 _ (3503/1024) (iadd (-2823235969/10000000000) (-2690466389/10000000000) (imul_py (-2756884019/10000000000) (-2756818339/10000000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-1327039/200000000) (1327039/200000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-2194561693/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-540323527/2500000000) := imul_px (-2194561693/10000000000) (-540323527/2500000000) hp18 hc18 (by norm_num)
  have hi18 : (-4020509/62500000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-606146239/10000000000) := imul_px (-4020509/62500000) (-606146239/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (-9328338021/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-2256429031/1250000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (30662857041/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (15648483749/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (229743/1048576) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (232401/1048576) := rpow_mid 19 (by norm_num) rp416 rp417 h1 h2
  have hx19 : (3646743/1048576) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (3661545/1048576) := imul_nn (3646743/1048576) (3661545/1048576) hT hL19 (by norm_num)
  have hd19 := dtrig _ (7137/2048) (7401/1048576) (by norm_num) hx19
  have hc19 : (-4720172317/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-293518721/312500000) := cos_encl2 _ (7137/2048) (isub (-4720172317/5000000000) (-293518721/312500000) (imul_py (-9416589131/10000000000) (-376654183/400000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-23755503/10000000000) (23755503/10000000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-429018833/1250000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-65982791/200000000) := sin_encl2 _ (7137/2048) (iadd (-429018833/1250000000) (-65982791/200000000) (imul_py (-134627481/400000000) (-3365603189/10000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-66463639/10000000000) (66463639/10000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-2092309507/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1028959221/5000000000) := imul_px (-2092309507/10000000000) (-1028959221/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (-760684249/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-72284147/1000000000) := imul_px (-760684249/10000000000) (-72284147/1000000000) hp19 hs19 (by norm_num)
  have hS19 : (-20748985549/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-2010935069/1000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (3737771599/1250000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (7643531507/2500000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (1789971/8388608) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1811043/8388608) := rpow_mid 20 (by norm_num) rp418 rp419 h1 h2
  have hx20 : (3710605/1048576) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (3725683/1048576) := imul_nn (3710605/1048576) (3725683/1048576) hT hL20 (by norm_num)
  have hd20 := dtrig _ (3631/1024) (7539/1048576) (by norm_num) hx20
  have hc20 : (-1844408037/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-9165236387/10000000000) := cos_encl2 _ (3631/1024) (isub (-1844408037/2000000000) (-9165236387/10000000000) (imul_py (-9193757099/10000000000) (-9193519473/10000000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-14141543/5000000000) (14141543/5000000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-3999906921/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-3867603601/10000000000) := sin_encl2 _ (3631/1024) (iadd (-3999906921/10000000000) (-3867603601/10000000000) (imul_py (-3933806099/10000000000) (-3933704423/10000000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-33050411/5000000000) (33050411/5000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-19909753/100000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-977844437/5000000000) := imul_px (-19909753/100000000) (-977844437/5000000000) hp20 hc20 (by norm_num)
  have hi20 : (-863552503/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-412636893/5000000000) := imul_px (-863552503/10000000000) (-412636893/5000000000) hp20 hs20 (by norm_num)
  have hS20 : (-22739960849/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-5516259891/2500000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (29038620289/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (14874426121/5000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3491003/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1766387/8388608) := rpow_mid 21 (by norm_num) rp420 rp421 h1 h2
  have hx21 : (1885519/524288) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1893041/524288) := imul_nn (1885519/524288) (1893041/524288) hT hL21 (by norm_num)
  have hd21 := dtrig _ (1845/512) (3761/524288) (by norm_num) hx21
  have hc21 : (-4491970877/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-35679083/40000000) := cos_encl2 _ (1845/512) (isub (-4491970877/5000000000) (-35679083/40000000) (imul_py (-8951971419/10000000000) (-1790348217/2000000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-6394067/2000000000) (6394067/2000000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-904184199/2000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4392371703/10000000000) := sin_encl2 _ (1845/512) (iadd (-904184199/2000000000) (-4392371703/10000000000) (imul_py (-891340737/2000000000) (-4456589013/10000000000) pt57.2 hd21.1 (by norm_num)) (imul_nx (-6421731/1000000000) (6421731/1000000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-945873137/5000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-1856025841/10000000000) := imul_px (-945873137/5000000000) (-1856025841/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-237992289/2500000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-228491169/2500000000) := imul_px (-237992289/2500000000) (-228491169/2500000000) hp21 hs21 (by norm_num)
  have hS21 : (-24631707123/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-4784213081/2000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (28086651133/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (14417443783/5000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3408261/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (862417/4194304) := rpow_mid 22 (by norm_num) rp422 rp423 h1 h2
  have hx22 : (3828659/1048576) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (3844173/1048576) := imul_nn (3828659/1048576) (3844173/1048576) hT hL22 (by norm_num)
  have hd22 := dtrig _ (7493/2048) (7757/1048576) (by norm_num) hx22
  have hc22 : (-8729142029/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-865576207/1000000000) := cos_encl2 _ (7493/2048) (isub (-8729142029/10000000000) (-865576207/1000000000) (imul_py (-271642843/312500000) (-8692333123/10000000000) pt60.1 hd22.1 (by norm_num)) (imul_nx (-36571053/10000000000) (36571053/10000000000) pt60.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-1001581507/2000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-2439581519/5000000000) := sin_encl2 _ (7493/2048) (iadd (-1001581507/2000000000) (-2439581519/5000000000) (imul_py (-2471801461/5000000000) (-4943467651/10000000000) pt60.2 hd22.1 (by norm_num)) (imul_nx (-64304613/10000000000) (64304613/10000000000) pt60.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-897426663/5000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-439600591/2500000000) := imul_px (-897426663/5000000000) (-439600591/2500000000) hp22 hc22 (by norm_num)
  have hi22 : (-1029707097/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-991193121/10000000000) := imul_px (-1029707097/10000000000) (-991193121/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-26426560449/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-25679467769/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (6764236009/2500000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (5568738889/2000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3331031/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (3372085/16777216) := rpow_mid 23 (by norm_num) rp424 rp425 h1 h2
  have hx23 : (3883269/1048576) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (3899131/1048576) := imul_nn (3883269/1048576) (3899131/1048576) hT hL23 (by norm_num)
  have hd23 := dtrig _ (475/128) (7931/1048576) (by norm_num) hx23
  have hc23 : (-4231658599/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-838152861/1000000000) := cos_encl2 _ (475/128) (isub (-4231658599/5000000000) (-838152861/1000000000) (imul_py (-2105635841/2500000000) (-2105575611/2500000000) pt63.1 hd23.1 (by norm_num)) (imul_nx (-20386917/5000000000) (20386917/5000000000) pt63.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-272725413/500000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-665868089/1250000000) := sin_encl2 _ (475/128) (iadd (-272725413/500000000) (-665868089/1250000000) (imul_py (-2695401793/5000000000) (-2695324693/5000000000) pt63.2 hd23.1 (by norm_num)) (imul_nx (-31852337/5000000000) (31852337/5000000000) pt63.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-850529223/5000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-1664109923/10000000000) := imul_px (-850529223/5000000000) (-1664109923/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-219262427/2000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-66102363/625000000) := imul_px (-219262427/2000000000) (-66102363/625000000) hp23 hs23 (by norm_num)
  have hS23 : (-5625523779/2000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-6835894423/2500000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (25960631901/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (26786056637/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (407341/2097152) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (206215/1048576) := rpow_mid 24 (by norm_num) rp426 rp427 h1 h2
  have hx24 : (1968217/524288) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (1976231/524288) := imul_nn (1968217/524288) (1976231/524288) hT hL24 (by norm_num)
  have hd24 := dtrig _ (963/256) (4007/524288) (by norm_num) hx24
  have hc24 : (-8182466723/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (-8093399273/10000000000) := cos_encl2 _ (963/256) (isub (-8182466723/10000000000) (-8093399273/10000000000) (imul_py (-4069025919/5000000000) (-4068907079/5000000000) pt66.1 hd24.1 (by norm_num)) (imul_nx (-8882977/2000000000) (8882977/2000000000) pt66.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24 : (-2936787447/5000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (-5749011041/10000000000) := sin_encl2 _ (963/256) (iadd (-2936787447/5000000000) (-5749011041/10000000000) (imul_py (-5811377831/10000000000) (-726401013/1250000000) pt66.2 hd24.1 (by norm_num)) (imul_nx (-62197063/10000000000) (62197063/10000000000) pt66.1 hd24.2 (by norm_num)) (by norm_num))
  have hr24 : (-321835971/2000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (-1572024037/10000000000) := imul_px (-321835971/2000000000) (-1572024037/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (-72194293/625000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (-1116661027/10000000000) := imul_px (-72194293/625000000) (-1116661027/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (-23789439/8000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (-28915601729/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (24805523213/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (2566939561/1000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (3190853/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (6311/32768) := rpow_mid 25 (by norm_num) rp428 rp429 h1 h2
  have hx25 : (3986997/1048576) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (4003275/1048576) := imul_nn (3986997/1048576) (4003275/1048576) hT hL25 (by norm_num)
  have hd25 := dtrig _ (7803/2048) (8139/1048576) (by norm_num) hx25
  have hc25 : (-1579168199/2000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (-7799390057/10000000000) := cos_encl2 _ (7803/2048) (isub (-1579168199/2000000000) (-7799390057/10000000000) (imul_py (-7847733729/10000000000) (-7847497323/10000000000) pt69.1 hd25.1 (by norm_num)) (imul_nx (-24053633/5000000000) (24053633/5000000000) pt69.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25 : (-3129371017/5000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (-6136727811/10000000000) := sin_encl2 _ (7803/2048) (iadd (-3129371017/5000000000) (-6136727811/10000000000) (imul_py (-247913131/400000000) (-619764157/1000000000) pt69.2 hd25.1 (by norm_num)) (imul_nx (-60913759/10000000000) (60913759/10000000000) pt69.1 hd25.2 (by norm_num)) (by norm_num))
  have hr25 : (-95044427/625000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (-1483363339/10000000000) := imul_px (-95044427/625000000) (-1483363339/10000000000) hp25 hc25 (by norm_num)
  have hi25 : (-1205411407/10000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (-1167142173/10000000000) := imul_px (-1205411407/10000000000) (-1167142173/10000000000) hp25 hs25 (by norm_num)
  have hS25 : (-15628754791/5000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (-7599741267/2500000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (11800055903/5000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (24502253437/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (3126971/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (791757/4194304) := rpow_mid 26 (by norm_num) rp430 rp431 h1 h2
  have hx26 : (4035577/1048576) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (4051975/1048576) := imul_nn (4035577/1048576) (4051975/1048576) hT hL26 (by norm_num)
  have hd26 := dtrig _ (3949/1024) (8199/1048576) (by norm_num) hx26
  have hc26 : (-3801576751/5000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-1500082457/2000000000) := cos_encl2 _ (3949/1024) (isub (-3801576751/5000000000) (-1500082457/2000000000) (imul_py (-1887974581/2500000000) (-7551667463/10000000000) pt72.1 hd26.1 (by norm_num)) (imul_nx (-25627589/5000000000) (25627589/5000000000) pt72.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26 : (-1322822231/2000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (-259832461/400000000) := sin_encl2 _ (3949/1024) (iadd (-1322822231/2000000000) (-259832461/400000000) (imul_py (-3277530767/5000000000) (-3277430573/5000000000) pt72.2 hd26.1 (by norm_num)) (imul_nx (-59049621/10000000000) (59049621/10000000000) pt72.1 hd26.2 (by norm_num)) (by norm_num))
  have hr26 : (-717622043/5000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-139794181/1000000000) := imul_px (-717622043/5000000000) (-139794181/1000000000) hp26 hc26 (by norm_num)
  have hi26 : (-624271489/5000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (-242140463/2000000000) := imul_px (-624271489/5000000000) (-242140463/2000000000) hp26 hs26 (by norm_num)
  have hS26 : (-8173188417/2500000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (-15898453439/5000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (5587892207/2500000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (11645775561/5000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (3066709/16777216) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (3106451/16777216) := rpow_mid 27 (by norm_num) rp432 rp433 h1 h2
  have hx27 : (1020553/262144) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (1024631/262144) := imul_nn (1020553/262144) (1024631/262144) hT hL27 (by norm_num)
  have hd27 := dtrig _ (7989/2048) (2039/262144) (by norm_num) hx27
  have hc27 : (-913352579/1250000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-1439902159/2000000000) := cos_encl2 _ (7989/2048) (isub (-913352579/1250000000) (-1439902159/2000000000) (imul_py (-362663771/500000000) (-7253056007/10000000000) pt75.1 hd27.1 (by norm_num)) (imul_nx (-13386303/2500000000) (13386303/2500000000) pt75.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27 : (-867557049/1250000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (-6827413763/10000000000) := sin_encl2 _ (7989/2048) (iadd (-867557049/1250000000) (-6827413763/10000000000) (imul_py (-6884039199/10000000000) (-1720957739/2500000000) pt75.2 hd27.1 (by norm_num)) (imul_nx (-56417193/10000000000) (56417193/10000000000) pt75.1 hd27.2 (by norm_num)) (by norm_num))
  have hr27 : (-338230733/2500000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-657999651/5000000000) := imul_px (-338230733/2500000000) (-657999651/5000000000) hp27 hc27 (by norm_num)
  have hi27 : (-128508733/1000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (-38999489/312500000) := imul_px (-128508733/1000000000) (-38999489/312500000) hp27 hs27 (by norm_num)
  have hS27 : (-170228383/50000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (-1655645309/500000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (10533240749/5000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (11021783737/5000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (1504869/8388608) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (3049175/16777216) := rpow_mid 28 (by norm_num) rp434 rp435 h1 h2
  have hx28 : (4127099/1048576) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (4143749/1048576) := imul_nn (4127099/1048576) (4143749/1048576) hT hL28 (by norm_num)
  have hd28 := dtrig _ (8077/2048) (8325/1048576) (by norm_num) hx28
  have hc28 : (-7007950913/10000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-861697001/1250000000) := cos_encl2 _ (8077/2048) (isub (-7007950913/10000000000) (-861697001/1250000000) (imul_py (-1390174599/2000000000) (-3475326963/5000000000) pt78.1 hd28.1 (by norm_num)) (imul_nx (-28538959/5000000000) (28538959/5000000000) pt78.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28 : (-7244438747/10000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (-1426768299/2000000000) := sin_encl2 _ (8077/2048) (iadd (-7244438747/10000000000) (-1426768299/2000000000) (imul_py (-1797313353/2500000000) (-718902683/1000000000) pt78.2 hd28.1 (by norm_num)) (imul_nx (-11037067/2000000000) (11037067/2000000000) pt78.1 hd28.2 (by norm_num)) (by norm_num))
  have hr28 : (-318414997/2500000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-618334343/5000000000) := imul_px (-318414997/2500000000) (-618334343/5000000000) hp28 hc28 (by norm_num)
  have hi28 : (-329160117/2500000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (-15997137/125000000) := imul_px (-329160117/2500000000) (-15997137/125000000) hp28 hs28 (by norm_num)
  have hS28 : (-8829834147/2500000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (-17174787433/5000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (1974984103/1000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (10381898257/5000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (2955769/16777216) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (1497455/8388608) := rpow_mid 29 (by norm_num) rp436 rp437 h1 h2
  have hx29 : (2085251/524288) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (2093693/524288) := imul_nn (2085251/524288) (2093693/524288) hT hL29 (by norm_num)
  have hd29 := dtrig _ (4081/1024) (4221/524288) (by norm_num) hx29
  have hc29 : (-3353371447/5000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-3293111563/5000000000) := cos_encl2 _ (4081/1024) (isub (-3353371447/5000000000) (-3293111563/5000000000) (imul_py (-3323295357/5000000000) (-3323187653/5000000000) pt81.1 hd29.1 (by norm_num)) (imul_nx (-3007609/500000000) (3007609/500000000) pt81.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29 : (-1504995803/2000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (-7417714551/10000000000) := sin_encl2 _ (4081/1024) (iadd (-1504995803/2000000000) (-7417714551/10000000000) (imul_py (-3735733927/5000000000) (-466951607/625000000) pt81.2 hd29.1 (by norm_num)) (imul_nx (-53511161/10000000000) (53511161/10000000000) pt81.1 hd29.2 (by norm_num)) (by norm_num))
  have hr29 : (-1197224341/10000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-145043091/1250000000) := imul_px (-1197224341/10000000000) (-145043091/1250000000) hp29 hc29 (by norm_num)
  have hi29 : (-671644059/5000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (-1306834859/10000000000) := imul_px (-671644059/5000000000) (-1306834859/10000000000) hp29 hs29 (by norm_num)
  have hS29 : (-36516560929/10000000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (-17754959797/5000000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (1150409557/625000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (3891392331/2000000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (1452275/8388608) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (1471701/8388608) := rpow_mid 30 (by norm_num) rp438 rp439 h1 h2
  have hx30 : (2106413/524288) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (2115027/524288) := imul_nn (2106413/524288) (2115027/524288) hT hL30 (by norm_num)
  have hd30 := dtrig _ (8245/2048) (4307/524288) (by norm_num) hx30
  have hc30 : (-1280391357/2000000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-784332967/1250000000) := cos_encl2 _ (8245/2048) (isub (-1280391357/2000000000) (-784332967/1250000000) (imul_py (-6338417199/10000000000) (-3169101661/5000000000) pt84.1 hd30.1 (by norm_num)) (imul_nx (-31769793/5000000000) (31769793/5000000000) pt84.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30 : (-3893348799/5000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-7682297041/10000000000) := sin_encl2 _ (8245/2048) (iadd (-3893348799/5000000000) (-7682297041/10000000000) (imul_py (-3867313907/5000000000) (-309374673/400000000) pt84.2 hd30.1 (by norm_num)) (imul_nx (-6508723/1250000000) (6508723/1250000000) pt84.1 hd30.2 (by norm_num)) (by norm_num))
  have hr30 : (-140395257/1250000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-543149547/5000000000) := imul_px (-140395257/1250000000) (-543149547/5000000000) hp30 hc30 (by norm_num)
  have hi30 : (-68305079/500000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-1329995147/10000000000) := imul_px (-68305079/500000000) (-1329995147/10000000000) hp30 hs30 (by norm_num)
  have hS30 : (-7527944597/2000000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-571815917/156250000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (4260112833/2500000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (4531741627/2500000000) := SI_step 29 hI29 hi30 (by norm_num)
  have hL31 := logb31
  have hp31 : (2855855/16777216) ≤ (((31:ℕ)):ℝ)^(-σ) ∧ (((31:ℕ)):ℝ)^(-σ) ≤ (2894427/16777216) := rpow_mid 31 (by norm_num) rp440 rp441 h1 h2
  have hx31 : (16615/4096) ≤ t * Real.log (((31:ℕ)):ℝ) ∧ t * Real.log (((31:ℕ)):ℝ) ≤ (16681/4096) := imul_nn (16615/4096) (16681/4096) hT hL31 (by norm_num)
  have hd31 := dtrig _ (2081/512) (33/4096) (by norm_num) hx31
  have hc31 : (-6099656973/10000000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ≤ (-298549243/500000000) := cos_encl2 _ (2081/512) (isub (-6099656973/10000000000) (-298549243/500000000) (imul_py (-754427357/1250000000) (-6035222977/10000000000) pt87.1 hd31.1 (by norm_num)) (imul_nx (-64238117/10000000000) (64238117/10000000000) pt87.2 hd31.2 (by norm_num)) (by norm_num))
  have hs31 : (-8021938141/10000000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ≤ (-3962214483/5000000000) := sin_encl2 _ (2081/512) (iadd (-8021938141/10000000000) (-3962214483/5000000000) (imul_py (-398665647/500000000) (-7973054167/10000000000) pt87.2 hd31.1 (by norm_num)) (imul_nx (-48625201/10000000000) (48625201/10000000000) pt87.1 hd31.2 (by norm_num)) (by norm_num))
  have hr31 : (-1052320709/10000000000) ≤ rr 31 σ t ∧ rr 31 σ t ≤ (-203278863/2000000000) := imul_px (-1052320709/10000000000) (-203278863/2000000000) hp31 hc31 (by norm_num)
  have hi31 : (-691977571/5000000000) ≤ ii 31 σ t ∧ ii 31 σ t ≤ (-1348913913/10000000000) := imul_px (-691977571/5000000000) (-1348913913/10000000000) hp31 hs31 (by norm_num)
  have hS31 : (-19346021847/5000000000) ≤ SR 31 σ t ∧ SR 31 σ t ≤ (-37612613003/10000000000) := SR_step 30 hS30 hr31 (by norm_num)
  have hI31 : (1565649619/1000000000) ≤ SI 31 σ t ∧ SI 31 σ t ≤ (3355610519/2000000000) := SI_step 30 hI30 hi31 (by norm_num)
  have hL32 := logb32
  have hp32 : (702371/4194304) ≤ (((32:ℕ)):ℝ)^(-σ) ∧ (((32:ℕ)):ℝ)^(-σ) ≤ (1423891/8388608) := rpow_mid 32 (by norm_num) rp442 rp443 h1 h2
  have hx32 : (4292765/1048576) ≤ t * Real.log (((32:ℕ)):ℝ) ∧ t * Real.log (((32:ℕ)):ℝ) ≤ (4309859/1048576) := imul_nn (4292765/1048576) (4309859/1048576) hT hL32 (by norm_num)
  have hd32 := dtrig _ (8401/2048) (8547/1048576) (by norm_num) hx32
  have hc32 : (-1449560119/2500000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ≤ (-5664461757/10000000000) := cos_encl2 _ (8401/2048) (isub (-1449560119/2500000000) (-5664461757/10000000000) (imul_py (-1432861579/2500000000) (-5731255917/10000000000) pt90.1 hd32.1 (by norm_num)) (imul_nx (-834927/125000000) (834927/125000000) pt90.2 hd32.2 (by norm_num)) (by norm_num))
  have hs32 : (-1030157451/1250000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ≤ (-8147552723/10000000000) := sin_encl2 _ (8401/2048) (iadd (-1030157451/1250000000) (-8147552723/10000000000) (imul_py (-8194542277/10000000000) (-4097135027/5000000000) pt90.2 hd32.1 (by norm_num)) (imul_nx (-46717331/10000000000) (46717331/10000000000) pt90.1 hd32.2 (by norm_num)) (by norm_num))
  have hr32 : (-984199337/10000000000) ≤ rr 32 σ t ∧ rr 32 σ t ≤ (-118570139/1250000000) := imul_px (-984199337/10000000000) (-118570139/1250000000) hp32 hc32 (by norm_num)
  have hi32 : (-349719983/2500000000) ≤ ii 32 σ t ∧ ii 32 σ t ≤ (-682187647/5000000000) := imul_px (-349719983/2500000000) (-682187647/5000000000) hp32 hs32 (by norm_num)
  have hS32 : (-39676243031/10000000000) ≤ SR 32 σ t ∧ SR 32 σ t ≤ (-7712234823/2000000000) := SR_step 31 hS31 hr32 (by norm_num)
  have hI32 : (7128808129/5000000000) ≤ SI 32 σ t ∧ SI 32 σ t ≤ (15413677301/10000000000) := SI_step 31 hI31 hi32 (by norm_num)
  have hL33 := logb33
  have hp33 : (2765259/16777216) ≤ (((33:ℕ)):ℝ)^(-σ) ∧ (((33:ℕ)):ℝ)^(-σ) ≤ (2803291/16777216) := rpow_mid 33 (by norm_num) rp444 rp445 h1 h2
  have hx33 : (33835/8192) ≤ t * Real.log (((33:ℕ)):ℝ) ∧ t * Real.log (((33:ℕ)):ℝ) ≤ (33973/8192) := imul_nn (33835/8192) (33973/8192) hT hL33 (by norm_num)
  have hd33 := dtrig _ (2119/512) (69/8192) (by norm_num) hx33
  have hc33 : (-5498320111/10000000000) ≤ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ≤ (-5356642323/10000000000) := cos_encl2 _ (2119/512) (isub (-5498320111/10000000000) (-5356642323/10000000000) (imul_py (-2713788741/5000000000) (-678423119/1250000000) pt93.1 hd33.1 (by norm_num)) (imul_nx (-70742629/10000000000) (70742629/10000000000) pt93.2 hd33.2 (by norm_num)) (by norm_num))
  have hs33 : (-527788039/625000000) ≤ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ≤ (-1670575867/2000000000) := sin_encl2 _ (2119/512) (iadd (-527788039/625000000) (-1670575867/2000000000) (imul_py (-524930809/625000000) (-1679719003/2000000000) pt93.2 hd33.1 (by norm_num)) (imul_nx (-285723/62500000) (285723/62500000) pt93.1 hd33.2 (by norm_num)) (by norm_num))
  have hr33 : (-918709713/10000000000) ≤ rr 33 σ t ∧ rr 33 σ t ≤ (-882894003/10000000000) := imul_px (-918709713/10000000000) (-882894003/10000000000) hp33 hc33 (by norm_num)
  have hi33 : (-705501299/5000000000) ≤ ii 33 σ t ∧ ii 33 σ t ≤ (-1376740619/10000000000) := imul_px (-705501299/5000000000) (-1376740619/10000000000) hp33 hs33 (by norm_num)
  have hS33 : (-5074369093/1250000000) ≤ SR 33 σ t ∧ SR 33 σ t ≤ (-19722034059/5000000000) := SR_step 32 hS32 hr33 (by norm_num)
  have hI33 : (642330683/500000000) ≤ SI 33 σ t ∧ SI 33 σ t ≤ (7018468341/5000000000) := SI_step 32 hI32 hi33 (by norm_num)
  have hL34 := logb34
  have hp34 : (2723019/16777216) ≤ (((34:ℕ)):ℝ)^(-σ) ∧ (((34:ℕ)):ℝ)^(-σ) ≤ (2760793/16777216) := rpow_mid 34 (by norm_num) rp446 rp447 h1 h2
  have hx34 : (4367857/1048576) ≤ t * Real.log (((34:ℕ)):ℝ) ∧ t * Real.log (((34:ℕ)):ℝ) ≤ (4385295/1048576) := imul_nn (4367857/1048576) (4385295/1048576) hT hL34 (by norm_num)
  have hd34 := dtrig _ (2137/512) (8719/1048576) (by norm_num) hx34
  have hc34 : (-2600195799/5000000000) ≤ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ≤ (-5057452947/10000000000) := cos_encl2 _ (2137/512) (isub (-2600195799/5000000000) (-5057452947/10000000000) (imul_py (-5129010929/10000000000) (-320552101/625000000) pt96.1 hd34.1 (by norm_num)) (imul_nx (-71380669/10000000000) (71380669/10000000000) pt96.2 hd34.2 (by norm_num)) (by norm_num))
  have hs34 : (-8627125259/10000000000) ≤ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ≤ (-8541532151/10000000000) := sin_encl2 _ (2137/512) (iadd (-8627125259/10000000000) (-8541532151/10000000000) (imul_py (-858447709/1000000000) (-53651127/62500000) pt96.2 hd34.1 (by norm_num)) (imul_nx (-42648169/10000000000) (42648169/10000000000) pt96.1 hd34.2 (by norm_num)) (by norm_num))
  have hr34 : (-106969511/1250000000) ≤ rr 34 σ t ∧ rr 34 σ t ≤ (-820847777/10000000000) := imul_px (-106969511/1250000000) (-820847777/10000000000) hp34 hc34 (by norm_num)
  have hi34 : (-1419645967/10000000000) ≤ ii 34 σ t ∧ ii 34 σ t ≤ (-138632979/1000000000) := imul_px (-1419645967/10000000000) (-138632979/1000000000) hp34 hs34 (by norm_num)
  have hS34 : (-1295334651/312500000) ≤ SR 34 σ t ∧ SR 34 σ t ≤ (-8052983179/2000000000) := SR_step 33 hS33 hr34 (by norm_num)
  have hI34 : (11426967693/10000000000) ≤ SI 34 σ t ∧ SI 34 σ t ≤ (3162651723/2500000000) := SI_step 33 hI33 hi34 (by norm_num)
  have hL35 := logb35
  have hp35 : (1341311/8388608) ≤ (((35:ℕ)):ℝ)^(-σ) ∧ (((35:ℕ)):ℝ)^(-σ) ≤ (2720143/16777216) := rpow_mid 35 (by norm_num) rp448 rp449 h1 h2
  have hx35 : (2201797/524288) ≤ t * Real.log (((35:ℕ)):ℝ) ∧ t * Real.log (((35:ℕ)):ℝ) ≤ (2210619/524288) := imul_nn (2201797/524288) (2210619/524288) hT hL35 (by norm_num)
  have hd35 := dtrig _ (4309/1024) (4411/524288) (by norm_num) hx35
  have hc35 : (-613289247/1250000000) ≤ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ≤ (-4758830219/10000000000) := cos_encl2 _ (4309/1024) (isub (-613289247/1250000000) (-4758830219/10000000000) (imul_py (-4832657617/10000000000) (-2416243289/5000000000) pt99.1 hd35.1 (by norm_num)) (imul_nx (-73656359/10000000000) (73656359/10000000000) pt99.2 hd35.2 (by norm_num)) (by norm_num))
  have hs35 : (-1759079139/2000000000) ≤ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ≤ (-4356884253/5000000000) := sin_encl2 _ (4309/1024) (iadd (-1759079139/2000000000) (-4356884253/5000000000) (imul_py (-350189481/400000000) (-1094303397/1250000000) pt99.2 hd35.1 (by norm_num)) (imul_nx (-4065867/1000000000) (4065867/1000000000) pt99.1 hd35.2 (by norm_num)) (by norm_num))
  have hr35 : (-49717261/625000000) ≤ rr 35 σ t ∧ rr 35 σ t ≤ (-760921397/10000000000) := imul_px (-49717261/625000000) (-760921397/10000000000) hp35 hc35 (by norm_num)
  have hi35 : (-713012637/5000000000) ≤ ii 35 σ t ∧ ii 35 σ t ≤ (-696651551/5000000000) := imul_px (-713012637/5000000000) (-696651551/5000000000) hp35 hs35 (by norm_num)
  have hS35 : (-2640386563/625000000) ≤ SR 35 σ t ∧ SR 35 σ t ≤ (-10256459323/2500000000) := SR_step 34 hS34 hr35 (by norm_num)
  have hI35 : (10000942419/10000000000) ≤ SI 35 σ t ∧ SI 35 σ t ≤ (1125730379/1000000000) := SI_step 34 hI34 hi35 (by norm_num)
  have hL36 := logb36
  have hp36 : (82623/524288) ≤ (((36:ℕ)):ℝ)^(-σ) ∧ (((36:ℕ)):ℝ)^(-σ) ≤ (670303/4194304) := rpow_mid 36 (by norm_num) rp450 rp451 h1 h2
  have hx36 : (2219097/524288) ≤ t * Real.log (((36:ℕ)):ℝ) ∧ t * Real.log (((36:ℕ)):ℝ) ≤ (2228135/524288) := imul_nn (2219097/524288) (2228135/524288) hT hL36 (by norm_num)
  have hd36 := dtrig _ (4343/1024) (4519/524288) (by norm_num) hx36
  have hc36 : (-4616163749/10000000000) ≤ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ≤ (-4462393161/10000000000) := cos_encl2 _ (4343/1024) (isub (-4616163749/10000000000) (-4462393161/10000000000) (imul_py (-2269681383/5000000000) (-141849817/312500000) pt102.1 hd36.1 (by norm_num)) (imul_nx (-76800983/10000000000) (76800983/10000000000) pt102.2 hd36.2 (by norm_num)) (by norm_num))
  have hs36 : (-8949467671/10000000000) ≤ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ≤ (-2217721087/2500000000) := sin_encl2 _ (4343/1024) (iadd (-8949467671/10000000000) (-2217721087/2500000000) (imul_py (-8910341503/10000000000) (-2227502629/2500000000) pt102.2 hd36.1 (by norm_num)) (imul_nx (-4890771/1250000000) (4890771/1250000000) pt102.1 hd36.2 (by norm_num)) (by norm_num))
  have hr36 : (-737721541/10000000000) ≤ rr 36 σ t ∧ rr 36 σ t ≤ (-703232403/10000000000) := imul_px (-737721541/10000000000) (-703232403/10000000000) hp36 hc36 (by norm_num)
  have hi36 : (-1430238493/10000000000) ≤ ii 36 σ t ∧ ii 36 σ t ≤ (-1397970347/10000000000) := imul_px (-1430238493/10000000000) (-1397970347/10000000000) hp36 hs36 (by norm_num)
  have hS36 : (-42983906549/10000000000) ≤ SR 36 σ t ∧ SR 36 σ t ≤ (-8345813939/2000000000) := SR_step 35 hS35 hr36 (by norm_num)
  have hI36 : (4285351963/5000000000) ≤ SI 36 σ t ∧ SI 36 σ t ≤ (9859333443/10000000000) := SI_step 35 hI35 hi36 (by norm_num)
  have hL37 := logb37
  have hp37 : (2606847/16777216) ≤ (((37:ℕ)):ℝ)^(-σ) ∧ (((37:ℕ)):ℝ)^(-σ) ≤ (1321941/8388608) := rpow_mid 37 (by norm_num) rp452 rp453 h1 h2
  have hx37 : (279537/65536) ≤ t * Real.log (((37:ℕ)):ℝ) ∧ t * Real.log (((37:ℕ)):ℝ) ≤ (280655/65536) := imul_nn (279537/65536) (280655/65536) hT hL37 (by norm_num)
  have hd37 := dtrig _ (8753/2048) (559/65536) (by norm_num) hx37
  have hc37 : (-4322713407/10000000000) ≤ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ≤ (-4168102941/10000000000) := cos_encl2 _ (8753/2048) (isub (-4322713407/10000000000) (-4168102941/10000000000) (imul_py (-849097079/2000000000) (-4245330953/10000000000) pt105.1 hd37.1 (by norm_num)) (imul_nx (-19307003/2500000000) (19307003/2500000000) pt105.2 hd37.2 (by norm_num)) (by norm_num))
  have hs37 : (-2272566087/2500000000) ≤ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ≤ (-450875493/500000000) := sin_encl2 _ (8753/2048) (iadd (-2272566087/2500000000) (-450875493/500000000) (imul_py (-9054051787/10000000000) (-9053722421/10000000000) pt105.2 hd37.1 (by norm_num)) (imul_nx (-36212561/10000000000) (36212561/10000000000) pt105.1 hd37.2 (by norm_num)) (by norm_num))
  have hr37 : (-681206237/10000000000) ≤ rr 37 σ t ∧ rr 37 σ t ≤ (-40477539/625000000) := imul_px (-681206237/10000000000) (-40477539/625000000) hp37 hc37 (by norm_num)
  have hi37 : (-716256687/5000000000) ≤ ii 37 σ t ∧ ii 37 σ t ≤ (-140114239/1000000000) := imul_px (-716256687/5000000000) (-140114239/1000000000) hp37 hs37 (by norm_num)
  have hS37 : (-21832556393/5000000000) ≤ SR 37 σ t ∧ SR 37 σ t ≤ (-42376710319/10000000000) := SR_step 36 hS36 hr37 (by norm_num)
  have hI37 : (892273819/1250000000) ≤ SI 37 σ t ∧ SI 37 σ t ≤ (8458191053/10000000000) := SI_step 36 hI36 hi37 (by norm_num)
  have e1 := imul_nx (1026310953/500000000) (21320855853/10000000000) hM hS37 (by norm_num)
  have e2 := imul_nn (8431987589/10000000000) (156732593/156250000) hT hI37 (by norm_num)
  have e3 := icmul (-25204630769/10000000000) (-1497668943/625000000) (((37:ℕ)):ℝ) (by positivity) hr37 (by norm_num)
  have hPR : (93839397/250000000) ≤ PRe 37 σ t ∧ PRe 37 σ t ≤ (7389038717/10000000000) := iadd (93839397/250000000) (7389038717/10000000000) (iadd (28958206649/10000000000) (6270348361/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-10356818939/2000000000) (-6257186133/1250000000) hT hS37 (by norm_num)
  have f2 := imul_py (-4129976101/10000000000) (-432195131/1250000000) hM hI37 (by norm_num)
  have f3 := icmul (-26501497419/5000000000) (-5184226843/1000000000) (((37:ℕ)):ℝ) (by positivity) hi37 (by norm_num)
  have hPI : (3515734783/10000000000) ≤ PIm 37 σ t ∧ PIm 37 σ t ≤ (11320771/16000000) := isub (3515734783/10000000000) (11320771/16000000) (isub (-48326533647/10000000000) (-45927512963/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (93839397/250000000)^2 ≤ PRe 37 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3515734783/10000000000)^2 ≤ PIm 37 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 37 σ t (131/256) (33/64) (759/640) (1321941/8388608) (93839397/250000000) (3515734783/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp37.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx6 (σ t : ℝ) (h1 : (65/128) ≤ σ) (h2 : σ ≤ (131/256)) (h3 : (759/640) ≤ t) (h4 : t ≤ (381/320)) : ZC σ t := by
  refine ⟨42, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (759/640) ≤ t ∧ t ≤ (381/320) := ⟨h3, h4⟩
  have hM : (-63/128) ≤ σ - 1 ∧ σ - 1 ≤ (-125/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2941827/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11799217/16777216) := rpow_mid 2 (by norm_num) rp302 rp303 h1 h2
  have hx2 : (107745/131072) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (108191/131072) := imul_nn (107745/131072) (108191/131072) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1687/2048) (223/131072) (by norm_num) hx2
  have hc2 : (1356479413/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (6807372099/10000000000) := cos_encl2 _ (1687/2048) (isub (1356479413/2000000000) (6807372099/10000000000) (imul_nn (424679979/625000000) (13589779/20000000) pt248.1 hd2.1 (by norm_num)) (imul_px (-12482599/10000000000) (12482599/10000000000) pt248.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (7325286273/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (7348417933/10000000000) := sin_encl2 _ (1687/2048) (iadd (7325286273/10000000000) (7348417933/10000000000) (imul_nn (7336846793/10000000000) (7336857413/10000000000) pt248.2 hd2.1 (by norm_num)) (imul_px (-289013/250000000) (289013/250000000) pt248.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2378539897/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (299221503/625000000) := imul_nn (2378539897/5000000000) (299221503/625000000) hp2 hc2 (by norm_num)
  have hi2 : (12844637/25000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1033611033/2000000000) := imul_nn (12844637/25000000) (1033611033/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (7378539897/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (924221503/625000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (12844637/25000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1033611033/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4781211/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (300111/524288) := rpow_mid 3 (by norm_num) rp304 rp305 h1 h2
  have hx3 : (683087/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (686001/524288) := imul_nn (683087/524288) (686001/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1337/1024) (1457/524288) (by norm_num) hx3
  have hc3 : (2593539987/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2647188157/10000000000) := cos_encl2 _ (1337/1024) (isub (2593539987/10000000000) (2647188157/10000000000) (imul_nn (655089753/2500000000) (655092283/2500000000) pt249.1 hd3.1 (by norm_num)) (imul_px (-1072761/400000000) (1072761/400000000) pt249.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (482162961/500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9657860537/10000000000) := sin_encl2 _ (1337/1024) (iadd (482162961/500000000) (9657860537/10000000000) (imul_nn (1930108249/2000000000) (603161157/625000000) pt249.2 hd3.1 (by norm_num)) (imul_px (-291281/400000000) (291281/400000000) pt249.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1478226413/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (303058733/2000000000) := imul_nn (1478226413/10000000000) (303058733/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (5496317989/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5528316849/10000000000) := imul_nn (5496317989/10000000000) (5528316849/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (16235306207/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16302837713/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (10634172789/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (5348186007/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2063357/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8298249/16777216) := rpow_mid 4 (by norm_num) rp306 rp307 h1 h2
  have hx4 : (107745/65536) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (108191/65536) := imul_nn (107745/65536) (108191/65536) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1687/1024) (223/65536) (by norm_num) hx4
  have hc4 : (-199955623/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-731963751/10000000000) := cos_encl2 _ (1687/1024) (isub (-199955623/2500000000) (-731963751/10000000000) (imul_py (-765895339/10000000000) (-95736363/1250000000) pt250.1 hd4.1 (by norm_num)) (imul_px (-33927153/10000000000) (33927153/10000000000) pt250.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (1993592647/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9973233199/10000000000) := sin_encl2 _ (1687/1024) (iadd (1993592647/2000000000) (9973233199/10000000000) (imul_nn (1994113871/2000000000) (9970627079/10000000000) pt250.2 hd4.1 (by norm_num)) (imul_nx (-65153/250000000) (65153/250000000) pt250.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-7912071/200000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-360084183/10000000000) := imul_px (-7912071/200000000) (-360084183/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (490366619/1000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (24664513/50000000) := imul_nn (490366619/1000000000) (24664513/50000000) hp4 hs4 (by norm_num)
  have hS4 : (15839702657/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1594275353/1000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (15537838979/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7814637307/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1840703/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1852313/4194304) := rpow_mid 5 (by norm_num) rp308 rp309 h1 h2
  have hx5 : (2001409/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2009599/1048576) := imul_nn (2001409/1048576) (2009599/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3917/2048) (4095/1048576) (by norm_num) hx5
  have hc5 : (-423580183/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1657514107/5000000000) := cos_encl2 _ (3917/2048) (isub (-423580183/1250000000) (-1657514107/5000000000) (imul_py (-167592381/500000000) (-1675911029/5000000000) pt251.1 hd5.1 (by norm_num)) (imul_px (-9198461/2500000000) (9198461/2500000000) pt251.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9408362357/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4717307061/5000000000) := sin_encl2 _ (3917/2048) (iadd (9408362357/10000000000) (4717307061/5000000000) (imul_nn (2355363079/2500000000) (9421524163/10000000000) pt251.2 hd5.1 (by norm_num)) (imul_nx (-13089959/10000000000) (13089959/10000000000) pt251.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-374127903/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-90926623/625000000) := imul_px (-374127903/2500000000) (-90926623/625000000) hp5 hc5 (by norm_num)
  have hi5 : (4128933147/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2083284663/5000000000) := imul_nn (4128933147/10000000000) (2083284663/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (2868638209/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (7243963781/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (9833386063/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (989792197/500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6706951/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6754063/16777216) := rpow_mid 6 (by norm_num) rp310 rp311 h1 h2
  have hx6 : (1113849/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1118471/524288) := imul_nn (1113849/524288) (1118471/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (545/256) (2311/524288) (by norm_num) hx6
  have hc6 : (-5333228929/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-131459927/250000000) := cos_encl2 _ (545/256) (isub (-5333228929/10000000000) (-131459927/250000000) (imul_py (-5295838729/10000000000) (-66197341/125000000) pt252.1 hd6.1 (by norm_num)) (imul_px (-186951/50000000) (186951/50000000) pt252.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (1691829991/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4252959617/5000000000) := sin_encl2 _ (545/256) (iadd (1691829991/2000000000) (4252959617/5000000000) (imul_nn (8482493391/10000000000) (4241287899/5000000000) pt252.2 hd6.1 (by norm_num)) (imul_nx (-5835859/2500000000) (5835859/2500000000) pt252.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-85880671/400000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-2102125379/10000000000) := imul_px (-85880671/400000000) (-2102125379/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (676335147/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1712128949/5000000000) := imul_nn (676335147/2000000000) (1712128949/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (1219617427/1000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (12385802183/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (23048447861/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (11610050919/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6198223/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3122761/8388608) := rpow_mid 7 (by norm_num) rp312 rp313 h1 h2
  have hx7 : (604957/262144) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (607459/262144) := imul_nn (604957/262144) (607459/262144) hT hL7 (by norm_num)
  have hd7 := dtrig _ (37/16) (1251/262144) (by norm_num) hx7
  have hc7 : (-6790636639/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1680046817/2500000000) := cos_encl2 _ (37/16) (isub (-6790636639/10000000000) (-1680046817/2500000000) (imul_py (-422215651/625000000) (-6755373491/10000000000) pt253.1 hd7.1 (by norm_num)) (imul_px (-35186223/10000000000) (35186223/10000000000) pt253.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (7340864987/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (3702712741/5000000000) := sin_encl2 _ (37/16) (iadd (7340864987/10000000000) (3702712741/5000000000) (imul_nn (1474620651/2000000000) (3686593607/5000000000) pt253.2 hd7.1 (by norm_num)) (imul_nx (-8059567/2500000000) (8059567/2500000000) pt253.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1263948397/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-2482725339/10000000000) := imul_px (-1263948397/5000000000) (-2482725339/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2712030303/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (86148731/312500000) := imul_nn (2712030303/10000000000) (86148731/312500000) hp7 hs7 (by norm_num)
  have hS7 : (2417069369/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2475769211/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (6440119541/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2597686123/1000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5788841/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5836059/16777216) := rpow_mid 8 (by norm_num) rp314 rp315 h1 h2
  have hx8 : (323235/131072) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (324573/131072) := imul_nn (323235/131072) (324573/131072) hT hL8 (by norm_num)
  have hd8 := dtrig _ (5061/2048) (669/131072) (by norm_num) hx8
  have hc8 : (-3933717959/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1950977673/2500000000) := cos_encl2 _ (5061/2048) (isub (-3933717959/5000000000) (-1950977673/2500000000) (imul_py (-7835724339/10000000000) (-7835622271/10000000000) pt254.1 hd8.1 (by norm_num)) (imul_px (-31711579/10000000000) (31711579/10000000000) pt254.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3086464729/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (78162481/125000000) := sin_encl2 _ (5061/2048) (iadd (3086464729/5000000000) (78162481/125000000) (imul_nn (388307719/625000000) (3106502217/5000000000) pt254.2 hd8.1 (by norm_num)) (imul_nx (-19997023/5000000000) (19997023/5000000000) pt254.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-684184137/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2692675481/10000000000) := imul_px (-684184137/2500000000) (-2692675481/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (1064959381/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1087572219/5000000000) := imul_nn (1064959381/5000000000) (1087572219/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (108305327/156250000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (7210401363/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (13945198463/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (7038001417/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1362561/4194304) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5497229/16777216) := rpow_mid 9 (by norm_num) rp316 rp317 h1 h2
  have hx9 : (2732179/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2743149/1048576) := imul_nn (2732179/1048576) (2743149/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5347/2048) (5485/1048576) (by norm_num) hx9
  have hc9 : (-8650740487/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8597666633/10000000000) := cos_encl2 _ (5347/2048) (isub (-8650740487/10000000000) (-8597666633/10000000000) (imul_py (-2156065639/2500000000) (-2156036141/2500000000) pt255.1 hd9.1 (by norm_num)) (imul_px (-26477931/10000000000) (26477931/10000000000) pt255.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (627080667/1250000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (5106939963/10000000000) := sin_encl2 _ (5347/2048) (iadd (627080667/1250000000) (5106939963/10000000000) (imul_nn (5061758023/10000000000) (1265456819/2500000000) pt255.2 hd9.1 (by norm_num)) (imul_nx (-45112687/10000000000) (45112687/10000000000) pt255.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2834504931/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2793036757/10000000000) := imul_px (-2834504931/10000000000) (-2793036757/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (1629706689/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1673341899/10000000000) := imul_nn (1629706689/10000000000) (1673341899/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (4097035997/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2208682303/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (5904020723/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (29825347567/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5164175/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2605419/8388608) := rpow_mid 10 (by norm_num) rp318 rp319 h1 h2
  have hx10 : (2863369/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2875127/1048576) := imul_nn (2863369/1048576) (2875127/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (1401/512) (5879/1048576) (by norm_num) hx10
  have hc10 : (-9212086247/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-4583866013/5000000000) := cos_encl2 _ (1401/512) (isub (-9212086247/10000000000) (-4583866013/5000000000) (imul_py (-4594990679/5000000000) (-1837967383/2000000000) pt256.1 hd10.1 (by norm_num)) (imul_px (-22104889/10000000000) (22104889/10000000000) pt256.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (778206353/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (124816993/312500000) := sin_encl2 _ (1401/512) (iadd (778206353/2000000000) (124816993/312500000) (imul_nn (1971278393/5000000000) (788523751/2000000000) pt256.2 hd10.1 (by norm_num)) (imul_nx (-51525021/10000000000) (51525021/10000000000) pt256.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2861183231/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-352738593/1250000000) := imul_px (-2861183231/10000000000) (-352738593/1250000000) hp10 hc10 (by norm_num)
  have hi10 : (598846941/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1240541707/10000000000) := imul_nn (598846941/5000000000) (1240541707/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (617926383/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (797727931/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (30717797497/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (15532944637/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4918351/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4964641/16777216) := rpow_mid 11 (by norm_num) rp320 rp321 h1 h2
  have hx11 : (745473/262144) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (748543/262144) := imul_nn (745473/262144) (748543/262144) hT hL11 (by norm_num)
  have hd11 := dtrig _ (1459/512) (1535/262144) (by norm_num) hx11
  have hc11 : (-9593604039/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4779864573/5000000000) := cos_encl2 _ (1459/512) (isub (-9593604039/10000000000) (-4779864573/5000000000) (imul_py (-2394187171/2500000000) (-9576584501/10000000000) pt257.1 hd11.1 (by norm_num)) (imul_px (-3371071/2000000000) (3371071/2000000000) pt257.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (2822394681/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2934598491/10000000000) := sin_encl2 _ (1459/512) (iadd (2822394681/10000000000) (2934598491/10000000000) (imul_nn (2878471911/10000000000) (2878521261/10000000000) pt257.2 hd11.1 (by norm_num)) (imul_nx (-5607723/1000000000) (5607723/1000000000) pt257.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2838897703/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2802497351/10000000000) := imul_px (-2838897703/10000000000) (-2802497351/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (827403527/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (868393659/10000000000) := imul_nn (827403527/10000000000) (868393659/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (-1603044937/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (-1207041489/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (246446883/78125000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (31934282933/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4704163/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1187513/4194304) := rpow_mid 12 (by norm_num) rp322 rp323 h1 h2
  have hx12 : (3089819/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (3102309/1048576) := imul_nn (3089819/1048576) (3102309/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (6047/2048) (6245/1048576) (by norm_num) hx12
  have hc12 : (-9833195603/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9810647819/10000000000) := cos_encl2 _ (6047/2048) (isub (-9833195603/10000000000) (-9810647819/10000000000) (imul_py (-9822008809/10000000000) (-9821834613/10000000000) pt258.1 hd12.1 (by norm_num)) (imul_px (-5593397/5000000000) (5593397/5000000000) pt258.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (363960989/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1936832059/10000000000) := sin_encl2 _ (6047/2048) (iadd (363960989/2000000000) (1936832059/10000000000) (imul_nn (375660369/2000000000) (1878335159/10000000000) pt258.2 hd12.1 (by norm_num)) (imul_nx (-584969/100000000) (584969/100000000) pt258.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-27840251/100000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1375403597/5000000000) := imul_px (-27840251/100000000) (-1375403597/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (127563761/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (548365891/10000000000) := imul_nn (127563761/2500000000) (548365891/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-4387070037/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-3957848683/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (8013864017/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (4060331103/1250000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (282211/1048576) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2280425/8388608) := rpow_mid 13 (by norm_num) rp324 rp325 h1 h2
  have hx13 : (3189569/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3202239/1048576) := imul_nn (3189569/1048576) (3202239/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (3121/1024) (6335/1048576) (by norm_num) hx13
  have hc13 : (-2490437577/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4975129201/5000000000) := cos_encl2 _ (3121/1024) (isub (-2490437577/2500000000) (-4975129201/5000000000) (imul_py (-1991219041/2000000000) (-1991182701/2000000000) pt259.1 hd13.1 (by norm_num)) (imul_px (-5655103/10000000000) (5655103/10000000000) pt259.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (175174303/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (996188631/10000000000) := sin_encl2 _ (3121/1024) (iadd (175174303/2000000000) (996188631/10000000000) (imul_nn (936021531/10000000000) (187207723/2000000000) pt259.2 hd13.1 (by norm_num)) (imul_nx (-234961/39062500) (234961/39062500) pt259.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-541616069/2000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2677986501/10000000000) := imul_px (-541616069/2000000000) (-2677986501/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (117864883/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (67702933/2500000000) := imul_nn (117864883/5000000000) (67702933/2500000000) hp13 hs13 (by norm_num)
  have hS13 : (-3547575191/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-414739699/625000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (16145592917/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (8188365139/2500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1086837/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4392401/16777216) := rpow_mid 14 (by norm_num) rp326 rp327 h1 h2
  have hx14 : (410171/131072) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (411845/131072) := imul_nn (410171/131072) (411845/131072) hT hL14 (by norm_num)
  have hd14 := dtrig _ (3211/1024) (837/131072) (by norm_num) hx14
  have hc14 : (-10000202459/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9999251373/10000000000) := cos_encl2 _ (3211/1024) (isub (-10000202459/10000000000) (-9999251373/10000000000) (imul_py (-9999828861/10000000000) (-9999624971/10000000000) pt260.1 hd14.1 (by norm_num)) (imul_px (-186799/5000000000) (186799/5000000000) pt260.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (-2676903/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (30590317/2500000000) := sin_encl2 _ (3211/1024) (iadd (-2676903/5000000000) (30590317/2500000000) (imul_nn (29251567/5000000000) (7313041/1250000000) pt260.2 hd14.1 (by norm_num)) (imul_nx (-3192847/500000000) (3192847/500000000) pt260.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-2618128019/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-1295513673/5000000000) := imul_px (-2618128019/10000000000) (-1295513673/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1401667/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (16017549/5000000000) := imul_px (-1401667/10000000000) (16017549/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-9713278401/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-922686253/1000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (32289784167/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (16392747827/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4196543/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (530147/2097152) := rpow_mid 15 (by norm_num) rp328 rp329 h1 h2
  have hx15 : (3367265/1048576) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (3380895/1048576) := imul_nn (3367265/1048576) (3380895/1048576) hT hL15 (by norm_num)
  have hd15 := dtrig _ (3295/1024) (6815/1048576) (by norm_num) hx15
  have hc15 : (-1995188579/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-311432483/312500000) := cos_encl2 _ (3295/1024) (isub (-1995188579/2000000000) (-311432483/312500000) (imul_py (-1246374559/1250000000) (-9970785879/10000000000) pt261.1 hd15.1 (by norm_num)) (imul_nx (-4946423/10000000000) (4946423/10000000000) pt261.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (-206468899/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-348125357/5000000000) := sin_encl2 _ (3295/1024) (iadd (-206468899/2500000000) (-348125357/5000000000) (imul_py (-761071193/10000000000) (-761055117/10000000000) pt261.2 hd15.1 (by norm_num)) (imul_nx (-64804403/10000000000) (64804403/10000000000) pt261.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-2521856403/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-2492789853/10000000000) := imul_px (-2521856403/10000000000) (-2492789853/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-104388111/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-43538899/2500000000) := imul_px (-104388111/5000000000) (-43538899/2500000000) hp15 hs15 (by norm_num)
  have hS15 : (-3058783701/2500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-11719652383/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (6416201589/2000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (16305670029/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4060213/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (4104431/16777216) := rpow_mid 16 (by norm_num) rp330 rp331 h1 h2
  have hx16 : (3447459/1048576) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3461469/1048576) := imul_nn (3447459/1048576) (3461469/1048576) hT hL16 (by norm_num)
  have hd16 := dtrig _ (6747/2048) (7005/1048576) (by norm_num) hx16
  have hc16 : (-9893596251/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-2468258519/2500000000) := cos_encl2 _ (6747/2048) (isub (-9893596251/10000000000) (-2468258519/2500000000) (imul_py (-2470856359/2500000000) (-9883204891/10000000000) pt262.1 hd16.1 (by norm_num)) (imul_nx (-2034163/2000000000) (2034163/2000000000) pt262.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-1588491763/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-728202783/5000000000) := sin_encl2 _ (6747/2048) (iadd (-1588491763/10000000000) (-728202783/5000000000) (imul_py (-380616413/2500000000) (-1522431677/10000000000) pt262.2 hd16.1 (by norm_num)) (imul_nx (-66026111/10000000000) (66026111/10000000000) pt262.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-242040057/1000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-2389348823/10000000000) := imul_px (-242040057/1000000000) (-2389348823/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (-759011/19531250) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-88115287/2500000000) := imul_px (-759011/19531250) (-88115287/2500000000) hp16 hs16 (by norm_num)
  have hS16 : (-7327767687/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-7054500603/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (31692394313/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (3225887891/1000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (984047/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1989999/8388608) := rpow_mid 17 (by norm_num) rp332 rp333 h1 h2
  have hx17 : (3523229/1048576) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (3537251/1048576) := imul_nn (3523229/1048576) (3537251/1048576) hT hL17 (by norm_num)
  have hd17 := dtrig _ (6895/2048) (7011/1048576) (by norm_num) hx17
  have hc17 : (-9762627569/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-4866280533/5000000000) := cos_encl2 _ (6895/2048) (isub (-9762627569/10000000000) (-4866280533/5000000000) (imul_py (-4873851631/5000000000) (-9747485373/10000000000) pt263.1 hd17.1 (by norm_num)) (imul_nx (-14924307/10000000000) (14924307/10000000000) pt263.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-1148638799/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-2166877307/10000000000) := sin_encl2 _ (6895/2048) (iadd (-1148638799/5000000000) (-2166877307/10000000000) (imul_py (-174383/781250) (-446410501/2000000000) pt263.2 hd17.1 (by norm_num)) (imul_nx (-32587599/5000000000) (32587599/5000000000) pt263.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-2315952671/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-1141702833/5000000000) := imul_px (-2315952671/10000000000) (-1141702833/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (-544974819/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-508382109/10000000000) := imul_px (-544974819/10000000000) (-508382109/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (-3394297609/2000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-2049050859/1250000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (15573709747/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (31750496801/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (1911363/8388608) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (483267/2097152) := rpow_mid 18 (by norm_num) rp334 rp335 h1 h2
  have hx18 : (898575/262144) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (902129/262144) := imul_nn (898575/262144) (902129/262144) hT hL18 (by norm_num)
  have hd18 := dtrig _ (3517/1024) (1777/262144) (by norm_num) hx18
  have hc18 : (-959345883/1000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-4777042207/5000000000) := cos_encl2 _ (3517/1024) (isub (-959345883/1000000000) (-4777042207/5000000000) (imul_py (-1914776321/2000000000) (-9573661639/10000000000) pt264.1 hd18.1 (by norm_num)) (imul_nx (-783089/400000000) (783089/400000000) pt264.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-1476470701/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-176442361/625000000) := sin_encl2 _ (3517/1024) (iadd (-1476470701/5000000000) (-176442361/625000000) (imul_py (-2888042767/10000000000) (-2887976411/10000000000) pt264.2 hd18.1 (by norm_num)) (imul_nx (-12979727/2000000000) (12979727/2000000000) pt264.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-110535671/500000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1088459697/5000000000) := imul_px (-110535671/500000000) (-1088459697/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (-340237411/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-643244553/10000000000) := imul_px (-340237411/5000000000) (-643244553/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (-3836440293/2000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-9284663133/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (952092021/312500000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (3888406531/1250000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3718411/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3761431/16777216) := rpow_mid 19 (by norm_num) rp336 rp337 h1 h2
  have hx19 : (457693/131072) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (459555/131072) := imul_nn (457693/131072) (459555/131072) hT hL19 (by norm_num)
  have hd19 := dtrig _ (3583/1024) (931/131072) (by norm_num) hx19
  have hc19 : (-9392839071/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-467145033/500000000) := cos_encl2 _ (3583/1024) (isub (-9392839071/10000000000) (-467145033/500000000) (imul_py (-374719521/400000000) (-4683875853/5000000000) pt265.1 hd19.1 (by norm_num)) (imul_nx (-12425523/5000000000) (12425523/5000000000) pt265.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-142609041/400000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-3432056757/10000000000) := sin_encl2 _ (3583/1024) (iadd (-142609041/400000000) (-3432056757/10000000000) (imul_py (-3498685521/10000000000) (-3498597261/10000000000) pt265.2 hd19.1 (by norm_num)) (imul_nx (-8317563/1250000000) (8317563/1250000000) pt265.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-105293143/500000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-103535487/500000000) := imul_px (-105293143/500000000) (-103535487/500000000) hp19 hc19 (by norm_num)
  have hi19 : (-799319249/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-190165603/2500000000) := imul_px (-799319249/10000000000) (-190165603/2500000000) hp19 hs19 (by norm_num)
  have hS19 : (-851522573/400000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-10320018003/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (29667625423/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (7586647459/2500000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3622081/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3664721/16777216) := rpow_mid 20 (by norm_num) rp338 rp339 h1 h2
  have hx20 : (3724905/1048576) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (3740055/1048576) := imul_nn (3724905/1048576) (3740055/1048576) hT hL20 (by norm_num)
  have hd20 := dtrig _ (3645/1024) (7575/1048576) (by norm_num) hx20
  have hc20 : (-573027533/625000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-9109555063/10000000000) := cos_encl2 _ (3645/1024) (isub (-573027533/625000000) (-9109555063/10000000000) (imul_py (-9139117033/10000000000) (-4569439279/5000000000) pt266.1 hd20.1 (by norm_num)) (imul_nx (-5864699/2000000000) (5864699/2000000000) pt266.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-1031288043/2500000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-3993002773/10000000000) := sin_encl2 _ (3645/1024) (iadd (-1031288043/2500000000) (-3993002773/10000000000) (imul_py (-63423913/156250000) (-4059024513/10000000000) pt266.2 hd20.1 (by norm_num)) (imul_nx (-3301087/500000000) (3301087/500000000) pt266.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-1001351373/5000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1966687817/10000000000) := imul_px (-1001351373/5000000000) (-1966687817/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-901075113/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-431030377/5000000000) := imul_px (-901075113/10000000000) (-431030377/5000000000) hp20 hs20 (by norm_num)
  have hS20 : (-23290767071/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-22606723823/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (2876655031/1000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (14742264541/5000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3532769/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1787519/8388608) := rpow_mid 21 (by norm_num) rp340 rp341 h1 h2
  have hx21 : (3785849/1048576) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (3800967/1048576) := imul_nn (3785849/1048576) (3800967/1048576) hT hL21 (by norm_num)
  have hd21 := dtrig _ (7409/2048) (7559/1048576) (by norm_num) hx21
  have hc21 : (-1115125823/1250000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-8854699357/10000000000) := cos_encl2 _ (7409/2048) (isub (-1115125823/1250000000) (-8854699357/10000000000) (imul_py (-4443984221/5000000000) (-8887737499/10000000000) pt267.1 hd21.1 (by norm_num)) (imul_nx (-16519071/5000000000) (16519071/5000000000) pt267.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-929417153/2000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-1129705769/2500000000) := sin_encl2 _ (7409/2048) (iadd (-929417153/2000000000) (-1129705769/2500000000) (imul_py (-4583013963/10000000000) (-2291447439/5000000000) pt267.2 hd21.1 (by norm_num)) (imul_nx (-32035901/5000000000) (32035901/5000000000) pt267.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-1900967213/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-233066137/1250000000) := imul_px (-1900967213/10000000000) (-233066137/1250000000) hp21 hc21 (by norm_num)
  have hi21 : (-198048451/2000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-19030521/200000000) := imul_px (-198048451/2000000000) (-19030521/200000000) hp21 hs21 (by norm_num)
  have hS21 : (-6297933571/2500000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-24471252919/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (5555261611/2000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (3566625379/1250000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3449663/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (1745787/8388608) := rpow_mid 22 (by norm_num) rp342 rp343 h1 h2
  have hx22 : (1921741/524288) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (1929523/524288) := imul_nn (1921741/524288) (1929523/524288) hT hL22 (by norm_num)
  have hd22 := dtrig _ (3761/1024) (3891/524288) (by norm_num) hx22
  have hc22 : (-8659298373/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-4291931761/5000000000) := cos_encl2 _ (3761/1024) (isub (-8659298373/10000000000) (-4291931761/5000000000) (imul_py (-4310849833/5000000000) (-8621462229/10000000000) pt268.1 hd22.1 (by norm_num)) (imul_nx (-37598707/10000000000) (37598707/10000000000) pt268.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-160318039/312500000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-5002065949/10000000000) := sin_encl2 _ (3761/1024) (iadd (-160318039/312500000) (-5002065949/10000000000) (imul_py (-5066191359/10000000000) (-2533025919/5000000000) pt268.2 hd22.1 (by norm_num)) (imul_nx (-63985889/10000000000) (63985889/10000000000) pt268.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-225265183/1250000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-1764979147/10000000000) := imul_px (-225265183/1250000000) (-1764979147/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-266915463/2500000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-6428153/62500000) := imul_px (-266915463/2500000000) (-6428153/62500000) hp22 hs22 (by norm_num)
  have hS22 : (-6748463937/2500000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-13118116033/5000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (26708646203/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (3438062319/1250000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (210755/1048576) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (3413641/16777216) := rpow_mid 23 (by norm_num) rp344 rp345 h1 h2
  have hx23 : (1949565/524288) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (1957507/524288) := imul_nn (1949565/524288) (1957507/524288) hT hL23 (by norm_num)
  have hd23 := dtrig _ (7631/2048) (3971/524288) (by norm_num) hx23
  have hc23 : (-4190886911/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-1037244003/1250000000) := cos_encl2 _ (7631/2048) (isub (-4190886911/5000000000) (-1037244003/1250000000) (imul_py (-8339982533/10000000000) (-8339743313/10000000000) pt269.1 hd23.1 (by norm_num)) (imul_nx (-41791289/10000000000) (41791289/10000000000) pt269.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-1116167707/2000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-2727172427/5000000000) := sin_encl2 _ (7631/2048) (iadd (-1116167707/2000000000) (-2727172427/5000000000) (imul_py (-1379417707/2500000000) (-5517512561/10000000000) pt269.2 hd23.1 (by norm_num)) (imul_nx (-63167707/10000000000) (63167707/10000000000) pt269.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-852714979/5000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-1667818907/10000000000) := imul_px (-852714979/5000000000) (-1667818907/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-1135526851/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-219255533/2000000000) := imul_px (-1135526851/10000000000) (-219255533/2000000000) hp23 hs23 (by norm_num)
  have hS23 : (-14349642853/5000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-27904050973/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (3196639919/1250000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (26408220887/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3299435/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (208791/1048576) := rpow_mid 24 (by norm_num) rp346 rp347 h1 h2
  have hx24 : (987985/262144) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (991919/262144) := imul_nn (987985/262144) (991919/262144) hT hL24 (by norm_num)
  have hd24 := dtrig _ (3867/1024) (1967/262144) (by norm_num) hx24
  have hc24 : (-4048274843/5000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (-4003665993/5000000000) := cos_encl2 _ (3867/1024) (isub (-4048274843/5000000000) (-4003665993/5000000000) (imul_py (-322082167/400000000) (-8051827497/10000000000) pt270.1 hd24.1 (by norm_num)) (imul_nx (-44495511/10000000000) (44495511/10000000000) pt270.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24 : (-5849979/9765625) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (-2934687113/5000000000) := sin_encl2 _ (3867/1024) (iadd (-5849979/9765625) (-2934687113/5000000000) (imul_py (-592995983/1000000000) (-1482448223/2500000000) pt270.2 hd24.1 (by norm_num)) (imul_nx (-30209333/5000000000) (30209333/5000000000) pt270.1 hd24.2 (by norm_num)) (by norm_num))
  have hr24 : (-806086877/5000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (-1574735129/10000000000) := imul_px (-806086877/5000000000) (-1574735129/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (-238559173/2000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (-577140413/5000000000) := imul_px (-238559173/2000000000) (-577140413/5000000000) hp24 hs24 (by norm_num)
  have hS24 : (-1515572973/500000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (-14739393051/5000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (24380323487/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (25253940061/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (3231227/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (3272117/16777216) := rpow_mid 25 (by norm_num) rp348 rp349 h1 h2
  have hx25 : (4002351/1048576) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (4018641/1048576) := imul_nn (4002351/1048576) (4018641/1048576) hT hL25 (by norm_num)
  have hd25 := dtrig _ (7833/2048) (8145/1048576) (by norm_num) hx25
  have hc25 : (-7805137003/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (-3853421023/5000000000) := cos_encl2 _ (7833/2048) (isub (-7805137003/10000000000) (-3853421023/5000000000) (imul_py (-193902663/250000000) (-7755872529/10000000000) pt271.1 hd25.1 (by norm_num)) (imul_nx (-49030483/10000000000) (49030483/10000000000) pt271.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25 : (-6372363191/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (-6251678897/10000000000) := sin_encl2 _ (7833/2048) (iadd (-6372363191/10000000000) (-6251678897/10000000000) (imul_py (-3156058129/5000000000) (-631192583/1000000000) pt271.2 hd25.1 (by norm_num)) (imul_nx (-60246933/10000000000) (60246933/10000000000) pt271.1 hd25.2 (by norm_num)) (by norm_num))
  have hr25 : (-304452437/2000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (-148430801/1000000000) := imul_px (-304452437/2000000000) (-148430801/1000000000) hp25 hc25 (by norm_num)
  have hi25 : (-621411739/5000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (-150506151/1250000000) := imul_px (-621411739/5000000000) (-150506151/1250000000) hp25 hs25 (by norm_num)
  have hS25 : (-6366744329/2000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (-967596691/312500000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (23137500009/10000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (24049890853/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (3167023/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (400949/2097152) := rpow_mid 26 (by norm_num) rp350 rp351 h1 h2
  have hx26 : (4051591/1048576) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (4067705/1048576) := imul_nn (4051591/1048576) (4067705/1048576) hT hL26 (by norm_num)
  have hd26 := dtrig _ (7929/2048) (8057/1048576) (by norm_num) hx26
  have hc26 : (-60024439/80000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-1850088717/2500000000) := cos_encl2 _ (7929/2048) (isub (-60024439/80000000) (-1850088717/2500000000) (imul_py (-7451814861/10000000000) (-3725797441/5000000000) pt272.1 hd26.1 (by norm_num)) (imul_nx (-25620007/5000000000) (25620007/5000000000) pt272.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26 : (-1681468777/2500000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (-6611162423/10000000000) := sin_encl2 _ (7929/2048) (iadd (-1681468777/2500000000) (-6611162423/10000000000) (imul_py (-1333723439/2000000000) (-416776271/625000000) pt272.2 hd26.1 (by norm_num)) (imul_nx (-57257913/10000000000) (57257913/10000000000) pt272.1 hd26.2 (by norm_num)) (by norm_num))
  have hr26 : (-1434489417/10000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-698479833/5000000000) := imul_px (-1434489417/10000000000) (-698479833/5000000000) hp26 hc26 (by norm_num)
  have hi26 : (-321475613/2500000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (-155998047/1250000000) := imul_px (-321475613/2500000000) (-155998047/1250000000) hp26 hs26 (by norm_num)
  have hS26 : (-16634105531/5000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (-16180026889/5000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (21851597557/10000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (22801906477/10000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (1553223/8388608) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (196669/1048576) := rpow_mid 27 (by norm_num) rp352 rp353 h1 h2
  have hx27 : (4098523/1048576) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (4114981/1048576) := imul_nn (4098523/1048576) (4114981/1048576) hT hL27 (by norm_num)
  have hd27 := dtrig _ (8021/2048) (8229/1048576) (by norm_num) hx27
  have hc27 : (-899967317/1250000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-7089704029/10000000000) := cos_encl2 _ (8021/2048) (isub (-899967317/1250000000) (-7089704029/10000000000) (imul_py (-1786207823/2500000000) (-7144611273/10000000000) pt273.1 hd27.1 (by norm_num)) (imul_nx (-13726811/2500000000) (13726811/2500000000) pt273.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27 : (-1763149451/2500000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (-3470120069/5000000000) := sin_encl2 _ (8021/2048) (iadd (-1763149451/2500000000) (-3470120069/5000000000) (imul_py (-6996526697/10000000000) (-1399262249/2000000000) pt273.2 hd27.1 (by norm_num)) (imul_nx (-56071107/10000000000) (56071107/10000000000) pt273.1 hd27.2 (by norm_num)) (by norm_num))
  have hr27 : (-270073963/2000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-262543949/2000000000) := imul_px (-270073963/2000000000) (-262543949/2000000000) hp27 hc27 (by norm_num)
  have hi27 : (-82673273/625000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (-1285045219/10000000000) := imul_px (-82673273/625000000) (-1285045219/10000000000) hp27 hs27 (by norm_num)
  have hS27 : (-34618580877/10000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (-33672773523/10000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (20528825189/10000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (10758430629/5000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (1524585/8388608) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (772281/4194304) := rpow_mid 28 (by norm_num) rp354 rp355 h1 h2
  have hx28 : (4143489/1048576) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (4160127/1048576) := imul_nn (4143489/1048576) (4160127/1048576) hT hL28 (by norm_num)
  have hd28 := dtrig _ (8109/2048) (8319/1048576) (by norm_num) hx28
  have hc28 : (-1723897109/2500000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-3389795189/5000000000) := cos_encl2 _ (8109/2048) (isub (-1723897109/2500000000) (-3389795189/5000000000) (imul_py (-6837697003/10000000000) (-6837481811/10000000000) pt274.1 hd28.1 (by norm_num)) (imul_nx (-57891433/10000000000) (57891433/10000000000) pt274.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28 : (-3675613237/5000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (-3621250747/5000000000) := sin_encl2 _ (8109/2048) (iadd (-3675613237/5000000000) (-3621250747/5000000000) (imul_py (-7296978807/10000000000) (-7296749161/10000000000) pt274.2 hd28.1 (by norm_num)) (imul_nx (-54247667/10000000000) (54247667/10000000000) pt274.1 hd28.2 (by norm_num)) (by norm_num))
  have hr28 : (-1269658073/10000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-1232154583/10000000000) := imul_px (-1269658073/10000000000) (-1232154583/10000000000) hp28 hc28 (by norm_num)
  have hi28 : (-676776473/5000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (-658143111/5000000000) := imul_px (-676776473/5000000000) (-658143111/5000000000) hp28 hs28 (by norm_num)
  have hS28 : (-717764779/200000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (-17452464053/5000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (19175272243/10000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (5050143759/2500000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (2994905/16777216) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (758641/4194304) := rpow_mid 29 (by norm_num) rp356 rp357 h1 h2
  have hx29 : (4187385/1048576) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (4204295/1048576) := imul_nn (4187385/1048576) (4204295/1048576) hT hL29 (by norm_num)
  have hd29 := dtrig _ (8195/2048) (8455/1048576) (by norm_num) hx29
  have hc29 : (-1317288749/2000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-404001911/625000000) := cos_encl2 _ (8195/2048) (isub (-1317288749/2000000000) (-404001911/625000000) (imul_py (-3262671613/5000000000) (-1305026219/2000000000) pt275.1 hd29.1 (by norm_num)) (imul_nx (-61100519/10000000000) (61100519/10000000000) pt275.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29 : (-1526041519/2000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (-7524729443/10000000000) := sin_encl2 _ (8195/2048) (iadd (-1526041519/2000000000) (-7524729443/10000000000) (imul_py (-947198961/1250000000) (-151546907/200000000) pt275.2 hd29.1 (by norm_num)) (imul_nx (-52615907/10000000000) (52615907/10000000000) pt275.1 hd29.2 (by norm_num)) (by norm_num))
  have hr29 : (-595658573/5000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-230779141/2000000000) := imul_px (-595658573/5000000000) (-230779141/2000000000) hp29 hc29 (by norm_num)
  have hi29 : (-1380107003/10000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (-1343241323/10000000000) := imul_px (-1380107003/10000000000) (-1343241323/10000000000) hp29 hs29 (by norm_num)
  have hS29 : (-36210504/9765625) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (-36058823811/10000000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (444879131/250000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (18857333713/10000000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (2943397/16777216) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (2982769/16777216) := rpow_mid 30 (by norm_num) rp358 rp359 h1 h2
  have hx30 : (2114693/524288) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (2123131/524288) := imul_nn (2114693/524288) (2123131/524288) hT hL30 (by norm_num)
  have hd30 := dtrig _ (8277/2048) (4219/524288) (by norm_num) hx30
  have hc30 : (-1569956383/2500000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-6153562861/10000000000) := cos_encl2 _ (8277/2048) (isub (-1569956383/2500000000) (-6153562861/10000000000) (imul_py (-6216794841/10000000000) (-388537097/625000000) pt276.1 hd30.1 (by norm_num)) (imul_nx (-63030691/10000000000) (63030691/10000000000) pt276.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30 : (-3941372299/5000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-7782436601/10000000000) := sin_encl2 _ (8277/2048) (iadd (-3941372299/5000000000) (-7782436601/10000000000) (imul_py (-1958179351/2500000000) (-1566492759/2000000000) pt276.2 hd30.1 (by norm_num)) (imul_nx (-25013597/5000000000) (25013597/5000000000) pt276.1 hd30.2 (by norm_num)) (by norm_num))
  have hr30 : (-1116470631/10000000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-269895471/2500000000) := imul_px (-1116470631/10000000000) (-269895471/2500000000) hp30 hc30 (by norm_num)
  have hi30 : (-1401448621/10000000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-1365351709/10000000000) := imul_px (-1401448621/10000000000) (-1365351709/10000000000) hp30 hs30 (by norm_num)
  have hS30 : (-38196026727/10000000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-7427681139/2000000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (16393716619/10000000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (4372995501/2500000000) := SI_step 29 hI29 hi30 (by norm_num)
  have hL31 := logb31
  have hp31 : (1447211/8388608) ≤ (((31:ℕ)):ℝ)^(-σ) ∧ (((31:ℕ)):ℝ)^(-σ) ≤ (1466757/8388608) := rpow_mid 31 (by norm_num) rp360 rp361 h1 h2
  have hx31 : (4270319/1048576) ≤ t * Real.log (((31:ℕ)):ℝ) ∧ t * Real.log (((31:ℕ)):ℝ) ≤ (4287249/1048576) := imul_nn (4270319/1048576) (4287249/1048576) hT hL31 (by norm_num)
  have hd31 := dtrig _ (8357/2048) (8465/1048576) (by norm_num) hx31
  have hc31 : (-597130877/1000000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ≤ (-5840828147/10000000000) := cos_encl2 _ (8357/2048) (isub (-597130877/1000000000) (-5840828147/10000000000) (imul_py (-5906164687/10000000000) (-590597223/1000000000) pt277.1 hd31.1 (by norm_num)) (imul_nx (-65144083/10000000000) (65144083/10000000000) pt277.2 hd31.2 (by norm_num)) (by norm_num))
  have hs31 : (-8117203669/10000000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ≤ (-4010790759/5000000000) := sin_encl2 _ (8357/2048) (iadd (-8117203669/10000000000) (-4010790759/5000000000) (imul_py (-8069524069/10000000000) (-4034630559/5000000000) pt277.2 hd31.1 (by norm_num)) (imul_nx (-119199/25000000) (119199/25000000) pt277.1 hd31.2 (by norm_num)) (by norm_num))
  have hr31 : (-261022417/2500000000) ≤ rr 31 σ t ∧ rr 31 σ t ≤ (-251916371/2500000000) := imul_px (-261022417/2500000000) (-251916371/2500000000) hp31 hc31 (by norm_num)
  have hi31 : (-709650833/5000000000) ≤ ii 31 σ t ∧ ii 31 σ t ≤ (-691945613/5000000000) := imul_px (-709650833/5000000000) (-691945613/5000000000) hp31 hs31 (by norm_num)
  have hS31 : (-7848023279/2000000000) ≤ SR 31 σ t ∧ SR 31 σ t ≤ (-38146071179/10000000000) := SR_step 30 hS30 hr31 (by norm_num)
  have hI31 : (14974414953/10000000000) ≤ SI 31 σ t ∧ SI 31 σ t ≤ (8054045389/5000000000) := SI_step 30 hI30 hi31 (by norm_num)
  have hL32 := logb32
  have hp32 : (2847777/16777216) ≤ (((32:ℕ)):ℝ)^(-σ) ∧ (((32:ℕ)):ℝ)^(-σ) ≤ (1443299/8388608) := rpow_mid 32 (by norm_num) rp362 rp363 h1 h2
  have hx32 : (1077395/262144) ≤ t * Real.log (((32:ℕ)):ℝ) ∧ t * Real.log (((32:ℕ)):ℝ) ≤ (1081709/262144) := imul_nn (1077395/262144) (1081709/262144) hT hL32 (by norm_num)
  have hd32 := dtrig _ (4217/1024) (2157/262144) (by norm_num) hx32
  have hc32 : (-5666845319/10000000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ≤ (-1106059843/2000000000) := cos_encl2 _ (4217/1024) (isub (-5666845319/10000000000) (-1106059843/2000000000) (imul_py (-699833379/1250000000) (-2799238751/5000000000) pt278.1 hd32.1 (by norm_num)) (imul_nx (-68178287/10000000000) (68178287/10000000000) pt278.2 hd32.2 (by norm_num)) (by norm_num))
  have hs32 : (-2082973607/2500000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ≤ (-8239478883/10000000000) := sin_encl2 _ (4217/1024) (iadd (-2082973607/2500000000) (-8239478883/10000000000) (imul_py (-1035728363/1250000000) (-8285546407/10000000000) pt278.2 hd32.1 (by norm_num)) (imul_nx (-11516881/2500000000) (11516881/2500000000) pt278.1 hd32.2 (by norm_num)) (by norm_num))
  have hr32 : (-975007079/10000000000) ≤ rr 32 σ t ∧ rr 32 σ t ≤ (-938717061/10000000000) := imul_px (-975007079/10000000000) (-938717061/10000000000) hp32 hc32 (by norm_num)
  have hi32 : (-1433541167/10000000000) ≤ ii 32 σ t ∧ ii 32 σ t ≤ (-1398575213/10000000000) := imul_px (-1433541167/10000000000) (-1398575213/10000000000) hp32 hs32 (by norm_num)
  have hS32 : (-20107561737/5000000000) ≤ SR 32 σ t ∧ SR 32 σ t ≤ (-488559853/125000000) := SR_step 31 hS31 hr32 (by norm_num)
  have hI32 : (6770436893/5000000000) ≤ SI 32 σ t ∧ SI 32 σ t ≤ (2941903113/2000000000) := SI_step 31 hI31 hi32 (by norm_num)
  have hL33 := logb33
  have hp33 : (1401643/8388608) ≤ (((33:ℕ)):ℝ)^(-σ) ∧ (((33:ℕ)):ℝ)^(-σ) ≤ (1420921/8388608) := rpow_mid 33 (by norm_num) rp364 rp365 h1 h2
  have hx33 : (4347963/1048576) ≤ t * Real.log (((33:ℕ)):ℝ) ∧ t * Real.log (((33:ℕ)):ℝ) ≤ (4365253/1048576) := imul_nn (4347963/1048576) (4365253/1048576) hT hL33 (by norm_num)
  have hd33 := dtrig _ (8509/2048) (8645/1048576) (by norm_num) hx33
  have hc33 : (-1072300367/2000000000) ≤ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ≤ (-5221408379/10000000000) := cos_encl2 _ (8509/2048) (isub (-1072300367/2000000000) (-5221408379/10000000000) (imul_py (-5291545027/10000000000) (-5291365187/10000000000) pt279.1 hd33.1 (by norm_num)) (imul_nx (-8744601/1250000000) (8744601/1250000000) pt279.2 hd33.2 (by norm_num)) (by norm_num))
  have hs33 : (-8528881151/10000000000) ≤ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ≤ (-844134033/1000000000) := sin_encl2 _ (8509/2048) (iadd (-8528881151/10000000000) (-844134033/1000000000) (imul_py (-8485254931/10000000000) (-169699331/200000000) pt279.2 hd33.1 (by norm_num)) (imul_nx (-2181311/500000000) (2181311/500000000) pt279.1 hd33.2 (by norm_num)) (by norm_num))
  have hr33 : (-45408431/500000000) ≤ rr 33 σ t ∧ rr 33 σ t ≤ (-436219603/5000000000) := imul_px (-45408431/500000000) (-436219603/5000000000) hp33 hc33 (by norm_num)
  have hi33 : (-722340723/5000000000) ≤ ii 33 σ t ∧ ii 33 σ t ≤ (-282090797/2000000000) := imul_px (-722340723/5000000000) (-282090797/2000000000) hp33 hs33 (by norm_num)
  have hS33 : (-20561646047/5000000000) ≤ SR 33 σ t ∧ SR 33 σ t ≤ (-19978613723/5000000000) := SR_step 32 hS32 hr33 (by norm_num)
  have hI33 : (604809617/500000000) ≤ SI 33 σ t ∧ SI 33 σ t ≤ (664953079/500000000) := SI_step 32 hI32 hi33 (by norm_num)
  have hL34 := logb34
  have hp34 : (690197/4194304) ≤ (((34:ℕ)):ℝ)^(-σ) ∧ (((34:ℕ)):ℝ)^(-σ) ≤ (2799085/16777216) := rpow_mid 34 (by norm_num) rp366 rp367 h1 h2
  have hx34 : (2192595/524288) ≤ t * Real.log (((34:ℕ)):ℝ) ∧ t * Real.log (((34:ℕ)):ℝ) ≤ (2201389/524288) := imul_nn (2192595/524288) (2201389/524288) hT hL34 (by norm_num)
  have hd34 := dtrig _ (4291/1024) (4397/524288) (by norm_num) hx34
  have hc34 : (-5058493791/10000000000) ≤ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ≤ (-4912920769/10000000000) := cos_encl2 _ (4291/1024) (isub (-5058493791/10000000000) (-4912920769/10000000000) (imul_py (-99715899/200000000) (-498561961/1000000000) pt280.1 hd34.1 (by norm_num)) (imul_nx (-72698841/10000000000) (72698841/10000000000) pt280.2 hd34.2 (by norm_num)) (by norm_num))
  have hs34 : (-8710253737/10000000000) ≤ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ≤ (-8626321031/10000000000) := sin_encl2 _ (4291/1024) (iadd (-8710253737/10000000000) (-8626321031/10000000000) (imul_py (-8668439809/10000000000) (-8668134959/10000000000) pt280.2 hd34.1 (by norm_num)) (imul_nx (-5226741/1250000000) (5226741/1250000000) pt280.1 hd34.2 (by norm_num)) (by norm_num))
  have hr34 : (-843951351/10000000000) ≤ rr 34 σ t ∧ rr 34 σ t ≤ (-202112387/2500000000) := imul_px (-843951351/10000000000) (-202112387/2500000000) hp34 hc34 (by norm_num)
  have hi34 : (-726602691/5000000000) ≤ ii 34 σ t ∧ ii 34 σ t ≤ (-283902211/2000000000) := imul_px (-726602691/5000000000) (-283902211/2000000000) hp34 hs34 (by norm_num)
  have hS34 : (-8393448689/2000000000) ≤ SR 34 σ t ∧ SR 34 σ t ≤ (-20382838497/5000000000) := SR_step 33 hS33 hr34 (by norm_num)
  have hI34 : (5321493479/5000000000) ≤ SI 34 σ t ∧ SI 34 σ t ≤ (475182021/400000000) := SI_step 33 hI33 hi34 (by norm_num)
  have hL35 := logb35
  have hp35 : (1360069/8388608) ≤ (((35:ℕ)):ℝ)^(-σ) ∧ (((35:ℕ)):ℝ)^(-σ) ≤ (344773/2097152) := rpow_mid 35 (by norm_num) rp368 rp369 h1 h2
  have hx35 : (4420935/1048576) ≤ t * Real.log (((35:ℕ)):ℝ) ∧ t * Real.log (((35:ℕ)):ℝ) ≤ (4438713/1048576) := imul_nn (4420935/1048576) (4438713/1048576) hT hL35 (by norm_num)
  have hd35 := dtrig _ (2163/512) (8889/1048576) (by norm_num) hx35
  have hc35 : (-952308329/2000000000) ≤ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ≤ (-4611602007/10000000000) := cos_encl2 _ (2163/512) (isub (-952308329/2000000000) (-4611602007/10000000000) (imul_py (-2343328013/5000000000) (-2343243813/5000000000) pt281.1 hd35.1 (by norm_num)) (imul_nx (-74885619/10000000000) (74885619/10000000000) pt281.2 hd35.2 (by norm_num)) (by norm_num))
  have hs35 : (-8873486353/10000000000) ≤ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ≤ (-1758741879/2000000000) := sin_encl2 _ (2163/512) (iadd (-8873486353/10000000000) (-1758741879/2000000000) (imul_py (-441687829/500000000) (-138022487/156250000) pt281.2 hd35.1 (by norm_num)) (imul_nx (-39729773/10000000000) (39729773/10000000000) pt281.1 hd35.2 (by norm_num)) (by norm_num))
  have hr35 : (-782800197/10000000000) ≤ rr 35 σ t ∧ rr 35 σ t ≤ (-747692219/10000000000) := imul_px (-782800197/10000000000) (-747692219/10000000000) hp35 hc35 (by norm_num)
  have hi35 : (-729403141/5000000000) ≤ ii 35 σ t ∧ ii 35 σ t ≤ (-1425749247/10000000000) := imul_px (-729403141/5000000000) (-1425749247/10000000000) hp35 hs35 (by norm_num)
  have hS35 : (-21375021821/5000000000) ≤ SR 35 σ t ∧ SR 35 σ t ≤ (-41513369213/10000000000) := SR_step 34 hS34 hr35 (by norm_num)
  have hI35 : (2296045169/2500000000) ≤ SI 35 σ t ∧ SI 35 σ t ≤ (5226900639/5000000000) := SI_step 34 hI34 hi35 (by norm_num)
  have hL36 := logb36
  have hp36 : (2681207/16777216) ≤ (((36:ℕ)):ℝ)^(-σ) ∧ (((36:ℕ)):ℝ)^(-σ) ≤ (84969/524288) := rpow_mid 36 (by norm_num) rp370 rp371 h1 h2
  have hx36 : (4456269/1048576) ≤ t * Real.log (((36:ℕ)):ℝ) ∧ t * Real.log (((36:ℕ)):ℝ) ≤ (4474035/1048576) := imul_nn (4456269/1048576) (4474035/1048576) hT hL36 (by norm_num)
  have hd36 := dtrig _ (8721/2048) (8883/1048576) (by norm_num) hx36
  have hc36 : (-4462560959/10000000000) ≤ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ≤ (-4310143563/10000000000) := cos_encl2 _ (8721/2048) (isub (-4462560959/10000000000) (-4310143563/10000000000) (imul_py (-4386430961/10000000000) (-4386273561/10000000000) pt282.1 hd36.1 (by norm_num)) (imul_nx (-38064999/5000000000) (38064999/5000000000) pt282.2 hd36.2 (by norm_num)) (by norm_num))
  have hs36 : (-9023773171/10000000000) ≤ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ≤ (-4474565749/5000000000) := sin_encl2 _ (8721/2048) (iadd (-9023773171/10000000000) (-4474565749/5000000000) (imul_py (-8986613569/10000000000) (-89862911/100000000) pt282.2 hd36.1 (by norm_num)) (imul_nx (-18579801/5000000000) (18579801/5000000000) pt282.1 hd36.2 (by norm_num)) (by norm_num))
  have hr36 : (-452017/6250000) ≤ rr 36 σ t ∧ rr 36 σ t ≤ (-688814347/10000000000) := imul_px (-452017/6250000) (-688814347/10000000000) hp36 hc36 (by norm_num)
  have hi36 : (-292488473/2000000000) ≤ ii 36 σ t ∧ ii 36 σ t ≤ (-14301821/100000000) := imul_px (-292488473/2000000000) (-14301821/100000000) hp36 hs36 (by norm_num)
  have hS36 : (-21736635421/5000000000) ≤ SR 36 σ t ∧ SR 36 σ t ≤ (-1055054589/250000000) := SR_step 35 hS35 hr36 (by norm_num)
  have hI36 : (7721738311/10000000000) ≤ SI 36 σ t ∧ SI 36 σ t ≤ (4511809589/5000000000) := SI_step 35 hI35 hi36 (by norm_num)
  have hL37 := logb37
  have hp37 : (2643877/16777216) ≤ (((37:ℕ)):ℝ)^(-σ) ∧ (((37:ℕ)):ℝ)^(-σ) ≤ (2681439/16777216) := rpow_mid 37 (by norm_num) rp372 rp373 h1 h2
  have hx37 : (4490341/1048576) ≤ t * Real.log (((37:ℕ)):ℝ) ∧ t * Real.log (((37:ℕ)):ℝ) ≤ (4508571/1048576) := imul_nn (4490341/1048576) (4508571/1048576) hT hL37 (by norm_num)
  have hd37 := dtrig _ (2197/512) (9115/1048576) (by norm_num) hx37
  have hc37 : (-833892869/2000000000) ≤ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ≤ (-1002665599/2500000000) := cos_encl2 _ (2197/512) (isub (-833892869/2000000000) (-1002665599/2500000000) (imul_py (-2045070319/5000000000) (-4089986103/10000000000) pt283.1 hd37.1 (by norm_num)) (imul_nx (-79323707/10000000000) (79323707/10000000000) pt283.2 hd37.2 (by norm_num)) (by norm_num))
  have hs37 : (-9160835329/10000000000) ≤ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ≤ (-9089381487/10000000000) := sin_encl2 _ (2197/512) (iadd (-9160835329/10000000000) (-9089381487/10000000000) (imul_py (-4562640397/5000000000) (-4562468011/5000000000) pt283.2 hd37.1 (by norm_num)) (imul_nx (-7110907/2000000000) (7110907/2000000000) pt283.1 hd37.2 (by norm_num)) (by norm_num))
  have hr37 : (-333194861/5000000000) ≤ rr 37 σ t ∧ rr 37 σ t ≤ (-79003707/1250000000) := imul_px (-333194861/5000000000) (-79003707/1250000000) hp37 hc37 (by norm_num)
  have hi37 : (-58565667/400000000) ≤ ii 37 σ t ∧ ii 37 σ t ≤ (-89523221/625000000) := imul_px (-58565667/400000000) (-89523221/625000000) hp37 hs37 (by norm_num)
  have hS37 : (-11034915141/2500000000) ≤ SR 37 σ t ∧ SR 37 σ t ≤ (-1338569163/312500000) := SR_step 36 hS36 hr37 (by norm_num)
  have hI37 : (1564399159/2500000000) ≤ SI 37 σ t ∧ SI 37 σ t ≤ (3795623821/5000000000) := SI_step 36 hI36 hi37 (by norm_num)
  have hL38 := logb38
  have hp38 : (1304021/8388608) ≤ (((38:ℕ)):ℝ)^(-σ) ∧ (((38:ℕ)):ℝ)^(-σ) ≤ (1322685/8388608) := rpow_mid 38 (by norm_num) rp374 rp375 h1 h2
  have hx38 : (565383/131072) ≤ t * Real.log (((38:ℕ)):ℝ) ∧ t * Real.log (((38:ℕ)):ℝ) ≤ (567673/131072) := imul_nn (565383/131072) (567673/131072) hT hL38 (by norm_num)
  have hd38 := dtrig _ (2213/512) (1145/131072) (by norm_num) hx38
  have hc38 : (-485477229/1250000000) ≤ Real.cos (t * Real.log (((38:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((38:ℕ)):ℝ)) ≤ (-744417431/2000000000) := cos_encl2 _ (2213/512) (isub (-485477229/1250000000) (-744417431/2000000000) (imul_py (-475378131/1250000000) (-3802879939/10000000000) pt284.1 hd38.1 (by norm_num)) (imul_nx (-5049549/625000000) (5049549/625000000) pt284.2 hd38.2 (by norm_num)) (by norm_num))
  have hs38 : (-2320460867/2500000000) ≤ Real.sin (t * Real.log (((38:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((38:ℕ)):ℝ)) ≤ (-9215046733/10000000000) := sin_encl2 _ (2213/512) (iadd (-2320460867/2500000000) (-9215046733/10000000000) (imul_py (-4624310773/5000000000) (-1849653731/2000000000) pt284.2 hd38.1 (by norm_num)) (imul_nx (-16610961/5000000000) (16610961/5000000000) pt284.1 hd38.2 (by norm_num)) (by norm_num))
  have hr38 : (-306193089/5000000000) ≤ rr 38 σ t ∧ rr 38 σ t ≤ (-289301861/5000000000) := imul_px (-306193089/5000000000) (-289301861/5000000000) hp38 hc38 (by norm_num)
  have hi38 : (-1463527099/10000000000) ≤ ii 38 σ t ∧ ii 38 σ t ≤ (-179061509/1250000000) := imul_px (-1463527099/10000000000) (-179061509/1250000000) hp38 hs38 (by norm_num)
  have hS38 : (-22376023371/5000000000) ≤ SR 38 σ t ∧ SR 38 σ t ≤ (-21706408469/5000000000) := SR_step 37 hS37 hr38 (by norm_num)
  have hI38 : (4794069537/10000000000) ≤ SI 38 σ t ∧ SI 38 σ t ≤ (615875557/1000000000) := SI_step 37 hI37 hi38 (by norm_num)
  have hL39 := logb39
  have hp39 : (2573605/16777216) ≤ (((39:ℕ)):ℝ)^(-σ) ∧ (((39:ℕ)):ℝ)^(-σ) ≤ (2610705/16777216) := rpow_mid 39 (by norm_num) rp376 rp377 h1 h2
  have hx39 : (4555805/1048576) ≤ t * Real.log (((39:ℕ)):ℝ) ∧ t * Real.log (((39:ℕ)):ℝ) ≤ (4574179/1048576) := imul_nn (4555805/1048576) (4574179/1048576) hT hL39 (by norm_num)
  have hd39 := dtrig _ (2229/512) (9187/1048576) (by norm_num) hx39
  have hc39 : (-359422831/1000000000) ≤ Real.cos (t * Real.log (((39:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((39:ℕ)):ℝ)) ≤ (-214376789/625000000) := cos_encl2 _ (2229/512) (isub (-359422831/1000000000) (-214376789/625000000) (imul_py (-3512195869/10000000000) (-702412213/2000000000) pt285.1 hd39.1 (by norm_num)) (imul_nx (-82032441/10000000000) (82032441/10000000000) pt285.2 hd39.2 (by norm_num)) (by norm_num))
  have hs39 : (-9393702949/10000000000) ≤ Real.sin (t * Real.log (((39:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((39:ℕ)):ℝ)) ≤ (-233295001/250000000) := sin_encl2 _ (2229/512) (iadd (-9393702949/10000000000) (-233295001/250000000) (imul_py (-374517247/400000000) (-4681285907/5000000000) pt285.2 hd39.1 (by norm_num)) (imul_nx (-15385887/5000000000) (15385887/5000000000) pt285.1 hd39.2 (by norm_num)) (by norm_num))
  have hr39 : (-279649193/5000000000) ≤ rr 39 σ t ∧ rr 39 σ t ≤ (-105232463/2000000000) := imul_px (-279649193/5000000000) (-105232463/2000000000) hp39 hc39 (by norm_num)
  have hi39 : (-146175547/1000000000) ≤ ii 39 σ t ∧ ii 39 σ t ≤ (-715743519/5000000000) := imul_px (-146175547/1000000000) (-715743519/5000000000) hp39 hs39 (by norm_num)
  have hS39 : (-5663918141/1250000000) ≤ SR 39 σ t ∧ SR 39 σ t ≤ (-43938979253/10000000000) := SR_step 38 hS38 hr39 (by norm_num)
  have hI39 : (3332314067/10000000000) ≤ SI 39 σ t ∧ SI 39 σ t ≤ (1181817133/2500000000) := SI_step 38 hI38 hi39 (by norm_num)
  have hL40 := logb40
  have hp40 : (2540477/16777216) ≤ (((40:ℕ)):ℝ)^(-σ) ∧ (((40:ℕ)):ℝ)^(-σ) ≤ (2577355/16777216) := rpow_mid 40 (by norm_num) rp378 rp379 h1 h2
  have hx40 : (2293513/524288) ≤ t * Real.log (((40:ℕ)):ℝ) ∧ t * Real.log (((40:ℕ)):ℝ) ≤ (2302711/524288) := imul_nn (2293513/524288) (2302711/524288) hT hL40 (by norm_num)
  have hd40 := dtrig _ (8977/2048) (4599/524288) (by norm_num) hx40
  have hc40 : (-1657407327/5000000000) ≤ Real.cos (t * Real.log (((40:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((40:ℕ)):ℝ)) ≤ (-3148666839/10000000000) := cos_encl2 _ (8977/2048) (isub (-1657407327/5000000000) (-3148666839/10000000000) (imul_py (-807950729/2500000000) (-3231678577/10000000000) pt286.1 hd40.1 (by norm_num)) (imul_nx (-41505869/5000000000) (41505869/5000000000) pt286.2 hd40.2 (by norm_num)) (by norm_num))
  have hs40 : (-9491723171/10000000000) ≤ Real.sin (t * Real.log (((40:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((40:ℕ)):ℝ)) ≤ (-4717330501/5000000000) := sin_encl2 _ (8977/2048) (iadd (-9491723171/10000000000) (-4717330501/5000000000) (imul_py (-946337413/1000000000) (-9463010043/10000000000) pt286.2 hd40.1 (by norm_num)) (imul_nx (-28349041/10000000000) (28349041/10000000000) pt286.1 hd40.2 (by norm_num)) (by norm_num))
  have hr40 : (-509229549/10000000000) ≤ rr 40 σ t ∧ rr 40 σ t ≤ (-7449757/156250000) := imul_px (-509229549/10000000000) (-7449757/156250000) hp40 hc40 (by norm_num)
  have hi40 : (-729070311/5000000000) ≤ ii 40 σ t ∧ ii 40 σ t ≤ (-1428636269/10000000000) := imul_px (-729070311/5000000000) (-1428636269/10000000000) hp40 hs40 (by norm_num)
  have hS40 : (-45820574677/10000000000) ≤ SR 40 σ t ∧ SR 40 σ t ≤ (-44415763701/10000000000) := SR_step 39 hS39 hr40 (by norm_num)
  have hI40 : (374834689/2000000000) ≤ SI 40 σ t ∧ SI 40 σ t ≤ (3298632263/10000000000) := SI_step 39 hI39 hi40 (by norm_num)
  have hL41 := logb41
  have hp41 : (2508579/16777216) ≤ (((41:ℕ)):ℝ)^(-σ) ∧ (((41:ℕ)):ℝ)^(-σ) ≤ (2545239/16777216) := rpow_mid 41 (by norm_num) rp380 rp381 h1 h2
  have hx41 : (2308819/524288) ≤ t * Real.log (((41:ℕ)):ℝ) ∧ t * Real.log (((41:ℕ)):ℝ) ≤ (2318125/524288) := imul_nn (2308819/524288) (2318125/524288) hT hL41 (by norm_num)
  have hd41 := dtrig _ (9037/2048) (4653/524288) (by norm_num) hx41
  have hc41 : (-3037999011/10000000000) ≤ Real.cos (t * Real.log (((41:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((41:ℕ)):ℝ)) ≤ (-2868301577/10000000000) := cos_encl2 _ (9037/2048) (isub (-3037999011/10000000000) (-2868301577/10000000000) (imul_py (-1476604223/5000000000) (-1476546071/5000000000) pt287.1 hd41.1 (by norm_num)) (imul_nx (-16958113/2000000000) (16958113/2000000000) pt287.2 hd41.2 (by norm_num)) (by norm_num))
  have hs41 : (-9580190773/10000000000) ≤ Real.sin (t * Real.log (((41:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((41:ℕ)):ℝ)) ≤ (-4763697849/5000000000) := sin_encl2 _ (9037/2048) (iadd (-9580190773/10000000000) (-4763697849/5000000000) (imul_py (-9553981363/10000000000) (-2388401277/2500000000) pt287.2 hd41.1 (by norm_num)) (imul_nx (-2620941/1000000000) (2620941/1000000000) pt287.1 hd41.2 (by norm_num)) (by norm_num))
  have hr41 : (-115222239/2500000000) ≤ rr 41 σ t ∧ rr 41 σ t ≤ (-214438471/5000000000) := imul_px (-115222239/2500000000) (-214438471/5000000000) hp41 hc41 (by norm_num)
  have hi41 : (-1453392219/10000000000) ≤ ii 41 σ t ∧ ii 41 σ t ≤ (-1424564407/10000000000) := imul_px (-1453392219/10000000000) (-1424564407/10000000000) hp41 hs41 (by norm_num)
  have hS41 : (-46281463633/10000000000) ≤ SR 41 σ t ∧ SR 41 σ t ≤ (-44844640643/10000000000) := SR_step 40 hS40 hr41 (by norm_num)
  have hI41 : (210390613/5000000000) ≤ SI 41 σ t ∧ SI 41 σ t ≤ (117129241/625000000) := SI_step 40 hI40 hi41 (by norm_num)
  have hL42 := logb42
  have hp42 : (2477835/16777216) ≤ (((42:ℕ)):ℝ)^(-σ) ∧ (((42:ℕ)):ℝ)^(-σ) ≤ (1257141/8388608) := rpow_mid 42 (by norm_num) rp454 rp455 h1 h2
  have hx42 : (2323981/524288) ≤ t * Real.log (((42:ℕ)):ℝ) ∧ t * Real.log (((42:ℕ)):ℝ) ≤ (2333171/524288) := imul_nn (2323981/524288) (2333171/524288) hT hL42 (by norm_num)
  have hd42 := dtrig _ (1137/256) (4595/524288) (by norm_num) hx42
  have hc42 : (-690307197/2500000000) ≤ Real.cos (t * Real.log (((42:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((42:ℕ)):ℝ)) ≤ (-2592237099/10000000000) := cos_encl2 _ (1137/256) (isub (-690307197/2500000000) (-2592237099/10000000000) (imul_py (-2676784347/10000000000) (-133834077/500000000) pt288.1 hd42.1 (by norm_num)) (imul_nx (-84444441/10000000000) (84444441/10000000000) pt288.2 hd42.2 (by norm_num)) (by norm_num))
  have hs42 : (-9658543113/10000000000) ≤ Real.sin (t * Real.log (((42:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((42:ℕ)):ℝ)) ≤ (-9611252959/10000000000) := sin_encl2 _ (1137/256) (iadd (-9658543113/10000000000) (-9611252959/10000000000) (imul_py (-481754153/500000000) (-2408678253/2500000000) pt288.2 hd42.1 (by norm_num)) (imul_nx (-23460053/10000000000) (23460053/10000000000) pt288.1 hd42.2 (by norm_num)) (by norm_num))
  have hr42 : (-206902857/5000000000) ≤ rr 42 σ t ∧ rr 42 σ t ≤ (-47856091/1250000000) := imul_px (-206902857/5000000000) (-47856091/1250000000) hp42 hc42 (by norm_num)
  have hi42 : (-1447457141/10000000000) ≤ ii 42 σ t ∧ ii 42 σ t ≤ (-709745257/5000000000) := imul_px (-1447457141/10000000000) (-709745257/5000000000) hp42 hs42 (by norm_num)
  have hS42 : (-46695269347/10000000000) ≤ SR 42 σ t ∧ SR 42 σ t ≤ (-45227489371/10000000000) := SR_step 41 hS41 hr42 (by norm_num)
  have hI42 : (-205335183/2000000000) ≤ SI 42 σ t ∧ SI 42 σ t ≤ (227288671/5000000000) := SI_step 41 hI41 hi42 (by norm_num)
  have e1 := imul_nx (5520933761/2500000000) (11491413941/5000000000) hM hS42 (by norm_num)
  have e2 := imul_px (-305596503/2500000000) (135307787/2500000000) hT hI42 (by norm_num)
  have e3 := icmul (-4344959997/2500000000) (-1004977911/625000000) (((42:ℕ)):ℝ) (by positivity) hr42 (by norm_num)
  have hPR : (870377261/2500000000) ≤ PRe 42 σ t ∧ PRe 42 σ t ≤ (3722206227/5000000000) := iadd (870377261/2500000000) (3722206227/5000000000) (iadd (2607668629/1250000000) (2352405903/1000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-55596555067/10000000000) (-2145479027/400000000) hT hS42 (by norm_num)
  have f2 := imul_nx (-111868643/5000000000) (126329263/2500000000) hM hI42 (by norm_num)
  have f3 := icmul (-30396599961/5000000000) (-14904650397/2500000000) (((42:ℕ)):ℝ) (by positivity) hi42 (by norm_num)
  have hPI : (3516729469/10000000000) ≤ PIm 42 σ t ∧ PIm 42 σ t ≤ (7379961533/10000000000) := isub (3516729469/10000000000) (7379961533/10000000000) (isub (-56101872119/10000000000) (-53413238389/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (870377261/2500000000)^2 ≤ PRe 42 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3516729469/10000000000)^2 ≤ PIm 42 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 42 σ t (65/128) (131/256) (381/320) (1257141/8388608) (870377261/2500000000) (3516729469/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp42.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx7 (σ t : ℝ) (h1 : (131/256) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (759/640) ≤ t) (h4 : t ≤ (381/320)) : ZC σ t := by
  refine ⟨37, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (759/640) ≤ t ∧ t ≤ (381/320) := ⟨h3, h4⟩
  have hM : (-125/256) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11767313/16777216) := rpow_mid 2 (by norm_num) rp382 rp383 h1 h2
  have hx2 : (107745/131072) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (108191/131072) := imul_nn (107745/131072) (108191/131072) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1687/2048) (223/131072) (by norm_num) hx2
  have hc2 : (1356479413/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (6807372099/10000000000) := cos_encl2 _ (1687/2048) (isub (1356479413/2000000000) (6807372099/10000000000) (imul_nn (424679979/625000000) (13589779/20000000) pt248.1 hd2.1 (by norm_num)) (imul_px (-12482599/10000000000) (12482599/10000000000) pt248.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (7325286273/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (7348417933/10000000000) := sin_encl2 _ (1687/2048) (iadd (7325286273/10000000000) (7348417933/10000000000) (imul_nn (7336846793/10000000000) (7336857413/10000000000) pt248.2 hd2.1 (by norm_num)) (imul_px (-289013/250000000) (289013/250000000) pt248.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2372108487/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (596824871/1250000000) := imul_nn (2372108487/5000000000) (596824871/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (512396239/1000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2577040609/5000000000) := imul_nn (512396239/1000000000) (2577040609/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (7372108487/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1846824871/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (512396239/1000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2577040609/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9562427/16777216) := rpow_mid 3 (by norm_num) rp384 rp385 h1 h2
  have hx3 : (683087/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (686001/524288) := imul_nn (683087/524288) (686001/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1337/1024) (1457/524288) (by norm_num) hx3
  have hc3 : (2593539987/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2647188157/10000000000) := cos_encl2 _ (1337/1024) (isub (2593539987/10000000000) (2647188157/10000000000) (imul_nn (655089753/2500000000) (655092283/2500000000) pt249.1 hd3.1 (by norm_num)) (imul_px (-1072761/400000000) (1072761/400000000) pt249.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (482162961/500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9657860537/10000000000) := sin_encl2 _ (1337/1024) (iadd (482162961/500000000) (9657860537/10000000000) (imul_nn (1930108249/2000000000) (603161157/625000000) pt249.2 hd3.1 (by norm_num)) (imul_px (-291281/400000000) (291281/400000000) pt249.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (367974057/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1508804769/10000000000) := imul_nn (367974057/2500000000) (1508804769/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2736390599/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1100928621/2000000000) := imul_nn (2736390599/5000000000) (1100928621/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (8108056601/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16283403737/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2649185897/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10658724323/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8253433/16777216) := rpow_mid 4 (by norm_num) rp386 rp387 h1 h2
  have hx4 : (107745/65536) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (108191/65536) := imul_nn (107745/65536) (108191/65536) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1687/1024) (223/65536) (by norm_num) hx4
  have hc4 : (-199955623/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-731963751/10000000000) := cos_encl2 _ (1687/1024) (isub (-199955623/2500000000) (-731963751/10000000000) (imul_py (-765895339/10000000000) (-95736363/1250000000) pt250.1 hd4.1 (by norm_num)) (imul_px (-33927153/10000000000) (33927153/10000000000) pt250.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (1993592647/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9973233199/10000000000) := sin_encl2 _ (1687/1024) (iadd (1993592647/2000000000) (9973233199/10000000000) (imul_nn (1994113871/2000000000) (9970627079/10000000000) pt250.2 hd4.1 (by norm_num)) (imul_nx (-65153/250000000) (65153/250000000) pt250.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-39346703/1000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-89534883/2500000000) := imul_px (-39346703/1000000000) (-89534883/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (195087349/400000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4906261683/10000000000) := imul_nn (195087349/400000000) (4906261683/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (3955661543/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3185052841/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (15473927313/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7782493003/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7362817/16777216) := rpow_mid 5 (by norm_num) rp388 rp389 h1 h2
  have hx5 : (2001409/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2009599/1048576) := imul_nn (2001409/1048576) (2009599/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3917/2048) (4095/1048576) (by norm_num) hx5
  have hc5 : (-423580183/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1657514107/5000000000) := cos_encl2 _ (3917/2048) (isub (-423580183/1250000000) (-1657514107/5000000000) (imul_py (-167592381/500000000) (-1675911029/5000000000) pt251.1 hd5.1 (by norm_num)) (imul_px (-9198461/2500000000) (9198461/2500000000) pt251.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9408362357/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4717307061/5000000000) := sin_encl2 _ (3917/2048) (iadd (9408362357/10000000000) (4717307061/5000000000) (imul_nn (2355363079/2500000000) (9421524163/10000000000) pt251.2 hd5.1 (by norm_num)) (imul_nx (-13089959/10000000000) (13089959/10000000000) pt251.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-1487132727/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-57828333/400000000) := imul_px (-1487132727/10000000000) (-57828333/400000000) hp5 hc5 (by norm_num)
  have hi5 : (2051528209/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4140456751/10000000000) := imul_nn (2051528209/5000000000) (4140456751/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (2867102689/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (361988897/250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (19576983731/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19705442757/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1676739/4194304) := rpow_mid 6 (by norm_num) rp390 rp391 h1 h2
  have hx6 : (1113849/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1118471/524288) := imul_nn (1113849/524288) (1118471/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (545/256) (2311/524288) (by norm_num) hx6
  have hc6 : (-5333228929/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-131459927/250000000) := cos_encl2 _ (545/256) (isub (-5333228929/10000000000) (-131459927/250000000) (imul_py (-5295838729/10000000000) (-66197341/125000000) pt252.1 hd6.1 (by norm_num)) (imul_px (-186951/50000000) (186951/50000000) pt252.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (1691829991/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4252959617/5000000000) := sin_encl2 _ (545/256) (iadd (1691829991/2000000000) (4252959617/5000000000) (imul_nn (8482493391/10000000000) (4241287899/5000000000) pt252.2 hd6.1 (by norm_num)) (imul_nx (-5835859/2500000000) (5835859/2500000000) pt252.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-533010539/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-208746399/1000000000) := imul_px (-533010539/2500000000) (-208746399/1000000000) hp6 hc6 (by norm_num)
  have hi6 : (3358090051/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (850093753/2500000000) := imul_nn (3358090051/10000000000) (850093753/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (12203471289/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1239209189/1000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (11467536891/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (23105817769/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1549557/4194304) := rpow_mid 7 (by norm_num) rp392 rp393 h1 h2
  have hx7 : (604957/262144) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (607459/262144) := imul_nn (604957/262144) (607459/262144) hT hL7 (by norm_num)
  have hd7 := dtrig _ (37/16) (1251/262144) (by norm_num) hx7
  have hc7 : (-6790636639/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1680046817/2500000000) := cos_encl2 _ (37/16) (isub (-6790636639/10000000000) (-1680046817/2500000000) (imul_py (-422215651/625000000) (-6755373491/10000000000) pt253.1 hd7.1 (by norm_num)) (imul_px (-35186223/10000000000) (35186223/10000000000) pt253.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (7340864987/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (3702712741/5000000000) := sin_encl2 _ (37/16) (iadd (7340864987/10000000000) (3702712741/5000000000) (imul_nn (1474620651/2000000000) (3686593607/5000000000) pt253.2 hd7.1 (by norm_num)) (imul_nx (-8059567/2500000000) (8059567/2500000000) pt253.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1254377191/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-2463925319/10000000000) := imul_px (-1254377191/5000000000) (-2463925319/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (269149391/1000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1367941963/5000000000) := imul_nn (269149391/1000000000) (1367941963/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (9694716907/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (9928166571/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (6406641923/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (5168340339/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2894423/8388608) := rpow_mid 8 (by norm_num) rp394 rp395 h1 h2
  have hx8 : (323235/131072) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (324573/131072) := imul_nn (323235/131072) (324573/131072) hT hL8 (by norm_num)
  have hd8 := dtrig _ (5061/2048) (669/131072) (by norm_num) hx8
  have hc8 : (-3933717959/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1950977673/2500000000) := cos_encl2 _ (5061/2048) (isub (-3933717959/5000000000) (-1950977673/2500000000) (imul_py (-7835724339/10000000000) (-7835622271/10000000000) pt254.1 hd8.1 (by norm_num)) (imul_px (-31711579/10000000000) (31711579/10000000000) pt254.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3086464729/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (78162481/125000000) := sin_encl2 _ (5061/2048) (iadd (3086464729/5000000000) (78162481/125000000) (imul_nn (388307719/625000000) (3106502217/5000000000) pt254.2 hd8.1 (by norm_num)) (imul_nx (-19997023/5000000000) (19997023/5000000000) pt254.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1357298343/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2670892073/10000000000) := imul_px (-1357298343/5000000000) (-2670892073/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (422537597/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2157547787/10000000000) := imul_nn (422537597/2000000000) (2157547787/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (6980120221/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (3628637249/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (27739255677/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (13999624741/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5450249/16777216) := rpow_mid 9 (by norm_num) rp396 rp397 h1 h2
  have hx9 : (2732179/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2743149/1048576) := imul_nn (2732179/1048576) (2743149/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5347/2048) (5485/1048576) (by norm_num) hx9
  have hc9 : (-8650740487/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8597666633/10000000000) := cos_encl2 _ (5347/2048) (isub (-8650740487/10000000000) (-8597666633/10000000000) (imul_py (-2156065639/2500000000) (-2156036141/2500000000) pt255.1 hd9.1 (by norm_num)) (imul_px (-26477931/10000000000) (26477931/10000000000) pt255.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (627080667/1250000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (5106939963/10000000000) := sin_encl2 _ (5347/2048) (iadd (627080667/1250000000) (5106939963/10000000000) (imul_nn (5061758023/10000000000) (1265456819/2500000000) pt255.2 hd9.1 (by norm_num)) (imul_nx (-45112687/10000000000) (45112687/10000000000) pt255.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2810280901/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2769166843/10000000000) := imul_px (-2810280901/10000000000) (-2769166843/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (403944713/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1659041311/10000000000) := imul_nn (403944713/2500000000) (1659041311/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (104245983/250000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (897621531/2000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (29355034529/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (29658290793/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1291045/4194304) := rpow_mid 10 (by norm_num) rp398 rp399 h1 h2
  have hx10 : (2863369/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2875127/1048576) := imul_nn (2863369/1048576) (2875127/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (1401/512) (5879/1048576) (by norm_num) hx10
  have hc10 : (-9212086247/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-4583866013/5000000000) := cos_encl2 _ (1401/512) (isub (-9212086247/10000000000) (-4583866013/5000000000) (imul_py (-4594990679/5000000000) (-1837967383/2000000000) pt256.1 hd10.1 (by norm_num)) (imul_px (-22104889/10000000000) (22104889/10000000000) pt256.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (778206353/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (124816993/312500000) := sin_encl2 _ (1401/512) (iadd (778206353/2000000000) (124816993/312500000) (imul_nn (1971278393/5000000000) (788523751/2000000000) pt256.2 hd10.1 (by norm_num)) (imul_nx (-51525021/10000000000) (51525021/10000000000) pt256.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-283556411/1000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2796640839/10000000000) := imul_px (-283556411/1000000000) (-2796640839/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (37092797/312500000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1229433859/10000000000) := imul_nn (37092797/312500000) (1229433859/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (133427521/1000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (26429169/156250000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (30542004033/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (7721931163/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (1229589/4194304) := rpow_mid 11 (by norm_num) rp400 rp401 h1 h2
  have hx11 : (745473/262144) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (748543/262144) := imul_nn (745473/262144) (748543/262144) hT hL11 (by norm_num)
  have hd11 := dtrig _ (1459/512) (1535/262144) (by norm_num) hx11
  have hc11 : (-9593604039/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4779864573/5000000000) := cos_encl2 _ (1459/512) (isub (-9593604039/10000000000) (-4779864573/5000000000) (imul_py (-2394187171/2500000000) (-9576584501/10000000000) pt257.1 hd11.1 (by norm_num)) (imul_px (-3371071/2000000000) (3371071/2000000000) pt257.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (2822394681/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2934598491/10000000000) := sin_encl2 _ (1459/512) (iadd (2822394681/10000000000) (2934598491/10000000000) (imul_nn (2878471911/10000000000) (2878521261/10000000000) pt257.2 hd11.1 (by norm_num)) (imul_nx (-5607723/1000000000) (5607723/1000000000) pt257.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-1406215429/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1388184773/5000000000) := imul_px (-1406215429/5000000000) (-1388184773/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (102461201/1250000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (430148843/5000000000) := imul_nn (102461201/1250000000) (430148843/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (-11548091/78125000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (-108490273/1000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (31361693641/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (15874011169/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (588021/2097152) := rpow_mid 12 (by norm_num) rp402 rp403 h1 h2
  have hx12 : (3089819/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (3102309/1048576) := imul_nn (3089819/1048576) (3102309/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (6047/2048) (6245/1048576) (by norm_num) hx12
  have hc12 : (-9833195603/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9810647819/10000000000) := cos_encl2 _ (6047/2048) (isub (-9833195603/10000000000) (-9810647819/10000000000) (imul_py (-9822008809/10000000000) (-9821834613/10000000000) pt258.1 hd12.1 (by norm_num)) (imul_px (-5593397/5000000000) (5593397/5000000000) pt258.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (363960989/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1936832059/10000000000) := sin_encl2 _ (6047/2048) (iadd (363960989/2000000000) (1936832059/10000000000) (imul_nn (375660369/2000000000) (1878335159/10000000000) pt258.2 hd12.1 (by norm_num)) (imul_nx (-584969/100000000) (584969/100000000) pt258.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-1378566149/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2724235107/10000000000) := imul_px (-1378566149/5000000000) (-2724235107/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (15791441/312500000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (10861377/200000000) := imul_nn (15791441/312500000) (10861377/200000000) hp12 hs12 (by norm_num)
  have hS12 : (-2117643973/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-3809137837/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (31867019753/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (8072772797/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4515381/16777216) := rpow_mid 13 (by norm_num) rp404 rp405 h1 h2
  have hx13 : (3189569/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3202239/1048576) := imul_nn (3189569/1048576) (3202239/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (3121/1024) (6335/1048576) (by norm_num) hx13
  have hc13 : (-2490437577/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4975129201/5000000000) := cos_encl2 _ (3121/1024) (isub (-2490437577/2500000000) (-4975129201/5000000000) (imul_py (-1991219041/2000000000) (-1991182701/2000000000) pt259.1 hd13.1 (by norm_num)) (imul_px (-5655103/10000000000) (5655103/10000000000) pt259.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (175174303/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (996188631/10000000000) := sin_encl2 _ (3121/1024) (iadd (175174303/2000000000) (996188631/10000000000) (imul_nn (936021531/10000000000) (187207723/2000000000) pt259.2 hd13.1 (by norm_num)) (imul_nx (-234961/39062500) (234961/39062500) pt259.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-670270593/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-662822233/2500000000) := imul_px (-670270593/2500000000) (-662822233/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (233379713/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (134055949/5000000000) := imul_nn (233379713/10000000000) (134055949/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-3458185159/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-6460426769/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (16050199733/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (16279601543/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4347353/16777216) := rpow_mid 14 (by norm_num) rp406 rp407 h1 h2
  have hx14 : (410171/131072) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (411845/131072) := imul_nn (410171/131072) (411845/131072) hT hL14 (by norm_num)
  have hd14 := dtrig _ (3211/1024) (837/131072) (by norm_num) hx14
  have hc14 : (-10000202459/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9999251373/10000000000) := cos_encl2 _ (3211/1024) (isub (-10000202459/10000000000) (-9999251373/10000000000) (imul_py (-9999828861/10000000000) (-9999624971/10000000000) pt260.1 hd14.1 (by norm_num)) (imul_px (-186799/5000000000) (186799/5000000000) pt260.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (-2676903/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (30590317/2500000000) := sin_encl2 _ (3211/1024) (iadd (-2676903/5000000000) (30590317/2500000000) (imul_nn (29251567/5000000000) (7313041/1250000000) pt260.2 hd14.1 (by norm_num)) (imul_nx (-3192847/500000000) (3192847/500000000) pt260.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-103651071/400000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-512890921/2000000000) := imul_px (-103651071/400000000) (-512890921/2000000000) hp14 hc14 (by norm_num)
  have hi14 : (-346823/2500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (634131/200000000) := imul_px (-346823/2500000000) (634131/200000000) hp14 hs14 (by norm_num)
  have hS14 : (-9507647093/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-4512440687/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (16049506087/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (8147727409/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1049137/4194304) := rpow_mid 15 (by norm_num) rp408 rp409 h1 h2
  have hx15 : (3367265/1048576) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (3380895/1048576) := imul_nn (3367265/1048576) (3380895/1048576) hT hL15 (by norm_num)
  have hd15 := dtrig _ (3295/1024) (6815/1048576) (by norm_num) hx15
  have hc15 : (-1995188579/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-311432483/312500000) := cos_encl2 _ (3295/1024) (isub (-1995188579/2000000000) (-311432483/312500000) (imul_py (-1246374559/1250000000) (-9970785879/10000000000) pt261.1 hd15.1 (by norm_num)) (imul_nx (-4946423/10000000000) (4946423/10000000000) pt261.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (-206468899/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-348125357/5000000000) := sin_encl2 _ (3295/1024) (iadd (-206468899/2500000000) (-348125357/5000000000) (imul_py (-761071193/10000000000) (-761055117/10000000000) pt261.2 hd15.1 (by norm_num)) (imul_nx (-64804403/10000000000) (64804403/10000000000) pt261.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-499064007/2000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-493311909/2000000000) := imul_px (-499064007/2000000000) (-493311909/2000000000) hp15 hc15 (by norm_num)
  have hi15 : (-206579363/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-172323049/10000000000) := imul_px (-206579363/10000000000) (-172323049/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (-1500370891/1250000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-11491440919/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (31892432811/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (32418586587/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2030109/8388608) := rpow_mid 16 (by norm_num) rp410 rp411 h1 h2
  have hx16 : (3447459/1048576) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3461469/1048576) := imul_nn (3447459/1048576) (3461469/1048576) hT hL16 (by norm_num)
  have hd16 := dtrig _ (6747/2048) (7005/1048576) (by norm_num) hx16
  have hc16 : (-9893596251/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-2468258519/2500000000) := cos_encl2 _ (6747/2048) (isub (-9893596251/10000000000) (-2468258519/2500000000) (imul_py (-2470856359/2500000000) (-9883204891/10000000000) pt262.1 hd16.1 (by norm_num)) (imul_nx (-2034163/2000000000) (2034163/2000000000) pt262.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-1588491763/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-728202783/5000000000) := sin_encl2 _ (6747/2048) (iadd (-1588491763/10000000000) (-728202783/5000000000) (imul_py (-380616413/2500000000) (-1522431677/10000000000) pt262.2 hd16.1 (by norm_num)) (imul_nx (-66026111/10000000000) (66026111/10000000000) pt262.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-1197163987/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-2363611119/10000000000) := imul_px (-1197163987/5000000000) (-2363611119/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (-384427479/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-348664489/10000000000) := imul_px (-384427479/10000000000) (-348664489/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (-7198647551/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-6927526019/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (7877001333/2500000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (16034961049/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3892865/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3936193/16777216) := rpow_mid 17 (by norm_num) rp412 rp413 h1 h2
  have hx17 : (3523229/1048576) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (3537251/1048576) := imul_nn (3523229/1048576) (3537251/1048576) hT hL17 (by norm_num)
  have hd17 := dtrig _ (6895/2048) (7011/1048576) (by norm_num) hx17
  have hc17 : (-9762627569/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-4866280533/5000000000) := cos_encl2 _ (6895/2048) (isub (-9762627569/10000000000) (-4866280533/5000000000) (imul_py (-4873851631/5000000000) (-9747485373/10000000000) pt263.1 hd17.1 (by norm_num)) (imul_nx (-14924307/10000000000) (14924307/10000000000) pt263.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-1148638799/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-2166877307/10000000000) := sin_encl2 _ (6895/2048) (iadd (-1148638799/5000000000) (-2166877307/10000000000) (imul_py (-174383/781250) (-446410501/2000000000) pt263.2 hd17.1 (by norm_num)) (imul_nx (-32587599/5000000000) (32587599/5000000000) pt263.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-2290462631/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-112913687/500000000) := imul_px (-2290462631/10000000000) (-112913687/500000000) hp17 hc17 (by norm_num)
  have hi17 : (-53897667/1000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-100557337/2000000000) := imul_px (-53897667/1000000000) (-100557337/2000000000) hp17 hs17 (by norm_num)
  have hS17 : (-16687757733/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-8056662889/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (15484514331/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (31567135413/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (118119/524288) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3822731/16777216) := rpow_mid 18 (by norm_num) rp414 rp415 h1 h2
  have hx18 : (898575/262144) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (902129/262144) := imul_nn (898575/262144) (902129/262144) hT hL18 (by norm_num)
  have hd18 := dtrig _ (3517/1024) (1777/262144) (by norm_num) hx18
  have hc18 : (-959345883/1000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-4777042207/5000000000) := cos_encl2 _ (3517/1024) (isub (-959345883/1000000000) (-4777042207/5000000000) (imul_py (-1914776321/2000000000) (-9573661639/10000000000) pt264.1 hd18.1 (by norm_num)) (imul_nx (-783089/400000000) (783089/400000000) pt264.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-1476470701/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-176442361/625000000) := sin_encl2 _ (3517/1024) (iadd (-1476470701/5000000000) (-176442361/625000000) (imul_py (-2888042767/10000000000) (-2887976411/10000000000) pt264.2 hd18.1 (by norm_num)) (imul_nx (-12979727/2000000000) (12979727/2000000000) pt264.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-1092946901/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-86099159/400000000) := imul_px (-1092946901/5000000000) (-86099159/400000000) hp18 hc18 (by norm_num)
  have hi18 : (-13456703/200000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-636022803/10000000000) := imul_px (-13456703/200000000) (-636022803/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (-3774730307/2000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-18265804753/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3787024189/1250000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (3093111261/1000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (229743/1048576) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (232401/1048576) := rpow_mid 19 (by norm_num) rp416 rp417 h1 h2
  have hx19 : (457693/131072) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (459555/131072) := imul_nn (457693/131072) (459555/131072) hT hL19 (by norm_num)
  have hd19 := dtrig _ (3583/1024) (931/131072) (by norm_num) hx19
  have hc19 : (-9392839071/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-467145033/500000000) := cos_encl2 _ (3583/1024) (isub (-9392839071/10000000000) (-467145033/500000000) (imul_py (-374719521/400000000) (-4683875853/5000000000) pt265.1 hd19.1 (by norm_num)) (imul_nx (-12425523/5000000000) (12425523/5000000000) pt265.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-142609041/400000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-3432056757/10000000000) := sin_encl2 _ (3583/1024) (iadd (-142609041/400000000) (-3432056757/10000000000) (imul_py (-3498685521/10000000000) (-3498597261/10000000000) pt265.2 hd19.1 (by norm_num)) (imul_nx (-8317563/1250000000) (8317563/1250000000) pt265.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-1040890309/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-25587869/125000000) := imul_px (-1040890309/5000000000) (-25587869/125000000) hp19 hc19 (by norm_num)
  have hi19 : (-790178389/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-75196363/1000000000) := imul_px (-790178389/10000000000) (-75196363/1000000000) hp19 hs19 (by norm_num)
  have hS19 : (-20955432153/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-20312834273/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (29506015123/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (1508957449/500000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (1789971/8388608) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1811043/8388608) := rpow_mid 20 (by norm_num) rp418 rp419 h1 h2
  have hx20 : (3724905/1048576) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (3740055/1048576) := imul_nn (3724905/1048576) (3740055/1048576) hT hL20 (by norm_num)
  have hd20 := dtrig _ (3645/1024) (7575/1048576) (by norm_num) hx20
  have hc20 : (-573027533/625000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-9109555063/10000000000) := cos_encl2 _ (3645/1024) (isub (-573027533/625000000) (-9109555063/10000000000) (imul_py (-9139117033/10000000000) (-4569439279/5000000000) pt266.1 hd20.1 (by norm_num)) (imul_nx (-5864699/2000000000) (5864699/2000000000) pt266.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-1031288043/2500000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-3993002773/10000000000) := sin_encl2 _ (3645/1024) (iadd (-1031288043/2500000000) (-3993002773/10000000000) (imul_py (-63423913/156250000) (-4059024513/10000000000) pt266.2 hd20.1 (by norm_num)) (imul_nx (-3301087/500000000) (3301087/500000000) pt266.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-1979403501/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-242975941/1250000000) := imul_px (-1979403501/10000000000) (-242975941/1250000000) hp20 hc20 (by norm_num)
  have hi20 : (-178118419/2000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-106503951/1250000000) := imul_px (-178118419/2000000000) (-106503951/1250000000) hp20 hs20 (by norm_num)
  have hS20 : (-11467417827/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-22256641801/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (7153855757/2500000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (7331779343/2500000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3491003/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1766387/8388608) := rpow_mid 21 (by norm_num) rp420 rp421 h1 h2
  have hx21 : (3785849/1048576) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (3800967/1048576) := imul_nn (3785849/1048576) (3800967/1048576) hT hL21 (by norm_num)
  have hd21 := dtrig _ (7409/2048) (7559/1048576) (by norm_num) hx21
  have hc21 : (-1115125823/1250000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-8854699357/10000000000) := cos_encl2 _ (7409/2048) (isub (-1115125823/1250000000) (-8854699357/10000000000) (imul_py (-4443984221/5000000000) (-8887737499/10000000000) pt267.1 hd21.1 (by norm_num)) (imul_nx (-16519071/5000000000) (16519071/5000000000) pt267.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-929417153/2000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-1129705769/2500000000) := sin_encl2 _ (7409/2048) (iadd (-929417153/2000000000) (-1129705769/2500000000) (imul_py (-4583013963/10000000000) (-2291447439/5000000000) pt267.2 hd21.1 (by norm_num)) (imul_nx (-32035901/5000000000) (32035901/5000000000) pt267.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-117405877/625000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-921242893/5000000000) := imul_px (-117405877/625000000) (-921242893/5000000000) hp21 hc21 (by norm_num)
  have hi21 : (-978535639/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-940276677/10000000000) := imul_px (-978535639/10000000000) (-940276677/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-12406664843/5000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-24099127587/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (27636887389/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (5677368139/2000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3408261/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (862417/4194304) := rpow_mid 22 (by norm_num) rp422 rp423 h1 h2
  have hx22 : (1921741/524288) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (1929523/524288) := imul_nn (1921741/524288) (1929523/524288) hT hL22 (by norm_num)
  have hd22 := dtrig _ (3761/1024) (3891/524288) (by norm_num) hx22
  have hc22 : (-8659298373/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-4291931761/5000000000) := cos_encl2 _ (3761/1024) (isub (-8659298373/10000000000) (-4291931761/5000000000) (imul_py (-4310849833/5000000000) (-8621462229/10000000000) pt268.1 hd22.1 (by norm_num)) (imul_nx (-37598707/10000000000) (37598707/10000000000) pt268.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-160318039/312500000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-5002065949/10000000000) := sin_encl2 _ (3761/1024) (iadd (-160318039/312500000) (-5002065949/10000000000) (imul_py (-5066191359/10000000000) (-2533025919/5000000000) pt268.2 hd22.1 (by norm_num)) (imul_nx (-63985889/10000000000) (63985889/10000000000) pt268.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-111280771/625000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-348759261/2000000000) := imul_px (-111280771/625000000) (-348759261/2000000000) hp22 hc22 (by norm_num)
  have hi22 : (-210969547/2000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-63510039/625000000) := imul_px (-210969547/2000000000) (-63510039/625000000) hp22 hs22 (by norm_num)
  have hS22 : (-13296911011/5000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-6460730973/2500000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (13291019827/5000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (27370680071/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3331031/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (3372085/16777216) := rpow_mid 23 (by norm_num) rp424 rp425 h1 h2
  have hx23 : (1949565/524288) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (1957507/524288) := imul_nn (1949565/524288) (1957507/524288) hT hL23 (by norm_num)
  have hd23 := dtrig _ (7631/2048) (3971/524288) (by norm_num) hx23
  have hc23 : (-4190886911/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-1037244003/1250000000) := cos_encl2 _ (7631/2048) (isub (-4190886911/5000000000) (-1037244003/1250000000) (imul_py (-8339982533/10000000000) (-8339743313/10000000000) pt269.1 hd23.1 (by norm_num)) (imul_nx (-41791289/10000000000) (41791289/10000000000) pt269.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-1116167707/2000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-2727172427/5000000000) := sin_encl2 _ (7631/2048) (iadd (-1116167707/2000000000) (-2727172427/5000000000) (imul_py (-1379417707/2500000000) (-5517512561/10000000000) pt269.2 hd23.1 (by norm_num)) (imul_nx (-63167707/10000000000) (63167707/10000000000) pt269.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-842334443/5000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-205939527/1250000000) := imul_px (-842334443/5000000000) (-205939527/1250000000) hp23 hc23 (by norm_num)
  have hi23 : (-1121703501/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-1082932459/10000000000) := imul_px (-1121703501/10000000000) (-1082932459/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (-7069622727/2500000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-6872610027/2500000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (25460336153/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (6571936903/2500000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (407341/2097152) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (206215/1048576) := rpow_mid 24 (by norm_num) rp426 rp427 h1 h2
  have hx24 : (987985/262144) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (991919/262144) := imul_nn (987985/262144) (991919/262144) hT hL24 (by norm_num)
  have hd24 := dtrig _ (3867/1024) (1967/262144) (by norm_num) hx24
  have hc24 : (-4048274843/5000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (-4003665993/5000000000) := cos_encl2 _ (3867/1024) (isub (-4048274843/5000000000) (-4003665993/5000000000) (imul_py (-322082167/400000000) (-8051827497/10000000000) pt270.1 hd24.1 (by norm_num)) (imul_nx (-44495511/10000000000) (44495511/10000000000) pt270.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24 : (-5849979/9765625) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (-2934687113/5000000000) := sin_encl2 _ (3867/1024) (iadd (-5849979/9765625) (-2934687113/5000000000) (imul_py (-592995983/1000000000) (-1482448223/2500000000) pt270.2 hd24.1 (by norm_num)) (imul_nx (-30209333/5000000000) (30209333/5000000000) pt270.1 hd24.2 (by norm_num)) (by norm_num))
  have hr24 : (-1592283243/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (-1555306729/10000000000) := imul_px (-1592283243/10000000000) (-1555306729/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (-147259939/1250000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (-1140039809/10000000000) := imul_px (-147259939/1250000000) (-1140039809/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (-29870774151/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (-29045746837/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (24282256641/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (25147707803/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (3190853/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (6311/32768) := rpow_mid 25 (by norm_num) rp428 rp429 h1 h2
  have hx25 : (4002351/1048576) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (4018641/1048576) := imul_nn (4002351/1048576) (4018641/1048576) hT hL25 (by norm_num)
  have hd25 := dtrig _ (7833/2048) (8145/1048576) (by norm_num) hx25
  have hc25 : (-7805137003/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (-3853421023/5000000000) := cos_encl2 _ (7833/2048) (isub (-7805137003/10000000000) (-3853421023/5000000000) (imul_py (-193902663/250000000) (-7755872529/10000000000) pt271.1 hd25.1 (by norm_num)) (imul_nx (-49030483/10000000000) (49030483/10000000000) pt271.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25 : (-6372363191/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (-6251678897/10000000000) := sin_encl2 _ (7833/2048) (iadd (-6372363191/10000000000) (-6251678897/10000000000) (imul_py (-3156058129/5000000000) (-631192583/1000000000) pt271.2 hd25.1 (by norm_num)) (imul_nx (-60246933/10000000000) (60246933/10000000000) pt271.1 hd25.2 (by norm_num)) (by norm_num))
  have hr25 : (-751620783/5000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (-293152333/2000000000) := imul_px (-751620783/5000000000) (-293152333/2000000000) hp25 hc25 (by norm_num)
  have hi25 : (-1227294437/10000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (-1189004681/10000000000) := imul_px (-1227294437/10000000000) (-1189004681/10000000000) hp25 hs25 (by norm_num)
  have hS25 : (-31374015717/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (-15255754251/5000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (5763740551/2500000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (11979351561/5000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (3126971/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (791757/4194304) := rpow_mid 26 (by norm_num) rp430 rp431 h1 h2
  have hx26 : (4051591/1048576) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (4067705/1048576) := imul_nn (4051591/1048576) (4067705/1048576) hT hL26 (by norm_num)
  have hd26 := dtrig _ (7929/2048) (8057/1048576) (by norm_num) hx26
  have hc26 : (-60024439/80000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-1850088717/2500000000) := cos_encl2 _ (7929/2048) (isub (-60024439/80000000) (-1850088717/2500000000) (imul_py (-7451814861/10000000000) (-3725797441/5000000000) pt272.1 hd26.1 (by norm_num)) (imul_nx (-25620007/5000000000) (25620007/5000000000) pt272.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26 : (-1681468777/2500000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (-6611162423/10000000000) := sin_encl2 _ (7929/2048) (iadd (-1681468777/2500000000) (-6611162423/10000000000) (imul_py (-1333723439/2000000000) (-416776271/625000000) pt272.2 hd26.1 (by norm_num)) (imul_nx (-57257913/10000000000) (57257913/10000000000) pt272.1 hd26.2 (by norm_num)) (by norm_num))
  have hr26 : (-141634851/1000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-1379292909/10000000000) := imul_px (-141634851/1000000000) (-1379292909/10000000000) hp26 hc26 (by norm_num)
  have hi26 : (-1269640613/10000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (-616100823/5000000000) := imul_px (-1269640613/10000000000) (-616100823/5000000000) hp26 hs26 (by norm_num)
  have hS26 : (-32790364227/10000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (-31890801411/10000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (21785321591/10000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (5681625369/2500000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (3066709/16777216) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (3106451/16777216) := rpow_mid 27 (by norm_num) rp432 rp433 h1 h2
  have hx27 : (4098523/1048576) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (4114981/1048576) := imul_nn (4098523/1048576) (4114981/1048576) hT hL27 (by norm_num)
  have hd27 := dtrig _ (8021/2048) (8229/1048576) (by norm_num) hx27
  have hc27 : (-899967317/1250000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-7089704029/10000000000) := cos_encl2 _ (8021/2048) (isub (-899967317/1250000000) (-7089704029/10000000000) (imul_py (-1786207823/2500000000) (-7144611273/10000000000) pt273.1 hd27.1 (by norm_num)) (imul_nx (-13726811/2500000000) (13726811/2500000000) pt273.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27 : (-1763149451/2500000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (-3470120069/5000000000) := sin_encl2 _ (8021/2048) (iadd (-1763149451/2500000000) (-3470120069/5000000000) (imul_py (-6996526697/10000000000) (-1399262249/2000000000) pt273.2 hd27.1 (by norm_num)) (imul_nx (-56071107/10000000000) (56071107/10000000000) pt273.1 hd27.2 (by norm_num)) (by norm_num))
  have hr27 : (-83318483/625000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-40497741/312500000) := imul_px (-83318483/625000000) (-40497741/312500000) hp27 hc27 (by norm_num)
  have hi27 : (-1305851311/10000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (-158575899/1250000000) := imul_px (-1305851311/10000000000) (-158575899/1250000000) hp27 hs27 (by norm_num)
  have hS27 : (-6824691991/2000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (-33186729123/10000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (511986757/250000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (5364473571/2500000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (1504869/8388608) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (3049175/16777216) := rpow_mid 28 (by norm_num) rp434 rp435 h1 h2
  have hx28 : (4143489/1048576) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (4160127/1048576) := imul_nn (4143489/1048576) (4160127/1048576) hT hL28 (by norm_num)
  have hd28 := dtrig _ (8109/2048) (8319/1048576) (by norm_num) hx28
  have hc28 : (-1723897109/2500000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-3389795189/5000000000) := cos_encl2 _ (8109/2048) (isub (-1723897109/2500000000) (-3389795189/5000000000) (imul_py (-6837697003/10000000000) (-6837481811/10000000000) pt274.1 hd28.1 (by norm_num)) (imul_nx (-57891433/10000000000) (57891433/10000000000) pt274.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28 : (-3675613237/5000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (-3621250747/5000000000) := sin_encl2 _ (8109/2048) (iadd (-3675613237/5000000000) (-3621250747/5000000000) (imul_py (-7296978807/10000000000) (-7296749161/10000000000) pt274.2 hd28.1 (by norm_num)) (imul_nx (-54247667/10000000000) (54247667/10000000000) pt274.1 hd28.2 (by norm_num)) (by norm_num))
  have hr28 : (-1253238671/10000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-608110153/5000000000) := imul_px (-1253238671/10000000000) (-608110153/5000000000) hp28 hc28 (by norm_num)
  have hi28 : (-1336048603/10000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (-1299263951/10000000000) := imul_px (-1336048603/10000000000) (-1299263951/10000000000) hp28 hs28 (by norm_num)
  have hS28 : (-17688349313/5000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (-34402949429/10000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (19143421677/10000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (20158630333/10000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (2955769/16777216) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (1497455/8388608) := rpow_mid 29 (by norm_num) rp436 rp437 h1 h2
  have hx29 : (4187385/1048576) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (4204295/1048576) := imul_nn (4187385/1048576) (4204295/1048576) hT hL29 (by norm_num)
  have hd29 := dtrig _ (8195/2048) (8455/1048576) (by norm_num) hx29
  have hc29 : (-1317288749/2000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-404001911/625000000) := cos_encl2 _ (8195/2048) (isub (-1317288749/2000000000) (-404001911/625000000) (imul_py (-3262671613/5000000000) (-1305026219/2000000000) pt275.1 hd29.1 (by norm_num)) (imul_nx (-61100519/10000000000) (61100519/10000000000) pt275.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29 : (-1526041519/2000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (-7524729443/10000000000) := sin_encl2 _ (8195/2048) (iadd (-1526041519/2000000000) (-7524729443/10000000000) (imul_py (-947198961/1250000000) (-151546907/200000000) pt275.2 hd29.1 (by norm_num)) (imul_nx (-52615907/10000000000) (52615907/10000000000) pt275.1 hd29.2 (by norm_num)) (by norm_num))
  have hr29 : (-587874837/5000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-569408571/5000000000) := imul_px (-587874837/5000000000) (-569408571/5000000000) hp29 hc29 (by norm_num)
  have hi29 : (-136207253/1000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (-662844241/5000000000) := imul_px (-136207253/1000000000) (-662844241/5000000000) hp29 hs29 (by norm_num)
  have hS29 : (-365524483/100000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (-35541766571/10000000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (17781349147/10000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (18832941851/10000000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (1452275/8388608) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (1471701/8388608) := rpow_mid 30 (by norm_num) rp438 rp439 h1 h2
  have hx30 : (2114693/524288) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (2123131/524288) := imul_nn (2114693/524288) (2123131/524288) hT hL30 (by norm_num)
  have hd30 := dtrig _ (8277/2048) (4219/524288) (by norm_num) hx30
  have hc30 : (-1569956383/2500000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-6153562861/10000000000) := cos_encl2 _ (8277/2048) (isub (-1569956383/2500000000) (-6153562861/10000000000) (imul_py (-6216794841/10000000000) (-388537097/625000000) pt276.1 hd30.1 (by norm_num)) (imul_nx (-63030691/10000000000) (63030691/10000000000) pt276.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30 : (-3941372299/5000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-7782436601/10000000000) := sin_encl2 _ (8277/2048) (iadd (-3941372299/5000000000) (-7782436601/10000000000) (imul_py (-1958179351/2500000000) (-1566492759/2000000000) pt276.2 hd30.1 (by norm_num)) (imul_nx (-25013597/5000000000) (25013597/5000000000) pt276.1 hd30.2 (by norm_num)) (by norm_num))
  have hr30 : (-8607307/78125000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-213066709/2000000000) := imul_px (-8607307/78125000) (-213066709/2000000000) hp30 hc30 (by norm_num)
  have hi30 : (-1382952107/10000000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-53893271/400000000) := imul_px (-1382952107/10000000000) (-53893271/400000000) hp30 hs30 (by norm_num)
  have hS30 : (-9413545899/2500000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-9151775029/2500000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (204979963/125000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (4371402519/2500000000) := SI_step 29 hI29 hi30 (by norm_num)
  have hL31 := logb31
  have hp31 : (2855855/16777216) ≤ (((31:ℕ)):ℝ)^(-σ) ∧ (((31:ℕ)):ℝ)^(-σ) ≤ (2894427/16777216) := rpow_mid 31 (by norm_num) rp440 rp441 h1 h2
  have hx31 : (4270319/1048576) ≤ t * Real.log (((31:ℕ)):ℝ) ∧ t * Real.log (((31:ℕ)):ℝ) ≤ (4287249/1048576) := imul_nn (4270319/1048576) (4287249/1048576) hT hL31 (by norm_num)
  have hd31 := dtrig _ (8357/2048) (8465/1048576) (by norm_num) hx31
  have hc31 : (-597130877/1000000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ≤ (-5840828147/10000000000) := cos_encl2 _ (8357/2048) (isub (-597130877/1000000000) (-5840828147/10000000000) (imul_py (-5906164687/10000000000) (-590597223/1000000000) pt277.1 hd31.1 (by norm_num)) (imul_nx (-65144083/10000000000) (65144083/10000000000) pt277.2 hd31.2 (by norm_num)) (by norm_num))
  have hs31 : (-8117203669/10000000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ≤ (-4010790759/5000000000) := sin_encl2 _ (8357/2048) (iadd (-8117203669/10000000000) (-4010790759/5000000000) (imul_py (-8069524069/10000000000) (-4034630559/5000000000) pt277.2 hd31.1 (by norm_num)) (imul_nx (-119199/25000000) (119199/25000000) pt277.1 hd31.2 (by norm_num)) (by norm_num))
  have hr31 : (-1030177911/10000000000) ≤ rr 31 σ t ∧ rr 31 σ t ≤ (-795391/8000000) := imul_px (-1030177911/10000000000) (-795391/8000000) hp31 hc31 (by norm_num)
  have hi31 : (-700195237/5000000000) ≤ ii 31 σ t ∧ ii 31 σ t ≤ (-341362859/2500000000) := imul_px (-700195237/5000000000) (-341362859/2500000000) hp31 hs31 (by norm_num)
  have hS31 : (-38684361507/10000000000) ≤ SR 31 σ t ∧ SR 31 σ t ≤ (-18800669433/5000000000) := SR_step 30 hS30 hr31 (by norm_num)
  have hI31 : (7499003283/5000000000) ≤ SI 31 σ t ∧ SI 31 σ t ≤ (201501983/125000000) := SI_step 30 hI30 hi31 (by norm_num)
  have hL32 := logb32
  have hp32 : (702371/4194304) ≤ (((32:ℕ)):ℝ)^(-σ) ∧ (((32:ℕ)):ℝ)^(-σ) ≤ (1423891/8388608) := rpow_mid 32 (by norm_num) rp442 rp443 h1 h2
  have hx32 : (1077395/262144) ≤ t * Real.log (((32:ℕ)):ℝ) ∧ t * Real.log (((32:ℕ)):ℝ) ≤ (1081709/262144) := imul_nn (1077395/262144) (1081709/262144) hT hL32 (by norm_num)
  have hd32 := dtrig _ (4217/1024) (2157/262144) (by norm_num) hx32
  have hc32 : (-5666845319/10000000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ≤ (-1106059843/2000000000) := cos_encl2 _ (4217/1024) (isub (-5666845319/10000000000) (-1106059843/2000000000) (imul_py (-699833379/1250000000) (-2799238751/5000000000) pt278.1 hd32.1 (by norm_num)) (imul_nx (-68178287/10000000000) (68178287/10000000000) pt278.2 hd32.2 (by norm_num)) (by norm_num))
  have hs32 : (-2082973607/2500000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ≤ (-8239478883/10000000000) := sin_encl2 _ (4217/1024) (iadd (-2082973607/2500000000) (-8239478883/10000000000) (imul_py (-1035728363/1250000000) (-8285546407/10000000000) pt278.2 hd32.1 (by norm_num)) (imul_nx (-11516881/2500000000) (11516881/2500000000) pt278.1 hd32.2 (by norm_num)) (by norm_num))
  have hr32 : (-961896187/10000000000) ≤ rr 32 σ t ∧ rr 32 σ t ≤ (-926094481/10000000000) := imul_px (-961896187/10000000000) (-926094481/10000000000) hp32 hc32 (by norm_num)
  have hi32 : (-70713219/500000000) ≤ ii 32 σ t ∧ ii 32 σ t ≤ (-344942273/2500000000) := imul_px (-70713219/500000000) (-344942273/2500000000) hp32 hs32 (by norm_num)
  have hS32 : (-19823128847/5000000000) ≤ SR 32 σ t ∧ SR 32 σ t ≤ (-38527433347/10000000000) := SR_step 31 hS31 hr32 (by norm_num)
  have hI32 : (6791871093/5000000000) ≤ SI 32 σ t ∧ SI 32 σ t ≤ (3685097387/2500000000) := SI_step 31 hI31 hi32 (by norm_num)
  have hL33 := logb33
  have hp33 : (2765259/16777216) ≤ (((33:ℕ)):ℝ)^(-σ) ∧ (((33:ℕ)):ℝ)^(-σ) ≤ (2803291/16777216) := rpow_mid 33 (by norm_num) rp444 rp445 h1 h2
  have hx33 : (4347963/1048576) ≤ t * Real.log (((33:ℕ)):ℝ) ∧ t * Real.log (((33:ℕ)):ℝ) ≤ (4365253/1048576) := imul_nn (4347963/1048576) (4365253/1048576) hT hL33 (by norm_num)
  have hd33 := dtrig _ (8509/2048) (8645/1048576) (by norm_num) hx33
  have hc33 : (-1072300367/2000000000) ≤ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ≤ (-5221408379/10000000000) := cos_encl2 _ (8509/2048) (isub (-1072300367/2000000000) (-5221408379/10000000000) (imul_py (-5291545027/10000000000) (-5291365187/10000000000) pt279.1 hd33.1 (by norm_num)) (imul_nx (-8744601/1250000000) (8744601/1250000000) pt279.2 hd33.2 (by norm_num)) (by norm_num))
  have hs33 : (-8528881151/10000000000) ≤ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ≤ (-844134033/1000000000) := sin_encl2 _ (8509/2048) (iadd (-8528881151/10000000000) (-844134033/1000000000) (imul_py (-8485254931/10000000000) (-169699331/200000000) pt279.2 hd33.1 (by norm_num)) (imul_nx (-2181311/500000000) (2181311/500000000) pt279.1 hd33.2 (by norm_num)) (by norm_num))
  have hr33 : (-895848861/10000000000) ≤ rr 33 σ t ∧ rr 33 σ t ≤ (-172120887/2000000000) := imul_px (-895848861/10000000000) (-172120887/2000000000) hp33 hc33 (by norm_num)
  have hi33 : (-178135453/1250000000) ≤ ii 33 σ t ∧ ii 33 σ t ≤ (-695660481/5000000000) := imul_px (-178135453/1250000000) (-695660481/5000000000) hp33 hs33 (by norm_num)
  have hS33 : (-8108421311/2000000000) ≤ SR 33 σ t ∧ SR 33 σ t ≤ (-19694018891/5000000000) := SR_step 32 hS32 hr33 (by norm_num)
  have hI33 : (6079329281/5000000000) ≤ SI 33 σ t ∧ SI 33 σ t ≤ (6674534293/5000000000) := SI_step 32 hI32 hi33 (by norm_num)
  have hL34 := logb34
  have hp34 : (2723019/16777216) ≤ (((34:ℕ)):ℝ)^(-σ) ∧ (((34:ℕ)):ℝ)^(-σ) ≤ (2760793/16777216) := rpow_mid 34 (by norm_num) rp446 rp447 h1 h2
  have hx34 : (2192595/524288) ≤ t * Real.log (((34:ℕ)):ℝ) ∧ t * Real.log (((34:ℕ)):ℝ) ≤ (2201389/524288) := imul_nn (2192595/524288) (2201389/524288) hT hL34 (by norm_num)
  have hd34 := dtrig _ (4291/1024) (4397/524288) (by norm_num) hx34
  have hc34 : (-5058493791/10000000000) ≤ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ≤ (-4912920769/10000000000) := cos_encl2 _ (4291/1024) (isub (-5058493791/10000000000) (-4912920769/10000000000) (imul_py (-99715899/200000000) (-498561961/1000000000) pt280.1 hd34.1 (by norm_num)) (imul_nx (-72698841/10000000000) (72698841/10000000000) pt280.2 hd34.2 (by norm_num)) (by norm_num))
  have hs34 : (-8710253737/10000000000) ≤ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ≤ (-8626321031/10000000000) := sin_encl2 _ (4291/1024) (iadd (-8710253737/10000000000) (-8626321031/10000000000) (imul_py (-8668439809/10000000000) (-8668134959/10000000000) pt280.2 hd34.1 (by norm_num)) (imul_nx (-5226741/1250000000) (5226741/1250000000) pt280.1 hd34.2 (by norm_num)) (by norm_num))
  have hr34 : (-41620297/500000000) ≤ rr 34 σ t ∧ rr 34 σ t ≤ (-797389543/10000000000) := imul_px (-41620297/500000000) (-797389543/10000000000) hp34 hc34 (by norm_num)
  have hi34 : (-89582829/625000000) ≤ ii 34 σ t ∧ ii 34 σ t ≤ (-1400091413/10000000000) := imul_px (-89582829/625000000) (-1400091413/10000000000) hp34 hs34 (by norm_num)
  have hS34 : (-8274902499/2000000000) ≤ SR 34 σ t ∧ SR 34 σ t ≤ (-1607417093/400000000) := SR_step 33 hS33 hr34 (by norm_num)
  have hI34 : (5362666649/5000000000) ≤ SI 34 σ t ∧ SI 34 σ t ≤ (11948977173/10000000000) := SI_step 33 hI33 hi34 (by norm_num)
  have hL35 := logb35
  have hp35 : (1341311/8388608) ≤ (((35:ℕ)):ℝ)^(-σ) ∧ (((35:ℕ)):ℝ)^(-σ) ≤ (2720143/16777216) := rpow_mid 35 (by norm_num) rp448 rp449 h1 h2
  have hx35 : (4420935/1048576) ≤ t * Real.log (((35:ℕ)):ℝ) ∧ t * Real.log (((35:ℕ)):ℝ) ≤ (4438713/1048576) := imul_nn (4420935/1048576) (4438713/1048576) hT hL35 (by norm_num)
  have hd35 := dtrig _ (2163/512) (8889/1048576) (by norm_num) hx35
  have hc35 : (-952308329/2000000000) ≤ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ≤ (-4611602007/10000000000) := cos_encl2 _ (2163/512) (isub (-952308329/2000000000) (-4611602007/10000000000) (imul_py (-2343328013/5000000000) (-2343243813/5000000000) pt281.1 hd35.1 (by norm_num)) (imul_nx (-74885619/10000000000) (74885619/10000000000) pt281.2 hd35.2 (by norm_num)) (by norm_num))
  have hs35 : (-8873486353/10000000000) ≤ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ≤ (-1758741879/2000000000) := sin_encl2 _ (2163/512) (iadd (-8873486353/10000000000) (-1758741879/2000000000) (imul_py (-441687829/500000000) (-138022487/156250000) pt281.2 hd35.1 (by norm_num)) (imul_nx (-39729773/10000000000) (39729773/10000000000) pt281.1 hd35.2 (by norm_num)) (by norm_num))
  have hr35 : (-772003781/10000000000) ≤ rr 35 σ t ∧ rr 35 σ t ≤ (-737380087/10000000000) := imul_px (-772003781/10000000000) (-737380087/10000000000) hp35 hc35 (by norm_num)
  have hi35 : (-1438686359/10000000000) ≤ ii 35 σ t ∧ ii 35 σ t ≤ (-351521347/2500000000) := imul_px (-1438686359/10000000000) (-351521347/2500000000) hp35 hs35 (by norm_num)
  have hS35 : (-10536629069/2500000000) ≤ SR 35 σ t ∧ SR 35 σ t ≤ (-10230701853/2500000000) := SR_step 34 hS34 hr35 (by norm_num)
  have hI35 : (9286646939/10000000000) ≤ SI 35 σ t ∧ SI 35 σ t ≤ (2108578357/2000000000) := SI_step 34 hI34 hi35 (by norm_num)
  have hL36 := logb36
  have hp36 : (82623/524288) ≤ (((36:ℕ)):ℝ)^(-σ) ∧ (((36:ℕ)):ℝ)^(-σ) ≤ (670303/4194304) := rpow_mid 36 (by norm_num) rp450 rp451 h1 h2
  have hx36 : (4456269/1048576) ≤ t * Real.log (((36:ℕ)):ℝ) ∧ t * Real.log (((36:ℕ)):ℝ) ≤ (4474035/1048576) := imul_nn (4456269/1048576) (4474035/1048576) hT hL36 (by norm_num)
  have hd36 := dtrig _ (8721/2048) (8883/1048576) (by norm_num) hx36
  have hc36 : (-4462560959/10000000000) ≤ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ≤ (-4310143563/10000000000) := cos_encl2 _ (8721/2048) (isub (-4462560959/10000000000) (-4310143563/10000000000) (imul_py (-4386430961/10000000000) (-4386273561/10000000000) pt282.1 hd36.1 (by norm_num)) (imul_nx (-38064999/5000000000) (38064999/5000000000) pt282.2 hd36.2 (by norm_num)) (by norm_num))
  have hs36 : (-9023773171/10000000000) ≤ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ≤ (-4474565749/5000000000) := sin_encl2 _ (8721/2048) (iadd (-9023773171/10000000000) (-4474565749/5000000000) (imul_py (-8986613569/10000000000) (-89862911/100000000) pt282.2 hd36.1 (by norm_num)) (imul_nx (-18579801/5000000000) (18579801/5000000000) pt282.1 hd36.2 (by norm_num)) (by norm_num))
  have hr36 : (-356586933/5000000000) ≤ rr 36 σ t ∧ rr 36 σ t ≤ (-679239257/10000000000) := imul_px (-356586933/5000000000) (-679239257/10000000000) hp36 hc36 (by norm_num)
  have hi36 : (-721056727/5000000000) ≤ ii 36 σ t ∧ ii 36 σ t ≤ (-1410301383/10000000000) := imul_px (-721056727/5000000000) (-1410301383/10000000000) hp36 hs36 (by norm_num)
  have hS36 : (-21429845071/5000000000) ≤ SR 36 σ t ∧ SR 36 σ t ≤ (-41602046669/10000000000) := SR_step 35 hS35 hr36 (by norm_num)
  have hI36 : (1568906697/2000000000) ≤ SI 36 σ t ∧ SI 36 σ t ≤ (4566295201/5000000000) := SI_step 35 hI35 hi36 (by norm_num)
  have hL37 := logb37
  have hp37 : (2606847/16777216) ≤ (((37:ℕ)):ℝ)^(-σ) ∧ (((37:ℕ)):ℝ)^(-σ) ≤ (1321941/8388608) := rpow_mid 37 (by norm_num) rp452 rp453 h1 h2
  have hx37 : (4490341/1048576) ≤ t * Real.log (((37:ℕ)):ℝ) ∧ t * Real.log (((37:ℕ)):ℝ) ≤ (4508571/1048576) := imul_nn (4490341/1048576) (4508571/1048576) hT hL37 (by norm_num)
  have hd37 := dtrig _ (2197/512) (9115/1048576) (by norm_num) hx37
  have hc37 : (-833892869/2000000000) ≤ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ≤ (-1002665599/2500000000) := cos_encl2 _ (2197/512) (isub (-833892869/2000000000) (-1002665599/2500000000) (imul_py (-2045070319/5000000000) (-4089986103/10000000000) pt283.1 hd37.1 (by norm_num)) (imul_nx (-79323707/10000000000) (79323707/10000000000) pt283.2 hd37.2 (by norm_num)) (by norm_num))
  have hs37 : (-9160835329/10000000000) ≤ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ≤ (-9089381487/10000000000) := sin_encl2 _ (2197/512) (iadd (-9160835329/10000000000) (-9089381487/10000000000) (imul_py (-4562640397/5000000000) (-4562468011/5000000000) pt283.2 hd37.1 (by norm_num)) (imul_nx (-7110907/2000000000) (7110907/2000000000) pt283.1 hd37.2 (by norm_num)) (by norm_num))
  have hr37 : (-328528039/5000000000) ≤ rr 37 σ t ∧ rr 37 σ t ≤ (-311588741/5000000000) := imul_px (-328528039/5000000000) (-311588741/5000000000) hp37 hc37 (by norm_num)
  have hi37 : (-1443634489/10000000000) ≤ ii 37 σ t ∧ ii 37 σ t ≤ (-1412309817/10000000000) := imul_px (-1443634489/10000000000) (-1412309817/10000000000) hp37 hs37 (by norm_num)
  have hS37 : (-2175837311/500000000) ≤ SR 37 σ t ∧ SR 37 σ t ≤ (-42225224151/10000000000) := SR_step 36 hS36 hr37 (by norm_num)
  have hI37 : (1600224749/2500000000) ≤ SI 37 σ t ∧ SI 37 σ t ≤ (1544056117/2000000000) := SI_step 36 hI36 hi37 (by norm_num)
  have e1 := imul_nx (5113210737/2500000000) (21248411241/10000000000) hM hS37 (by norm_num)
  have e2 := imul_nn (7591066153/10000000000) (287248721/312500000) hT hI37 (by norm_num)
  have e3 := icmul (-12155537443/5000000000) (-11528783417/5000000000) (((37:ℕ)):ℝ) (by positivity) hr37 (by norm_num)
  have hPR : (746566843/2000000000) ≤ PRe 37 σ t ∧ PRe 37 σ t ≤ (7382803479/10000000000) := iadd (746566843/2000000000) (7382803479/10000000000) (iadd (28043909101/10000000000) (30440370313/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-51812125969/10000000000) (-25038238383/5000000000) hT hS37 (by norm_num)
  have f2 := imul_py (-753933651/2000000000) (-3100435451/10000000000) hM hI37 (by norm_num)
  have f3 := icmul (-53414476093/10000000000) (-52255463229/10000000000) (((37:ℕ)):ℝ) (by positivity) hi37 (by norm_num)
  have hPI : (3543772711/10000000000) ≤ PIm 37 σ t ∧ PIm 37 σ t ≤ (3553833791/5000000000) := isub (3543772711/10000000000) (3553833791/5000000000) (isub (-24355845259/5000000000) (-46306808511/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (746566843/2000000000)^2 ≤ PRe 37 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3543772711/10000000000)^2 ≤ PIm 37 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 37 σ t (131/256) (33/64) (381/320) (1321941/8388608) (746566843/2000000000) (3543772711/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp37.2 hdR hdI (by norm_num)

theorem cover (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (189/160) ≤ t) (h4 : t ≤ (381/320)) : ZC σ t := by
  rcases le_total σ (65/128) with g1 | g1
  · 
    rcases le_total t (759/640) with g2 | g2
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
    rcases le_total t (759/640) with g5 | g5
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

theorem zeta_ne_zero_rect (s : ℂ) : (1/2) ≤ s.re → s.re ≤ (33/64) → (189/160) ≤ |s.im| → |s.im| ≤ (381/320) → riemannZeta s ≠ 0 := by
  intro h1 h2 h0 h3
  exact zeta_of_ZC s (by linarith) (by linarith) (cover s.re |s.im| h1 h2 h0 h3)

end RB_T120_c77
end EM

#print axioms EM.RB_T120_c77.zeta_ne_zero_rect
