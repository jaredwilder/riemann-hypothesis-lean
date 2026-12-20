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

namespace RB_T120_c79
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

theorem pt0 : ((677336567/1000000000) ≤ Real.cos (1693/2048) ∧ Real.cos (1693/2048) ≤ (6773365671/10000000000)) ∧ ((2298979/3125000) ≤ Real.sin (1693/2048) ∧ Real.sin (1693/2048) ≤ (7356732801/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (2941827/4194304) ≤ (((2:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (131/256) 131 256 (2941827/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (11799217/16777216) :=
  rpow_hi 2 (by norm_num) (65/128) 130 256 (11799217/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((643304029/2500000000) ≤ Real.cos (671/512) ∧ Real.cos (671/512) ≤ (2573216117/10000000000)) ∧ ((2415814547/2500000000) ≤ Real.sin (671/512) ∧ Real.sin (671/512) ≤ (9663258189/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (4781211/8388608) ≤ (((3:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (131/256) 131 256 (4781211/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (300111/524288) :=
  rpow_hi 3 (by norm_num) (65/128) 130 256 (300111/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((-414584799/5000000000) ≤ Real.cos (3387/2048) ∧ Real.cos (3387/2048) ≤ (-829169597/10000000000)) ∧ ((9965564599/10000000000) ≤ Real.sin (3387/2048) ∧ Real.sin (3387/2048) ≤ (49827823/50000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (2063357/4194304) ≤ (((4:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (131/256) 131 256 (2063357/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (8298249/16777216) :=
  rpow_hi 4 (by norm_num) (65/128) 130 256 (8298249/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-855190601/2500000000) ≤ Real.cos (983/512) ∧ Real.cos (983/512) ≤ (-3420762403/10000000000)) ∧ ((2349180503/2500000000) ≤ Real.sin (983/512) ∧ Real.sin (983/512) ≤ (9396722013/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (1840703/4194304) ≤ (((5:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (131/256) 131 256 (1840703/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1852313/4194304) :=
  rpow_hi 5 (by norm_num) (65/128) 130 256 (1852313/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((-2685093557/5000000000) ≤ Real.cos (2189/1024) ∧ Real.cos (2189/1024) ≤ (-5370187113/10000000000)) ∧ ((8435703311/10000000000) ≤ Real.sin (2189/1024) ∧ Real.sin (2189/1024) ≤ (527231457/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (6706951/16777216) ≤ (((6:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (131/256) 131 256 (6706951/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (6754063/16777216) :=
  rpow_hi 6 (by norm_num) (65/128) 130 256 (6754063/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-1363998413/2000000000) ≤ Real.cos (2377/1024) ∧ Real.cos (2377/1024) ≤ (-13320297/19531250)) ∧ ((7313529123/10000000000) ≤ Real.sin (2377/1024) ∧ Real.sin (2377/1024) ≤ (1828382281/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (6198223/16777216) ≤ (((7:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (131/256) 131 256 (6198223/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3122761/8388608) :=
  rpow_hi 7 (by norm_num) (65/128) 130 256 (3122761/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-1578605297/2000000000) ≤ Real.cos (635/256) ∧ Real.cos (635/256) ≤ (-1973256621/2500000000)) ∧ ((1535010849/2500000000) ≤ Real.sin (635/256) ∧ Real.sin (635/256) ≤ (6140043397/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (5788841/16777216) ≤ (((8:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (131/256) 131 256 (5788841/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (5836059/16777216) :=
  rpow_hi 8 (by norm_num) (65/128) 130 256 (5836059/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((-1735142353/2000000000) ≤ Real.cos (671/256) ∧ Real.cos (671/256) ≤ (-2168927941/2500000000)) ∧ ((248656517/500000000) ≤ Real.sin (671/256) ∧ Real.sin (671/256) ≤ (4973130341/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (1362561/4194304) ≤ (((9:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (131/256) 131 256 (1362561/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (5497229/16777216) :=
  rpow_hi 9 (by norm_num) (65/128) 130 256 (5497229/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((-4615901331/5000000000) ≤ Real.cos (2813/1024) ∧ Real.cos (2813/1024) ≤ (-9231802661/10000000000)) ∧ ((3843672673/10000000000) ≤ Real.sin (2813/1024) ∧ Real.sin (2813/1024) ≤ (1921836337/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (5164175/16777216) ≤ (((10:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (131/256) 131 256 (5164175/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2605419/8388608) :=
  rpow_hi 10 (by norm_num) (65/128) 130 256 (2605419/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-2402117807/2500000000) ≤ Real.cos (5859/2048) ∧ Real.cos (5859/2048) ≤ (-9608471227/10000000000)) ∧ ((2770790621/10000000000) ≤ Real.sin (5859/2048) ∧ Real.sin (5859/2048) ≤ (1385395311/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (4918351/16777216) ≤ (((11:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (131/256) 131 256 (4918351/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4964641/16777216) :=
  rpow_hi 11 (by norm_num) (65/128) 130 256 (4964641/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-9843345629/10000000000) ≤ Real.cos (6071/2048) ∧ Real.cos (6071/2048) ≤ (-2460836407/2500000000)) ∧ ((1763107153/10000000000) ≤ Real.sin (6071/2048) ∧ Real.sin (6071/2048) ≤ (881553577/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (4704163/16777216) ≤ (((12:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (131/256) 131 256 (4704163/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1187513/4194304) :=
  rpow_hi 12 (by norm_num) (65/128) 130 256 (1187513/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-2491694849/2500000000) ≤ Real.cos (6267/2048) ∧ Real.cos (6267/2048) ≤ (-1993355879/2000000000)) ∧ ((101804691/1250000000) ≤ Real.sin (6267/2048) ∧ Real.sin (6267/2048) ≤ (814437529/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (282211/1048576) ≤ (((13:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (131/256) 131 256 (282211/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2280425/8388608) :=
  rpow_hi 13 (by norm_num) (65/128) 130 256 (2280425/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((-4999882871/5000000000) ≤ Real.cos (403/128) ∧ Real.cos (403/128) ≤ (-9999765741/10000000000)) ∧ ((-6844793/1000000000) ≤ Real.sin (403/128) ∧ Real.sin (403/128) ≤ (-68447929/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (1086837/4194304) ≤ (((14:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 14 (by norm_num) (131/256) 131 256 (1086837/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4392401/16777216) :=
  rpow_hi 14 (by norm_num) (65/128) 130 256 (4392401/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((-2490132797/2500000000) ≤ Real.cos (827/256) ∧ Real.cos (827/256) ≤ (-9960531187/10000000000)) ∧ ((-887591379/10000000000) ≤ Real.sin (827/256) ∧ Real.sin (827/256) ≤ (-443795689/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (4196543/16777216) ≤ (((15:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 15 (by norm_num) (131/256) 131 256 (4196543/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (530147/2097152) :=
  rpow_hi 15 (by norm_num) (65/128) 130 256 (530147/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((-2465623889/2500000000) ≤ Real.cos (3387/1024) ∧ Real.cos (3387/1024) ≤ (-1972499111/2000000000)) ∧ ((-1652628637/10000000000) ≤ Real.sin (3387/1024) ∧ Real.sin (3387/1024) ≤ (-413157159/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (4060213/16777216) ≤ (((16:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 16 (by norm_num) (131/256) 131 256 (4060213/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((16:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4104431/16777216) :=
  rpow_hi 16 (by norm_num) (65/128) 130 256 (4104431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((-1943485977/2000000000) ≤ Real.cos (3461/1024) ∧ Real.cos (3461/1024) ≤ (-2429357471/2500000000)) ∧ ((-1180207231/5000000000) ≤ Real.sin (3461/1024) ∧ Real.sin (3461/1024) ≤ (-2360414461/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (984047/4194304) ≤ (((17:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 17 (by norm_num) (131/256) 131 256 (984047/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((17:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1989999/8388608) :=
  rpow_hi 17 (by norm_num) (65/128) 130 256 (1989999/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((-4766751557/5000000000) ≤ Real.cos (3531/1024) ∧ Real.cos (3531/1024) ≤ (-9533503113/10000000000)) ∧ ((-3018661689/10000000000) ≤ Real.sin (3531/1024) ∧ Real.sin (3531/1024) ≤ (-377332711/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (1911363/8388608) ≤ (((18:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 18 (by norm_num) (131/256) 131 256 (1911363/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((18:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (483267/2097152) :=
  rpow_hi 18 (by norm_num) (65/128) 130 256 (483267/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((-1863856081/2000000000) ≤ Real.cos (3597/1024) ∧ Real.cos (3597/1024) ≤ (-2329820101/2500000000)) ∧ ((-362643251/1000000000) ≤ Real.sin (3597/1024) ∧ Real.sin (3597/1024) ≤ (-3626432509/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (3718411/16777216) ≤ (((19:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 19 (by norm_num) (131/256) 131 256 (3718411/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((19:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3761431/16777216) :=
  rpow_hi 19 (by norm_num) (65/128) 130 256 (3761431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((-4540362403/5000000000) ≤ Real.cos (7319/2048) ∧ Real.cos (7319/2048) ≤ (-1816144961/2000000000)) ∧ ((-1047032623/2500000000) ≤ Real.sin (7319/2048) ∧ Real.sin (7319/2048) ≤ (-4188130491/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (3622081/16777216) ≤ (((20:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 20 (by norm_num) (131/256) 131 256 (3622081/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((20:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3664721/16777216) :=
  rpow_hi 20 (by norm_num) (65/128) 130 256 (3664721/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((-1102772921/1250000000) ≤ Real.cos (3719/1024) ∧ Real.cos (3719/1024) ≤ (-8822183367/10000000000)) ∧ ((-4708405317/10000000000) ≤ Real.sin (3719/1024) ∧ Real.sin (3719/1024) ≤ (-1177101329/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp58 : (3532769/16777216) ≤ (((21:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 21 (by norm_num) (131/256) 131 256 (3532769/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((21:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1787519/8388608) :=
  rpow_hi 21 (by norm_num) (65/128) 130 256 (1787519/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt60 : ((-8546565541/10000000000) ≤ Real.cos (59/16) ∧ Real.cos (59/16) ≤ (-427328277/500000000)) ∧ ((-5191937737/10000000000) ≤ Real.sin (59/16) ∧ Real.sin (59/16) ≤ (-648992217/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp61 : (3449663/16777216) ≤ (((22:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 22 (by norm_num) (131/256) 131 256 (3449663/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((22:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1745787/8388608) :=
  rpow_hi 22 (by norm_num) (65/128) 130 256 (1745787/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt63 : ((-41291327/50000000) ≤ Real.cos (7661/2048) ∧ Real.cos (7661/2048) ≤ (-8258265399/10000000000)) ∧ ((-5639242201/10000000000) ≤ Real.sin (7661/2048) ∧ Real.sin (7661/2048) ≤ (-28196211/50000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp64 : (210755/1048576) ≤ (((23:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 23 (by norm_num) (131/256) 131 256 (210755/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((23:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3413641/16777216) :=
  rpow_hi 23 (by norm_num) (65/128) 130 256 (3413641/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt66 : ((-7961375041/10000000000) ≤ Real.cos (7765/2048) ∧ Real.cos (7765/2048) ≤ (-24879297/31250000)) ∧ ((-6051157531/10000000000) ≤ Real.sin (7765/2048) ∧ Real.sin (7765/2048) ≤ (-605115753/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp67 : (3299435/16777216) ≤ (((24:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 24 (by norm_num) (131/256) 131 256 (3299435/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((24:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (208791/1048576) :=
  rpow_hi 24 (by norm_num) (65/128) 130 256 (208791/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt69 : ((-7659676917/10000000000) ≤ Real.cos (983/256) ∧ Real.cos (983/256) ≤ (-1914919229/2500000000)) ∧ ((-257151627/400000000) ≤ Real.sin (983/256) ∧ Real.sin (983/256) ≤ (-3214395337/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp70 : (3231227/16777216) ≤ (((25:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 25 (by norm_num) (131/256) 131 256 (3231227/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (((25:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3272117/16777216) :=
  rpow_hi 25 (by norm_num) (65/128) 130 256 (3272117/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt72 : ((-1837506017/2500000000) ≤ Real.cos (995/256) ∧ Real.cos (995/256) ≤ (-7350024067/10000000000)) ∧ ((-6780644971/10000000000) ≤ Real.sin (995/256) ∧ Real.sin (995/256) ≤ (-678064497/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp73 : (3167023/16777216) ≤ (((26:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 26 (by norm_num) (131/256) 131 256 (3167023/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((26:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (400949/2097152) :=
  rpow_hi 26 (by norm_num) (65/128) 130 256 (400949/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt75 : ((-3519056191/5000000000) ≤ Real.cos (2013/512) ∧ Real.cos (2013/512) ≤ (-7038112381/10000000000)) ∧ ((-7103870361/10000000000) ≤ Real.sin (2013/512) ∧ Real.sin (2013/512) ≤ (-177596759/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp76 : (1553223/8388608) ≤ (((27:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 27 (by norm_num) (131/256) 131 256 (1553223/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (((27:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (196669/1048576) :=
  rpow_hi 27 (by norm_num) (65/128) 130 256 (196669/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt78 : ((-3361425843/5000000000) ≤ Real.cos (8141/2048) ∧ Real.cos (8141/2048) ≤ (-1344570337/2000000000)) ∧ ((-7402922749/10000000000) ≤ Real.sin (8141/2048) ∧ Real.sin (8141/2048) ≤ (-1850730687/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp79 : (1524585/8388608) ≤ (((28:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 28 (by norm_num) (131/256) 131 256 (1524585/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (((28:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (772281/4194304) :=
  rpow_hi 28 (by norm_num) (65/128) 130 256 (772281/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt81 : ((-6406151639/10000000000) ≤ Real.cos (8227/2048) ∧ Real.cos (8227/2048) ≤ (-3203075819/5000000000)) ∧ ((-7678621047/10000000000) ≤ Real.sin (8227/2048) ∧ Real.sin (8227/2048) ≤ (-3839310523/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp82 : (2994905/16777216) ≤ (((29:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 29 (by norm_num) (131/256) 131 256 (2994905/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (((29:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (758641/4194304) :=
  rpow_hi 29 (by norm_num) (65/128) 130 256 (758641/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt84 : ((-6089782483/10000000000) ≤ Real.cos (4155/1024) ∧ Real.cos (4155/1024) ≤ (-3044891241/5000000000)) ∧ ((-396593461/500000000) ≤ Real.sin (4155/1024) ∧ Real.sin (4155/1024) ≤ (-7931869219/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp85 : (2943397/16777216) ≤ (((30:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 30 (by norm_num) (131/256) 131 256 (2943397/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (((30:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2982769/16777216) :=
  rpow_hi 30 (by norm_num) (65/128) 130 256 (2982769/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt87 : ((-5775377087/10000000000) ≤ Real.cos (4195/1024) ∧ Real.cos (4195/1024) ≤ (-2887688543/5000000000)) ∧ ((-816364009/1000000000) ≤ Real.sin (4195/1024) ∧ Real.sin (4195/1024) ≤ (-8163640089/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp88 : (1447211/8388608) ≤ (((31:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 31 (by norm_num) (131/256) 131 256 (1447211/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (((31:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1466757/8388608) :=
  rpow_hi 31 (by norm_num) (65/128) 130 256 (1466757/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt90 : ((-5464434153/10000000000) ≤ Real.cos (8467/2048) ∧ Real.cos (8467/2048) ≤ (-683054269/1250000000)) ∧ ((-8374960263/10000000000) ≤ Real.sin (8467/2048) ∧ Real.sin (8467/2048) ≤ (-4187480131/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp91 : (2847777/16777216) ≤ (((32:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 32 (by norm_num) (131/256) 131 256 (2847777/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (((32:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1443299/8388608) :=
  rpow_hi 32 (by norm_num) (65/128) 130 256 (1443299/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt93 : ((-2574976909/5000000000) ≤ Real.cos (8543/2048) ∧ Real.cos (8543/2048) ≤ (-5149953817/10000000000)) ∧ ((-8571929519/10000000000) ≤ Real.sin (8543/2048) ∧ Real.sin (8543/2048) ≤ (-4285964759/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp94 : (1401643/8388608) ≤ (((33:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 33 (by norm_num) (131/256) 131 256 (1401643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (((33:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1420921/8388608) :=
  rpow_hi 33 (by norm_num) (65/128) 130 256 (1420921/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt96 : ((-4841204859/10000000000) ≤ Real.cos (1077/256) ∧ Real.cos (1077/256) ≤ (-2420602429/5000000000)) ∧ ((-8750013459/10000000000) ≤ Real.sin (1077/256) ∧ Real.sin (1077/256) ≤ (-4375006729/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp97 : (690197/4194304) ≤ (((34:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 34 (by norm_num) (131/256) 131 256 (690197/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (((34:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2799085/16777216) :=
  rpow_hi 34 (by norm_num) (65/128) 130 256 (2799085/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt99 : ((-2269681383/5000000000) ≤ Real.cos (4343/1024) ∧ Real.cos (4343/1024) ≤ (-907872553/2000000000)) ∧ ((-8910341503/10000000000) ≤ Real.sin (4343/1024) ∧ Real.sin (4343/1024) ≤ (-4455170751/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp100 : (1360069/8388608) ≤ (((35:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 35 (by norm_num) (131/256) 131 256 (1360069/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (((35:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (344773/2097152) :=
  rpow_hi 35 (by norm_num) (65/128) 130 256 (344773/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt102 : ((-169465661/400000000) ≤ Real.cos (8755/2048) ∧ Real.cos (8755/2048) ≤ (-1059160381/2500000000)) ∧ ((-9058193451/10000000000) ≤ Real.sin (8755/2048) ∧ Real.sin (8755/2048) ≤ (-181163869/200000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp103 : (2681207/16777216) ≤ (((36:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 36 (by norm_num) (131/256) 131 256 (2681207/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (((36:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (84969/524288) :=
  rpow_hi 36 (by norm_num) (65/128) 130 256 (84969/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt105 : ((-787618009/2000000000) ≤ Real.cos (4411/1024) ∧ Real.cos (4411/1024) ≤ (-984522511/2500000000)) ∧ ((-287247591/312500000) ≤ Real.sin (4411/1024) ∧ Real.sin (4411/1024) ≤ (-9191922911/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp106 : (2643877/16777216) ≤ (((37:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 37 (by norm_num) (131/256) 131 256 (2643877/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp107 : (((37:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2681439/16777216) :=
  rpow_hi 37 (by norm_num) (65/128) 130 256 (2681439/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt108 : ((-3644419897/10000000000) ≤ Real.cos (8887/2048) ∧ Real.cos (8887/2048) ≤ (-455552487/1250000000)) ∧ ((-931226093/1000000000) ≤ Real.sin (8887/2048) ∧ Real.sin (8887/2048) ≤ (-9312260929/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp109 : (1304021/8388608) ≤ (((38:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 38 (by norm_num) (131/256) 131 256 (1304021/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (((38:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1322685/8388608) :=
  rpow_hi 38 (by norm_num) (65/128) 130 256 (1322685/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt111 : ((-837919937/2500000000) ≤ Real.cos (8951/2048) ∧ Real.cos (8951/2048) ≤ (-3351679747/10000000000)) ∧ ((-2355395971/2500000000) ≤ Real.sin (8951/2048) ∧ Real.sin (8951/2048) ≤ (-9421583883/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp112 : (2573605/16777216) ≤ (((39:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 39 (by norm_num) (131/256) 131 256 (2573605/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (((39:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2610705/16777216) :=
  rpow_hi 39 (by norm_num) (65/128) 130 256 (2610705/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt114 : ((-191560239/625000000) ≤ Real.cos (9013/2048) ∧ Real.cos (9013/2048) ≤ (-3064963823/10000000000)) ∧ ((-9518718231/10000000000) ≤ Real.sin (9013/2048) ∧ Real.sin (9013/2048) ≤ (-951871823/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp115 : (2540477/16777216) ≤ (((40:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 40 (by norm_num) (131/256) 131 256 (2540477/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp116 : (((40:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2577355/16777216) :=
  rpow_hi 40 (by norm_num) (65/128) 130 256 (2577355/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt117 : ((-2784819771/10000000000) ≤ Real.cos (9073/2048) ∧ Real.cos (9073/2048) ≤ (-278481977/1000000000)) ∧ ((-192088291/200000000) ≤ Real.sin (9073/2048) ∧ Real.sin (9073/2048) ≤ (-9604414549/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp118 : (2508579/16777216) ≤ (((41:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 41 (by norm_num) (131/256) 131 256 (2508579/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp119 : (((41:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2545239/16777216) :=
  rpow_hi 41 (by norm_num) (65/128) 130 256 (2545239/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt120 : ((-501402567/2000000000) ≤ Real.cos (2283/512) ∧ Real.cos (2283/512) ≤ (-1253506417/5000000000)) ∧ ((-193612899/200000000) ≤ Real.sin (2283/512) ∧ Real.sin (2283/512) ≤ (-9680644949/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp121 : (2477835/16777216) ≤ (((42:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 42 (by norm_num) (131/256) 131 256 (2477835/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp122 : (((42:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1257141/8388608) :=
  rpow_hi 42 (by norm_num) (65/128) 130 256 (1257141/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp123 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (33/64) 132 256 (5867745/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp124 : (((2:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (11767313/16777216) :=
  rpow_hi 2 (by norm_num) (131/256) 131 256 (11767313/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp125 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (33/64) 132 256 (9521473/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp126 : (((3:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (9562427/16777216) :=
  rpow_hi 3 (by norm_num) (131/256) 131 256 (9562427/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp127 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (33/64) 132 256 (8208855/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp128 : (((4:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (8253433/16777216) :=
  rpow_hi 4 (by norm_num) (131/256) 131 256 (8253433/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp129 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (33/64) 132 256 (1829167/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp130 : (((5:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (7362817/16777216) :=
  rpow_hi 5 (by norm_num) (131/256) 131 256 (7362817/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp131 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (33/64) 132 256 (6660173/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp132 : (((6:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1676739/4194304) :=
  rpow_hi 6 (by norm_num) (131/256) 131 256 (1676739/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp133 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (33/64) 132 256 (768911/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp134 : (((7:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1549557/4194304) :=
  rpow_hi 7 (by norm_num) (131/256) 131 256 (1549557/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp135 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (33/64) 132 256 (2871005/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp136 : (((8:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (2894423/8388608) :=
  rpow_hi 8 (by norm_num) (131/256) 131 256 (2894423/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp137 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (33/64) 132 256 (5403665/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp138 : (((9:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (5450249/16777216) :=
  rpow_hi 9 (by norm_num) (131/256) 131 256 (5450249/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp139 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (33/64) 132 256 (2558967/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp140 : (((10:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1291045/4194304) :=
  rpow_hi 10 (by norm_num) (131/256) 131 256 (1291045/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp141 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (33/64) 132 256 (4872497/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp142 : (((11:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1229589/4194304) :=
  rpow_hi 11 (by norm_num) (131/256) 131 256 (1229589/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp143 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (33/64) 132 256 (2329361/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp144 : (((12:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (588021/2097152) :=
  rpow_hi 12 (by norm_num) (131/256) 131 256 (588021/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp145 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (33/64) 132 256 (4470361/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp146 : (((13:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (4515381/16777216) :=
  rpow_hi 13 (by norm_num) (131/256) 131 256 (4515381/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp147 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (33/64) 132 256 (4302763/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp148 : (((14:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (4347353/16777216) :=
  rpow_hi 14 (by norm_num) (131/256) 131 256 (4347353/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp149 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (33/64) 132 256 (4152385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp150 : (((15:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1049137/4194304) :=
  rpow_hi 15 (by norm_num) (131/256) 131 256 (1049137/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp151 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 16 (by norm_num) (33/64) 132 256 (4016477/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp152 : (((16:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (2030109/8388608) :=
  rpow_hi 16 (by norm_num) (131/256) 131 256 (2030109/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp153 : (3892865/16777216) ≤ (((17:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 17 (by norm_num) (33/64) 132 256 (3892865/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp154 : (((17:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (3936193/16777216) :=
  rpow_hi 17 (by norm_num) (131/256) 131 256 (3936193/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp155 : (118119/524288) ≤ (((18:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 18 (by norm_num) (33/64) 132 256 (118119/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp156 : (((18:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (3822731/16777216) :=
  rpow_hi 18 (by norm_num) (131/256) 131 256 (3822731/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp157 : (229743/1048576) ≤ (((19:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 19 (by norm_num) (33/64) 132 256 (229743/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp158 : (((19:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (232401/1048576) :=
  rpow_hi 19 (by norm_num) (131/256) 131 256 (232401/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp159 : (1789971/8388608) ≤ (((20:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 20 (by norm_num) (33/64) 132 256 (1789971/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp160 : (((20:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1811043/8388608) :=
  rpow_hi 20 (by norm_num) (131/256) 131 256 (1811043/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp161 : (3491003/16777216) ≤ (((21:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 21 (by norm_num) (33/64) 132 256 (3491003/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp162 : (((21:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1766387/8388608) :=
  rpow_hi 21 (by norm_num) (131/256) 131 256 (1766387/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp163 : (3408261/16777216) ≤ (((22:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 22 (by norm_num) (33/64) 132 256 (3408261/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp164 : (((22:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (862417/4194304) :=
  rpow_hi 22 (by norm_num) (131/256) 131 256 (862417/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp165 : (3331031/16777216) ≤ (((23:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 23 (by norm_num) (33/64) 132 256 (3331031/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp166 : (((23:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (3372085/16777216) :=
  rpow_hi 23 (by norm_num) (131/256) 131 256 (3372085/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp167 : (407341/2097152) ≤ (((24:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 24 (by norm_num) (33/64) 132 256 (407341/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp168 : (((24:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (206215/1048576) :=
  rpow_hi 24 (by norm_num) (131/256) 131 256 (206215/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp169 : (3190853/16777216) ≤ (((25:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 25 (by norm_num) (33/64) 132 256 (3190853/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp170 : (((25:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (6311/32768) :=
  rpow_hi 25 (by norm_num) (131/256) 131 256 (6311/32768) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp171 : (3126971/16777216) ≤ (((26:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 26 (by norm_num) (33/64) 132 256 (3126971/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp172 : (((26:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (791757/4194304) :=
  rpow_hi 26 (by norm_num) (131/256) 131 256 (791757/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp173 : (3066709/16777216) ≤ (((27:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 27 (by norm_num) (33/64) 132 256 (3066709/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp174 : (((27:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (3106451/16777216) :=
  rpow_hi 27 (by norm_num) (131/256) 131 256 (3106451/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp175 : (1504869/8388608) ≤ (((28:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 28 (by norm_num) (33/64) 132 256 (1504869/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp176 : (((28:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (3049175/16777216) :=
  rpow_hi 28 (by norm_num) (131/256) 131 256 (3049175/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp177 : (2955769/16777216) ≤ (((29:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 29 (by norm_num) (33/64) 132 256 (2955769/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp178 : (((29:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1497455/8388608) :=
  rpow_hi 29 (by norm_num) (131/256) 131 256 (1497455/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp179 : (1452275/8388608) ≤ (((30:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 30 (by norm_num) (33/64) 132 256 (1452275/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp180 : (((30:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1471701/8388608) :=
  rpow_hi 30 (by norm_num) (131/256) 131 256 (1471701/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp181 : (2855855/16777216) ≤ (((31:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 31 (by norm_num) (33/64) 132 256 (2855855/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp182 : (((31:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (2894427/16777216) :=
  rpow_hi 31 (by norm_num) (131/256) 131 256 (2894427/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp183 : (702371/4194304) ≤ (((32:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 32 (by norm_num) (33/64) 132 256 (702371/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp184 : (((32:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1423891/8388608) :=
  rpow_hi 32 (by norm_num) (131/256) 131 256 (1423891/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp185 : (2765259/16777216) ≤ (((33:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 33 (by norm_num) (33/64) 132 256 (2765259/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp186 : (((33:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (2803291/16777216) :=
  rpow_hi 33 (by norm_num) (131/256) 131 256 (2803291/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp187 : (2723019/16777216) ≤ (((34:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 34 (by norm_num) (33/64) 132 256 (2723019/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp188 : (((34:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (2760793/16777216) :=
  rpow_hi 34 (by norm_num) (131/256) 131 256 (2760793/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp189 : (1341311/8388608) ≤ (((35:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 35 (by norm_num) (33/64) 132 256 (1341311/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp190 : (((35:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (2720143/16777216) :=
  rpow_hi 35 (by norm_num) (131/256) 131 256 (2720143/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp191 : (82623/524288) ≤ (((36:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 36 (by norm_num) (33/64) 132 256 (82623/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp192 : (((36:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (670303/4194304) :=
  rpow_hi 36 (by norm_num) (131/256) 131 256 (670303/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp193 : (2606847/16777216) ≤ (((37:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 37 (by norm_num) (33/64) 132 256 (2606847/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp194 : (((37:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1321941/8388608) :=
  rpow_hi 37 (by norm_num) (131/256) 131 256 (1321941/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp195 : (1285623/8388608) ≤ (((38:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 38 (by norm_num) (33/64) 132 256 (1285623/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp196 : (((38:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (2608047/16777216) :=
  rpow_hi 38 (by norm_num) (131/256) 131 256 (2608047/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt197 : ((6748181071/10000000000) ≤ Real.cos (425/512) ∧ Real.cos (425/512) ≤ (421761317/625000000)) ∧ ((1475968187/2000000000) ≤ Real.sin (425/512) ∧ Real.sin (425/512) ≤ (922480117/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt198 : ((2521276983/10000000000) ≤ Real.cos (2695/2048) ∧ Real.cos (2695/2048) ≤ (315159623/1250000000)) ∧ ((9676939721/10000000000) ≤ Real.sin (2695/2048) ∧ Real.sin (2695/2048) ≤ (4838469861/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt199 : ((-446205223/5000000000) ≤ Real.cos (425/256) ∧ Real.cos (425/256) ≤ (-178482089/2000000000)) ∧ ((9960100581/10000000000) ≤ Real.sin (425/256) ∧ Real.sin (425/256) ≤ (4980050291/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt200 : ((-698813831/2000000000) ≤ Real.cos (987/512) ∧ Real.cos (987/512) ≤ (-1747034577/5000000000)) ∧ ((4684855407/5000000000) ≤ Real.sin (987/512) ∧ Real.sin (987/512) ≤ (1873942163/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt201 : ((-1360006057/2500000000) ≤ Real.cos (4395/2048) ∧ Real.cos (4395/2048) ≤ (-5440024227/10000000000)) ∧ ((4195418227/5000000000) ≤ Real.sin (4395/2048) ∧ Real.sin (4395/2048) ≤ (1678167291/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt202 : ((-6887547723/10000000000) ≤ Real.cos (4773/2048) ∧ Real.cos (4773/2048) ≤ (-3443773861/5000000000)) ∧ ((7249943887/10000000000) ≤ Real.sin (4773/2048) ∧ Real.sin (4773/2048) ≤ (453121493/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt203 : ((-248519079/312500000) ≤ Real.cos (1275/512) ∧ Real.cos (1275/512) ≤ (-7952610527/10000000000)) ∧ ((6062671507/10000000000) ≤ Real.sin (1275/512) ∧ Real.sin (1275/512) ≤ (1515667877/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt204 : ((-4363124397/5000000000) ≤ Real.cos (5389/2048) ∧ Real.cos (5389/2048) ≤ (-8726248793/10000000000)) ∧ ((4883910523/10000000000) ≤ Real.sin (5389/2048) ∧ Real.sin (5389/2048) ≤ (1220977631/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt205 : ((-370902347/400000000) ≤ Real.cos (353/128) ∧ Real.cos (353/128) ≤ (-4636279337/5000000000)) ∧ ((1872141529/5000000000) ≤ Real.sin (353/128) ∧ Real.sin (353/128) ≤ (3744283059/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt206 : ((-9638981931/10000000000) ≤ Real.cos (2941/1024) ∧ Real.cos (2941/1024) ≤ (-963898193/1000000000)) ∧ ((106508421/400000000) ≤ Real.sin (2941/1024) ∧ Real.sin (2941/1024) ≤ (1331355263/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt207 : ((-9863330687/10000000000) ≤ Real.cos (6095/2048) ∧ Real.cos (6095/2048) ≤ (-4931665343/5000000000)) ∧ ((65905481/400000000) ≤ Real.sin (6095/2048) ∧ Real.sin (6095/2048) ≤ (823818513/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt208 : ((-997563901/1000000000) ≤ Real.cos (6291/2048) ∧ Real.cos (6291/2048) ≤ (-9975639009/10000000000)) ∧ ((348793041/5000000000) ≤ Real.sin (6291/2048) ∧ Real.sin (6291/2048) ≤ (697586083/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt209 : ((-1999637037/2000000000) ≤ Real.cos (6473/2048) ∧ Real.cos (6473/2048) ≤ (-312443287/312500000)) ∧ ((-47626813/2500000000) ≤ Real.sin (6473/2048) ∧ Real.sin (6473/2048) ≤ (-190507251/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt210 : ((-4974230289/5000000000) ≤ Real.cos (3321/1024) ∧ Real.cos (3321/1024) ≤ (-9948460577/10000000000)) ∧ ((-7921629/78125000) ≤ Real.sin (3321/1024) ∧ Real.sin (3321/1024) ≤ (-1013968511/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt211 : ((-9839851529/10000000000) ≤ Real.cos (6801/2048) ∧ Real.cos (6801/2048) ≤ (-1229981441/1250000000)) ∧ ((-445626097/2500000000) ≤ Real.sin (6801/2048) ∧ Real.sin (6801/2048) ≤ (-1782504387/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt212 : ((-4842733787/5000000000) ≤ Real.cos (6949/2048) ∧ Real.cos (6949/2048) ≤ (-9685467573/10000000000)) ∧ ((-1244158137/5000000000) ≤ Real.sin (6949/2048) ∧ Real.sin (6949/2048) ≤ (-2488316273/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt213 : ((-4745671323/5000000000) ≤ Real.cos (3545/1024) ∧ Real.cos (3545/1024) ≤ (-1898268529/2000000000)) ∧ ((-3148716371/10000000000) ≤ Real.sin (3545/1024) ∧ Real.sin (3545/1024) ≤ (-314871637/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt214 : ((-185376617/200000000) ≤ Real.cos (3611/1024) ∧ Real.cos (3611/1024) ≤ (-9268830849/10000000000)) ∧ ((-469187707/1250000000) ≤ Real.sin (3611/1024) ∧ Real.sin (3611/1024) ≤ (-750700331/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt215 : ((-9020511833/10000000000) ≤ Real.cos (1837/512) ∧ Real.cos (1837/512) ≤ (-1127563979/1250000000)) ∧ ((-4316290803/10000000000) ≤ Real.sin (1837/512) ∧ Real.sin (1837/512) ≤ (-2158145401/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt216 : ((-8752268553/10000000000) ≤ Real.cos (1867/512) ∧ Real.cos (1867/512) ≤ (-1094033569/1250000000)) ∧ ((-4837126749/10000000000) ≤ Real.sin (1867/512) ∧ Real.sin (1867/512) ≤ (-1209281687/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt217 : ((-1693919511/2000000000) ≤ Real.cos (3791/1024) ∧ Real.cos (3791/1024) ≤ (-4234798777/5000000000)) ∧ ((-5316570067/10000000000) ≤ Real.sin (3791/1024) ∧ Real.sin (3791/1024) ≤ (-2658285033/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt218 : ((-8174776267/10000000000) ≤ Real.cos (7691/2048) ∧ Real.cos (7691/2048) ≤ (-4087388133/5000000000)) ∧ ((-1151920709/2000000000) ≤ Real.sin (7691/2048) ∧ Real.sin (7691/2048) ≤ (-719950443/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt219 : ((-7871884061/10000000000) ≤ Real.cos (7795/2048) ∧ Real.cos (7795/2048) ≤ (-393594203/500000000)) ∧ ((-3083562929/5000000000) ≤ Real.sin (7795/2048) ∧ Real.sin (7795/2048) ≤ (-6167125857/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt220 : ((-189037309/250000000) ≤ Real.cos (7895/2048) ∧ Real.cos (7895/2048) ≤ (-7561492359/10000000000)) ∧ ((-3271996077/5000000000) ≤ Real.sin (7895/2048) ∧ Real.sin (7895/2048) ≤ (-6543992153/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt221 : ((-1811637317/2500000000) ≤ Real.cos (7991/2048) ∧ Real.cos (7991/2048) ≤ (-7246549267/10000000000)) ∧ ((-6891119193/10000000000) ≤ Real.sin (7991/2048) ∧ Real.sin (7991/2048) ≤ (-861389899/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt222 : ((-6926259797/10000000000) ≤ Real.cos (2021/512) ∧ Real.cos (2021/512) ≤ (-1731564949/2500000000)) ∧ ((-3606484619/5000000000) ≤ Real.sin (2021/512) ∧ Real.sin (2021/512) ≤ (-7212969237/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt223 : ((-165159127/250000000) ≤ Real.cos (8173/2048) ∧ Real.cos (8173/2048) ≤ (-6606365079/10000000000)) ∧ ((-3753529687/5000000000) ≤ Real.sin (8173/2048) ∧ Real.sin (8173/2048) ≤ (-7507059373/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt224 : ((-3142698041/5000000000) ≤ Real.cos (8259/2048) ∧ Real.cos (8259/2048) ≤ (-6285396081/10000000000)) ∧ ((-7777775781/10000000000) ≤ Real.sin (8259/2048) ∧ Real.sin (8259/2048) ≤ (-388888789/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt225 : ((-5965108703/10000000000) ≤ Real.cos (4171/1024) ∧ Real.cos (4171/1024) ≤ (-2982554351/5000000000)) ∧ ((-8026049973/10000000000) ≤ Real.sin (4171/1024) ∧ Real.sin (4171/1024) ≤ (-2006512493/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt226 : ((-2821545007/5000000000) ≤ Real.cos (8423/2048) ∧ Real.cos (8423/2048) ≤ (-5643090013/10000000000)) ∧ ((-4127818283/5000000000) ≤ Real.sin (8423/2048) ∧ Real.sin (8423/2048) ≤ (-1651127313/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt227 : ((-5324650099/10000000000) ≤ Real.cos (8501/2048) ∧ Real.cos (8501/2048) ≤ (-2662325049/5000000000)) ∧ ((-2116130037/2500000000) ≤ Real.sin (8501/2048) ∧ Real.sin (8501/2048) ≤ (-8464520147/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt228 : ((-5011169337/10000000000) ≤ Real.cos (67/16) ∧ Real.cos (67/16) ≤ (-626396167/1250000000)) ∧ ((-270431119/312500000) ≤ Real.sin (67/16) ∧ Real.sin (67/16) ≤ (-8653795807/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt229 : ((-2349795533/5000000000) ≤ Real.cos (8649/2048) ∧ Real.cos (8649/2048) ≤ (-939918213/2000000000)) ∧ ((-4413440943/5000000000) ≤ Real.sin (8649/2048) ∧ Real.sin (8649/2048) ≤ (-1765376377/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt230 : ((-4386430961/10000000000) ≤ Real.cos (8721/2048) ∧ Real.cos (8721/2048) ≤ (-54830387/125000000)) ∧ ((-8986613569/10000000000) ≤ Real.sin (8721/2048) ∧ Real.sin (8721/2048) ≤ (-140415837/156250000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt231 : ((-2040613641/5000000000) ≤ Real.cos (4395/1024) ∧ Real.cos (4395/1024) ≤ (-4081227281/10000000000)) ∧ ((-28528971/31250000) ≤ Real.sin (4395/1024) ∧ Real.sin (4395/1024) ≤ (-9129270719/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt232 : ((-1890217047/5000000000) ≤ Real.cos (8857/2048) ∧ Real.cos (8857/2048) ≤ (-3780434093/10000000000)) ∧ ((-9257878703/10000000000) ≤ Real.sin (8857/2048) ∧ Real.sin (8857/2048) ≤ (-4628939351/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt233 : ((-3484750373/10000000000) ≤ Real.cos (4461/1024) ∧ Real.cos (4461/1024) ≤ (-871187593/2500000000)) ∧ ((-1171647577/1250000000) ≤ Real.sin (4461/1024) ∧ Real.sin (4461/1024) ≤ (-1874636123/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt234 : ((-3190184751/10000000000) ≤ Real.cos (4493/1024) ∧ Real.cos (4493/1024) ≤ (-12760739/40000000)) ∧ ((-1895496993/2000000000) ≤ Real.sin (4493/1024) ∧ Real.sin (4493/1024) ≤ (-2369371241/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt235 : ((-580370153/2000000000) ≤ Real.cos (1131/256) ∧ Real.cos (1131/256) ≤ (-725462691/2500000000)) ∧ ((-9569705437/10000000000) ≤ Real.sin (1131/256) ∧ Real.sin (1131/256) ≤ (-2392426359/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt236 : ((-653892659/2500000000) ≤ Real.cos (9109/2048) ∧ Real.cos (9109/2048) ≤ (-523114127/2000000000)) ∧ ((-9651880141/10000000000) ≤ Real.sin (9109/2048) ∧ Real.sin (9109/2048) ≤ (-482594007/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt237 : ((-23364667/100000000) ≤ Real.cos (573/128) ∧ Real.cos (573/128) ≤ (-2336466699/10000000000)) ∧ ((-9723215691/10000000000) ≤ Real.sin (573/128) ∧ Real.sin (573/128) ≤ (-972321569/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt238 : ((-258122489/1250000000) ≤ Real.cos (9225/2048) ∧ Real.cos (9225/2048) ≤ (-2064979911/10000000000)) ∧ ((-1956894049/2000000000) ≤ Real.sin (9225/2048) ∧ Real.sin (9225/2048) ≤ (-2446117561/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp239 : (1224089/8388608) ≤ (((43:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 43 (by norm_num) (131/256) 131 256 (1224089/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp240 : (((43:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1242209/8388608) :=
  rpow_hi 43 (by norm_num) (65/128) 130 256 (1242209/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt241 : ((-1791893649/10000000000) ≤ Real.cos (4641/1024) ∧ Real.cos (4641/1024) ≤ (-111993353/625000000)) ∧ ((-9838146023/10000000000) ≤ Real.sin (4641/1024) ∧ Real.sin (4641/1024) ≤ (-4919073011/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp242 : (1209773/8388608) ≤ (((44:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 44 (by norm_num) (131/256) 131 256 (1209773/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp243 : (((44:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1227791/8388608) :=
  rpow_hi 44 (by norm_num) (65/128) 130 256 (1227791/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp244 : (2537037/16777216) ≤ (((39:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 39 (by norm_num) (33/64) 132 256 (2537037/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp245 : (((39:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1286805/8388608) :=
  rpow_hi 39 (by norm_num) (131/256) 131 256 (1286805/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (65/128) ≤ σ) (h2 : σ ≤ (131/256)) (h3 : (381/320) ≤ t) (h4 : t ≤ (153/128)) : ZC σ t := by
  refine ⟨42, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (381/320) ≤ t ∧ t ≤ (153/128) := ⟨h3, h4⟩
  have hM : (-63/128) ≤ σ - 1 ∧ σ - 1 ≤ (-125/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2941827/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11799217/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (864857/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (868775/1048576) := imul_nn (864857/1048576) (868775/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1693/2048) (1959/1048576) (by norm_num) hx2
  have hc2 : (6759609647/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (6787109873/10000000000) := cos_encl2 _ (1693/2048) (isub (6759609647/10000000000) (6787109873/10000000000) (imul_nn (6773353849/10000000000) (6773365671/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-6872101/5000000000) (6872101/5000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3672032817/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (921173391/1250000000) := sin_encl2 _ (1693/2048) (iadd (3672032817/5000000000) (921173391/1250000000) (imul_nn (7356719961/10000000000) (7356732801/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-12654327/10000000000) (12654327/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4741097013/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (954658773/2000000000) := imul_nn (4741097013/10000000000) (954658773/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (1030205277/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (5182802551/10000000000) := imul_nn (1030205277/2000000000) (5182802551/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (14741097013/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (2954658773/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1030205277/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (5182802551/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4781211/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (300111/524288) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1371441/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1376975/1048576) := imul_nn (1371441/1048576) (1376975/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (671/512) (2767/1048576) (by norm_num) hx3
  have hc3 : (2547707587/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1299357843/5000000000) := cos_encl2 _ (671/512) (isub (2547707587/10000000000) (1299357843/5000000000) (imul_nn (643301789/2500000000) (2573216117/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-25499569/10000000000) (25499569/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1207054287/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2417512109/2500000000) := sin_encl2 _ (671/512) (iadd (1207054287/1250000000) (2417512109/2500000000) (imul_nn (9663224543/10000000000) (9663258189/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-6790247/10000000000) (6790247/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1452103559/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1487547233/10000000000) := imul_nn (1452103559/10000000000) (1487547233/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2751913659/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5535293401/10000000000) := imul_nn (2751913659/5000000000) (5535293401/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (4048300143/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8130420549/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (10654853703/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (669880997/625000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2063357/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8298249/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (865367/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (868777/524288) := imul_nn (865367/524288) (868777/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3387/2048) (1705/524288) (by norm_num) hx4
  have hc4 : (-215394477/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-398378451/5000000000) := cos_encl2 _ (3387/2048) (isub (-215394477/2500000000) (-398378451/5000000000) (imul_py (-414584799/5000000000) (-207291303/2500000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-3240831/1000000000) (3240831/1000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4981407709/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2492065271/2500000000) := sin_encl2 _ (3387/2048) (iadd (4981407709/5000000000) (2492065271/2500000000) (imul_nn (4982755951/5000000000) (49827823/50000000) pt6.2 hd4.1 (by norm_num)) (imul_nx (-674121/2500000000) (674121/2500000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-213074327/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-391958697/10000000000) := imul_px (-213074327/5000000000) (-391958697/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4901133759/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4930443321/10000000000) := imul_nn (4901133759/10000000000) (4930443321/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (7883525959/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (15868882401/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (7777993731/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (15648539273/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1840703/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1852313/4194304) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (2009137/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2017231/1048576) := imul_nn (2009137/1048576) (2017231/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (983/512) (4047/1048576) (by norm_num) hx5
  have hc5 : (-3457029241/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-423058761/1250000000) := cos_encl2 _ (983/512) (isub (-3457029241/10000000000) (-423058761/1250000000) (imul_py (-855190601/2500000000) (-136829477/400000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-36266837/10000000000) (36266837/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2345862381/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4704962257/5000000000) := sin_encl2 _ (983/512) (iadd (2345862381/2500000000) (4704962257/5000000000) (imul_nn (375866081/400000000) (9396722013/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-13202501/10000000000) (13202501/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-1526713421/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-371325269/2500000000) := imul_px (-1526713421/10000000000) (-371325269/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (1029499989/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4155665757/10000000000) := imul_nn (1029499989/2500000000) (4155665757/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (14240338497/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (575343253/400000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (9836993709/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1980420503/1000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6706951/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6754063/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (2236941/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2246131/1048576) := imul_nn (2236941/1048576) (2246131/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (2189/1024) (4595/1048576) (by norm_num) hx6
  have hc6 : (-1351788373/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1333292293/2500000000) := cos_encl2 _ (2189/1024) (isub (-1351788373/2500000000) (-1333292293/2500000000) (imul_py (-2685093557/5000000000) (-107402711/200000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-18483189/5000000000) (18483189/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4206044719/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (8459236189/10000000000) := sin_encl2 _ (2189/1024) (iadd (4206044719/5000000000) (8459236189/10000000000) (imul_nn (1687124463/2000000000) (527231457/625000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-23532877/10000000000) (23532877/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-2176776847/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-2132016677/10000000000) := imul_px (-2176776847/10000000000) (-2132016677/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (3362862567/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (170273227/500000000) := imul_nn (3362862567/10000000000) (170273227/500000000) hp6 hs6 (by norm_num)
  have hS6 : (241271233/200000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1531445581/1250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (4607369997/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (2320966957/1000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6198223/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3122761/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (1214569/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1219479/524288) := imul_nn (1214569/524288) (1219479/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2377/1024) (2455/524288) (by norm_num) hx7
  have hc7 : (-1370847593/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1357134279/2000000000) := cos_encl2 _ (2377/1024) (isub (-1370847593/2000000000) (-1357134279/2000000000) (imul_py (-1363998413/2000000000) (-1363983459/2000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-342459/100000000) (342459/100000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (1820378513/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (459091501/625000000) := sin_encl2 _ (2377/1024) (iadd (1820378513/2500000000) (459091501/625000000) (imul_nn (457090559/625000000) (1828382281/2500000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-7983723/2500000000) (7983723/2500000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1275786579/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-2506917983/10000000000) := imul_px (-1275786579/5000000000) (-2506917983/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2690103523/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2734438009/10000000000) := imul_nn (2690103523/10000000000) (2734438009/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (2377997123/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1948929333/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (6431738377/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (25944107579/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5788841/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5836059/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (2595597/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2606323/1048576) := imul_nn (2595597/1048576) (2606323/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (635/256) (5363/1048576) (by norm_num) hx8
  have hc8 : (-7924430077/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-982689957/1250000000) := cos_encl2 _ (635/256) (isub (-7924430077/10000000000) (-982689957/1250000000) (imul_py (-1578605297/2000000000) (-493307703/625000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-3925449/1250000000) (3925449/1250000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (6099593767/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (3090206359/5000000000) := sin_encl2 _ (635/256) (iadd (6099593767/10000000000) (3090206359/5000000000) (imul_nn (383747693/625000000) (6140043397/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-40369321/10000000000) (40369321/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2756562321/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1356276491/5000000000) := imul_px (-2756562321/10000000000) (-1356276491/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (1052307441/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2149895029/10000000000) := imul_nn (1052307441/5000000000) (2149895029/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (6755426171/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (7032093683/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2783156839/1000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1755875163/625000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1362561/4194304) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5497229/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (2742883/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2753949/1048576) := imul_nn (2742883/1048576) (2753949/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (671/256) (5533/1048576) (by norm_num) hx9
  have hc9 : (-8701953383/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1729869873/2000000000) := cos_encl2 _ (671/256) (isub (-8701953383/10000000000) (-1729869873/2000000000) (imul_py (-1735142353/2000000000) (-8675590983/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-13120809/5000000000) (13120809/5000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (98545643/200000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (313681831/625000000) := sin_encl2 _ (671/256) (iadd (98545643/200000000) (313681831/625000000) (imul_nn (994612221/2000000000) (4973130341/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-9155791/2000000000) (9155791/2000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-356410671/1250000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1404913201/5000000000) := imul_px (-356410671/1250000000) (-1404913201/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (1600676177/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1644497737/10000000000) := imul_nn (1600676177/10000000000) (1644497737/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (3904140803/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (4222267281/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (29432244567/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (5947700069/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5164175/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2605419/8388608) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (2874687/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2886337/1048576) := imul_nn (2874687/1048576) (2886337/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (2813/1024) (5825/1048576) (by norm_num) hx10
  have hc10 : (-2313288713/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-368412321/400000000) := cos_encl2 _ (2813/1024) (isub (-2313288713/2500000000) (-368412321/400000000) (imul_py (-4615901331/5000000000) (-1846332043/2000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-2135219/1000000000) (2135219/1000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (3792329289/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (15579827/40000000) := sin_encl2 _ (2813/1024) (iadd (3792329289/10000000000) (15579827/40000000) (imul_nn (768722673/2000000000) (1921836337/5000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-12821019/2500000000) (12821019/2500000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-574787747/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-708753503/2500000000) := imul_px (-574787747/2000000000) (-708753503/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (1167312389/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (604867597/5000000000) := imul_nn (1167312389/10000000000) (604867597/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (257550517/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1387253269/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (7649889239/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (30948235539/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4918351/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4964641/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (1496839/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1502969/524288) := imul_nn (1496839/524288) (1502969/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5859/2048) (3065/524288) (by norm_num) hx11
  have hc11 : (-1203083667/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-9592108929/10000000000) := cos_encl2 _ (5859/2048) (isub (-1203083667/1250000000) (-9592108929/10000000000) (imul_py (-2402117807/2500000000) (-9608307037/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-4049527/2500000000) (4049527/2500000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (2714571923/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (706740493/2500000000) := sin_encl2 _ (5859/2048) (iadd (2714571923/10000000000) (706740493/2500000000) (imul_nn (2770743273/10000000000) (1385395311/5000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-1123427/200000000) (1123427/200000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2848090411/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2811989697/10000000000) := imul_px (-2848090411/10000000000) (-2811989697/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (397897289/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (836542327/10000000000) := imul_nn (397897289/5000000000) (836542327/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (-1817888343/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (-356184107/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (15697675767/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (15892388933/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4704163/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1187513/4194304) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (3102181/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (3114523/1048576) := imul_nn (3102181/1048576) (3114523/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (6071/2048) (6171/1048576) (by norm_num) hx12
  have hc12 : (-4926860867/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4916399531/5000000000) := cos_encl2 _ (6071/2048) (isub (-4926860867/5000000000) (-4916399531/5000000000) (imul_py (-9843345629/10000000000) (-9843175167/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-2075221/2000000000) (2075221/2000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (426286827/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (910518233/5000000000) := sin_encl2 _ (6071/2048) (iadd (426286827/2500000000) (910518233/5000000000) (imul_nn (88153831/500000000) (881553577/5000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-1810291/312500000) (1810291/312500000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-697459141/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-137850909/500000000) := imul_px (-697459141/2500000000) (-137850909/500000000) hp12 hc12 (by norm_num)
  have hi12 : (478106193/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (103116249/2000000000) := imul_nn (478106193/10000000000) (103116249/2000000000) hp12 hs12 (by norm_num)
  have hS12 : (-4607724907/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-261359663/625000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (31873457727/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (32300359111/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (282211/1048576) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2280425/8388608) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (1601119/524288) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1607585/524288) := imul_nn (1601119/524288) (1607585/524288) hT hL13 (by norm_num)
  have hd13 := dtrig _ (6267/2048) (3233/524288) (by norm_num) hx13
  have hc13 : (-9971801591/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1992313541/2000000000) := cos_encl2 _ (6267/2048) (isub (-9971801591/10000000000) (-1992313541/2000000000) (imul_py (-2491694849/2500000000) (-99665899/100000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-1004439/2000000000) (1004439/2000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (150592463/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (875897257/10000000000) := sin_encl2 _ (6267/2048) (iadd (150592463/2000000000) (875897257/10000000000) (imul_nn (814422043/10000000000) (814437529/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-3841233/625000000) (3841233/625000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-542162553/2000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2681030257/10000000000) := imul_px (-542162553/2000000000) (-2681030257/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (101325153/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (238110781/10000000000) := imul_nn (101325153/5000000000) (238110781/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-914817209/1250000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1372556973/2000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (32076108033/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (8134617473/2500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1086837/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4392401/16777216) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14 : (3294759/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3307993/1048576) := imul_nn (3294759/1048576) (3307993/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (403/128) (6617/1048576) (by norm_num) hx14
  have hc14 : (-10000197681/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1249891837/1250000000) := cos_encl2 _ (403/128) (isub (-10000197681/10000000000) (-1249891837/1250000000) (imul_py (-4999882871/5000000000) (-1999913327/2000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-431939/10000000000) (431939/10000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (-65775541/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-2671707/5000000000) := sin_encl2 _ (403/128) (iadd (-65775541/5000000000) (-2671707/5000000000) (imul_py (-6844793/1000000000) (-34223283/5000000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-3943947/625000000) (3943947/625000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-163632923/625000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-2590997113/10000000000) := imul_px (-163632923/625000000) (-2590997113/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-34441061/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-346149/2500000000) := imul_px (-34441061/10000000000) (-346149/2500000000) hp14 hs14 (by norm_num)
  have hS14 : (-248416611/250000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-4726890989/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (8010416743/2500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (2033567831/625000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4196543/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (530147/2097152) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15 : (1690289/524288) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1697103/524288) := imul_nn (1690289/524288) (1697103/524288) hT hL15 (by norm_num)
  have hd15 := dtrig _ (827/256) (3407/524288) (by norm_num) hx15
  have hc15 : (-622893691/625000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-995455301/1000000000) := cos_encl2 _ (827/256) (isub (-622893691/625000000) (-995455301/1000000000) (imul_py (-2490132797/2500000000) (-4980160439/5000000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-1441967/2500000000) (1441967/2500000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (-476159133/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-3291383/40000000) := sin_encl2 _ (827/256) (iadd (-476159133/5000000000) (-3291383/40000000) (imul_py (-887591379/10000000000) (-887572637/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_nx (-64726887/10000000000) (64726887/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-5038837/20000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-497993347/2000000000) := imul_px (-5038837/20000000) (-497993347/2000000000) hp15 hc15 (by norm_num)
  have hi15 : (-240740143/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-164657/8000000) := imul_px (-240740143/10000000000) (-164657/8000000) hp15 hs15 (by norm_num)
  have hS15 : (-622804147/500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-11943748713/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (31800926829/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (16165632023/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4060213/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (4104431/16777216) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16 : (865367/262144) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (868777/262144) := imul_nn (865367/262144) (868777/262144) hT hL16 (by norm_num)
  have hd16 := dtrig _ (3387/1024) (1705/262144) (by norm_num) hx16
  have hc16 : (-197464887/200000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-1970307631/2000000000) := cos_encl2 _ (3387/1024) (isub (-197464887/200000000) (-1970307631/2000000000) (imul_py (-2465623889/2500000000) (-9862286949/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_nx (-5374397/5000000000) (5374397/5000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-1716774889/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-397111857/2500000000) := sin_encl2 _ (3387/1024) (iadd (-1716774889/10000000000) (-397111857/2500000000) (imul_py (-1652628637/10000000000) (-20657421/125000000) pt42.2 hd16.1 (by norm_num)) (imul_nx (-16036563/2500000000) (16036563/2500000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-150963851/625000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-2384146647/10000000000) := imul_px (-150963851/625000000) (-2384146647/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (-20999861/500000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-96104069/2500000000) := imul_px (-20999861/500000000) (-96104069/2500000000) hp16 hs16 (by norm_num)
  have hS16 : (-3717876139/2500000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-44774673/31250000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (31380929609/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (3194684777/1000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (984047/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1989999/8388608) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17 : (1768523/524288) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (1775541/524288) := imul_nn (1768523/524288) (1775541/524288) hT hL17 (by norm_num)
  have hd17 := dtrig _ (3461/1024) (3509/524288) (by norm_num) hx17
  have hc17 : (-9733227871/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-9701414253/10000000000) := cos_encl2 _ (3461/1024) (isub (-9733227871/10000000000) (-9701414253/10000000000) (imul_py (-1943485977/2000000000) (-9717212239/10000000000) pt45.1 hd17.1 (by norm_num)) (imul_nx (-7898993/5000000000) (7898993/5000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-606363029/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-2295323939/10000000000) := sin_encl2 _ (3461/1024) (iadd (-606363029/2500000000) (-2295323939/10000000000) (imul_py (-1180207231/5000000000) (-2360361593/10000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-32518827/5000000000) (32518827/5000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-2308978287/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-2276098153/10000000000) := imul_px (-2308978287/10000000000) (-2276098153/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (-287690597/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-269258813/5000000000) := imul_px (-287690597/5000000000) (-269258813/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (-17180482843/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-16603993513/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (6161109683/2000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (981510317/312500000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (1911363/8388608) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (483267/2097152) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18 : (3608515/1048576) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (3622973/1048576) := imul_nn (3608515/1048576) (3622973/1048576) hT hL18 (by norm_num)
  have hd18 := dtrig _ (3531/1024) (7229/1048576) (by norm_num) hx18
  have hc18 : (-1910862821/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-2378116391/2500000000) := cos_encl2 _ (3531/1024) (isub (-1910862821/2000000000) (-2378116391/2500000000) (imul_py (-4766751557/5000000000) (-1906655311/2000000000) pt48.1 hd18.1 (by norm_num)) (imul_nx (-20810991/10000000000) (20810991/10000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-771096681/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-738216229/2500000000) := sin_encl2 _ (3531/1024) (iadd (-771096681/2500000000) (-738216229/2500000000) (imul_py (-3018661689/10000000000) (-3018589951/10000000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-13145007/2000000000) (13145007/2000000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-1100846461/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1083718223/5000000000) := imul_px (-1100846461/5000000000) (-1083718223/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (-355382519/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-336408421/5000000000) := imul_px (-355382519/5000000000) (-336408421/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (-3876435153/2000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-18771429959/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (30094783377/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (15367756651/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3718411/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3761431/16777216) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19 : (229751/65536) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (230665/65536) := imul_nn (229751/65536) (230665/65536) hT hL19 (by norm_num)
  have hd19 := dtrig _ (3597/1024) (457/65536) (by norm_num) hx19
  have hc19 : (-4672284243/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9293765741/10000000000) := cos_encl2 _ (3597/1024) (isub (-4672284243/5000000000) (-9293765741/10000000000) (imul_py (-1863856081/2000000000) (-4659526911/5000000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-25288081/10000000000) (25288081/10000000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-3691418337/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-3561358511/10000000000) := sin_encl2 _ (3597/1024) (iadd (-3691418337/10000000000) (-3561358511/10000000000) (imul_py (-362643251/1000000000) (-1813172169/5000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-64985827/10000000000) (64985827/10000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-419008131/2000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-2059819743/10000000000) := imul_px (-419008131/2000000000) (-2059819743/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-827611409/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-15786403/200000000) := imul_px (-827611409/10000000000) (-15786403/200000000) hp19 hs19 (by norm_num)
  have hS19 : (-1073860821/500000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-10415624851/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (228649781/78125000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (116977317/39062500) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3622081/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3664721/16777216) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20 : (3739877/1048576) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (3754779/1048576) := imul_nn (3739877/1048576) (3754779/1048576) hT hL20 (by norm_num)
  have hd20 := dtrig _ (7319/2048) (7451/1048576) (by norm_num) hx20
  have hc20 : (-9110484939/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-1131341927/1250000000) := cos_encl2 _ (7319/2048) (isub (-9110484939/10000000000) (-1131341927/1250000000) (imul_py (-4540362403/5000000000) (-9080495549/10000000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-29760133/10000000000) (29760133/10000000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-850531311/2000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-1030874673/2500000000) := sin_encl2 _ (7319/2048) (iadd (-850531311/2000000000) (-1030874673/2500000000) (imul_py (-1047032623/2500000000) (-837604951/2000000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-64526063/10000000000) (64526063/10000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-497510813/2500000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-78159563/400000000) := imul_px (-497510813/2500000000) (-78159563/400000000) hp20 hc20 (by norm_num)
  have hi20 : (-185785291/2000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-89023389/1000000000) := imul_px (-185785291/2000000000) (-89023389/1000000000) hp20 hs20 (by norm_num)
  have hS20 : (-2933407459/1250000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-22785238777/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (28338245513/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (14527979631/5000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3532769/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1787519/8388608) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21 : (950145/262144) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (953983/262144) := imul_nn (950145/262144) (953983/262144) hT hL21 (by norm_num)
  have hd21 := dtrig _ (3719/1024) (1919/262144) (by norm_num) hx21
  have hc21 : (-4428325399/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4393739777/5000000000) := cos_encl2 _ (3719/1024) (isub (-4428325399/5000000000) (-4393739777/5000000000) (imul_py (-1102772921/1250000000) (-1102743373/1250000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-3446743/1000000000) (3446743/1000000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-37288963/78125000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4643697211/10000000000) := sin_encl2 _ (3719/1024) (iadd (-37288963/78125000) (-4643697211/10000000000) (imul_py (-4708405317/10000000000) (-2354139579/5000000000) pt57.2 hd21.1 (by norm_num)) (imul_nx (-64581947/10000000000) (64581947/10000000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-1887253711/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-92518733/500000000) := imul_px (-1887253711/10000000000) (-92518733/500000000) hp21 hc21 (by norm_num)
  have hi21 : (-1017070463/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-977820727/10000000000) := imul_px (-1017070463/10000000000) (-977820727/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-25354513383/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-24635613437/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (546423501/200000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (5615627707/2000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3449663/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (1745787/8388608) := rpow_mid 22 (by norm_num) rp61 rp62 h1 h2
  have hx22 : (3859009/1048576) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (3874239/1048576) := imul_nn (3859009/1048576) (3874239/1048576) hT hL22 (by norm_num)
  have hd22 := dtrig _ (59/16) (7615/1048576) (by norm_num) hx22
  have hc22 : (-8584270587/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-8508635121/10000000000) := cos_encl2 _ (59/16) (isub (-8584270587/10000000000) (-8508635121/10000000000) (imul_py (-8546565541/10000000000) (-8546340167/10000000000) pt60.1 hd22.1 (by norm_num)) (imul_nx (-18852523/5000000000) (18852523/5000000000) pt60.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-5254004861/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-51297337/100000000) := sin_encl2 _ (59/16) (iadd (-5254004861/10000000000) (-51297337/100000000) (imul_py (-5191937737/10000000000) (-648975103/1250000000) pt60.2 hd22.1 (by norm_num)) (imul_nx (-15516781/2500000000) (15516781/2500000000) pt60.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-178650713/1000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-1749510989/10000000000) := imul_px (-178650713/1000000000) (-1749510989/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-218686423/2000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-263688751/2500000000) := imul_px (-218686423/2000000000) (-263688751/2500000000) hp22 hs22 (by norm_num)
  have hS22 : (-27141020513/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-13192562213/5000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (5245548587/2000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (27023383531/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (210755/1048576) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (3413641/16777216) := rpow_mid 23 (by norm_num) rp64 rp65 h1 h2
  have hx23 : (3914541/1048576) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (3930323/1048576) := imul_nn (3914541/1048576) (3930323/1048576) hT hL23 (by norm_num)
  have hd23 := dtrig _ (7661/2048) (7891/1048576) (by norm_num) hx23
  have hc23 : (-4150351601/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-4107796877/5000000000) := cos_encl2 _ (7661/2048) (isub (-4150351601/5000000000) (-4107796877/5000000000) (imul_py (-41291327/50000000) (-2064507889/2500000000) pt63.1 hd23.1 (by norm_num)) (imul_nx (-21218901/5000000000) (21218901/5000000000) pt63.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-1425347329/2500000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-5576935403/10000000000) := sin_encl2 _ (7661/2048) (iadd (-1425347329/2500000000) (-5576935403/10000000000) (imul_py (-5639242201/10000000000) (-2819541259/5000000000) pt63.2 hd23.1 (by norm_num)) (imul_nx (-12429423/2000000000) (12429423/2000000000) pt63.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-422233653/2500000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-103204099/625000000) := imul_px (-422233653/2500000000) (-103204099/625000000) hp23 hc23 (by norm_num)
  have hi23 : (-58002759/500000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-56045867/500000000) := imul_px (-58002759/500000000) (-56045867/500000000) hp23 hs23 (by norm_num)
  have hS23 : (-230639641/80000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-2803639001/1000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (5013537551/2000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (25902466191/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3299435/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (208791/1048576) := rpow_mid 24 (by norm_num) rp67 rp68 h1 h2
  have hx24 : (3967675/1048576) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (3983685/1048576) := imul_nn (3967675/1048576) (3983685/1048576) hT hL24 (by norm_num)
  have hd24 := dtrig _ (7765/2048) (8005/1048576) (by norm_num) hx24
  have hc24 : (-2001892641/2500000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (-24734211/31250000) := cos_encl2 _ (7765/2048) (isub (-2001892641/2500000000) (-24734211/31250000) (imul_py (-7961375041/10000000000) (-7961143043/10000000000) pt66.1 hd24.1 (by norm_num)) (imul_nx (-46195523/10000000000) (46195523/10000000000) pt66.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24 : (-1222387193/2000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (-5990202763/10000000000) := sin_encl2 _ (7765/2048) (iadd (-1222387193/2000000000) (-5990202763/10000000000) (imul_py (-6051157531/10000000000) (-6050981197/10000000000) pt66.2 hd24.1 (by norm_num)) (imul_nx (-30389217/5000000000) (30389217/5000000000) pt66.1 hd24.2 (by norm_num)) (by norm_num))
  have hr24 : (-797228177/5000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (-1556566647/10000000000) := imul_px (-797228177/5000000000) (-1556566647/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (-60850011/500000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (-589021583/5000000000) := imul_px (-60850011/500000000) (-589021583/5000000000) hp24 hs24 (by norm_num)
  have hS24 : (-30424411479/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (-29592956657/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (4770137507/2000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (988976921/400000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (3231227/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (3272117/16777216) := rpow_mid 25 (by norm_num) rp70 rp71 h1 h2
  have hx25 : (2009137/524288) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (2017231/524288) := imul_nn (2009137/524288) (2017231/524288) hT hL25 (by norm_num)
  have hd25 := dtrig _ (983/256) (4047/524288) (by norm_num) hx25
  have hc25 : (-7709301009/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (-1902456157/2500000000) := cos_encl2 _ (983/256) (isub (-7709301009/10000000000) (-1902456157/2500000000) (imul_py (-7659676917/10000000000) (-95743109/125000000) pt69.1 hd25.1 (by norm_num)) (imul_nx (-12406023/2500000000) (12406023/2500000000) pt69.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25 : (-6487916027/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (-1592368449/2500000000) := sin_encl2 _ (983/256) (iadd (-6487916027/10000000000) (-1592368449/2500000000) (imul_py (-257151627/400000000) (-1607149787/2500000000) pt69.2 hd25.1 (by norm_num)) (imul_nx (-7390669/1250000000) (7390669/1250000000) pt69.1 hd25.2 (by norm_num)) (by norm_num))
  have hr25 : (-187946371/1250000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (-146562283/1000000000) := imul_px (-187946371/1250000000) (-146562283/1000000000) hp25 hc25 (by norm_num)
  have hi25 : (-1265360137/10000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (-1226736051/10000000000) := imul_px (-1265360137/10000000000) (-1226736051/10000000000) hp25 hs25 (by norm_num)
  have hS25 : (-31927982447/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (-31058579487/10000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (11292663699/5000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (11748843487/5000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (3167023/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (400949/2097152) := rpow_mid 26 (by norm_num) rp73 rp74 h1 h2
  have hx26 : (4067419/1048576) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (4083621/1048576) := imul_nn (4067419/1048576) (4083621/1048576) hT hL26 (by norm_num)
  have hd26 := dtrig _ (995/256) (8101/1048576) (by norm_num) hx26
  have hc26 : (-7402409403/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-3648709691/5000000000) := cos_encl2 _ (995/256) (isub (-7402409403/10000000000) (-3648709691/5000000000) (imul_py (-1837506017/2500000000) (-7349804717/10000000000) pt72.1 hd26.1 (by norm_num)) (imul_nx (-10477067/2000000000) (10477067/2000000000) pt72.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26 : (-6837429167/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (-420228651/625000000) := sin_encl2 _ (995/256) (iadd (-6837429167/10000000000) (-420228651/625000000) (imul_py (-6780644971/10000000000) (-1695110653/2500000000) pt72.2 hd26.1 (by norm_num)) (imul_nx (-14196049/2500000000) (14196049/2500000000) pt72.1 hd26.2 (by norm_num)) (by norm_num))
  have hr26 : (-1415247273/10000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-1377528609/10000000000) := imul_px (-1415247273/10000000000) (-1377528609/10000000000) hp26 hc26 (by norm_num)
  have hi26 : (-1307230181/10000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (-317305041/2500000000) := imul_px (-1307230181/10000000000) (-317305041/2500000000) hp26 hs26 (by norm_num)
  have hS26 : (-833580743/250000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (-506814189/156250000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (21278097217/10000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (2222846681/1000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (1553223/8388608) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (196669/1048576) := rpow_mid 27 (by norm_num) rp76 rp77 h1 h2
  have hx27 : (4114325/1048576) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (4130923/1048576) := imul_nn (4114325/1048576) (4130923/1048576) hT hL27 (by norm_num)
  have hd27 := dtrig _ (2013/512) (8299/1048576) (by norm_num) hx27
  have hc27 : (-7094336271/10000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-3490834029/5000000000) := cos_encl2 _ (2013/512) (isub (-7094336271/10000000000) (-3490834029/5000000000) (imul_py (-3519056191/5000000000) (-7037891947/10000000000) pt75.1 hd27.1 (by norm_num)) (imul_nx (-56223889/10000000000) (56223889/10000000000) pt75.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27 : (-3579786903/5000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (-7047944421/10000000000) := sin_encl2 _ (2013/512) (iadd (-3579786903/5000000000) (-7047944421/10000000000) (imul_py (-7103870361/10000000000) (-3551823933/5000000000) pt75.2 hd27.1 (by norm_num)) (imul_nx (-11140689/2000000000) (11140689/2000000000) pt75.1 hd27.2 (by norm_num)) (by norm_num))
  have hr27 : (-665300379/5000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-258543191/2000000000) := imul_px (-665300379/5000000000) (-258543191/2000000000) hp27 hc27 (by norm_num)
  have hi27 : (-1342836591/10000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (-652493797/5000000000) := imul_px (-1342836591/10000000000) (-652493797/5000000000) hp27 hs27 (by norm_num)
  have hS27 : (-17336915239/5000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (-33728824051/10000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (9967630313/5000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (1307717451/625000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (1524585/8388608) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (772281/4194304) := rpow_mid 28 (by norm_num) rp79 rp80 h1 h2
  have hx28 : (2079939/524288) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (2088253/524288) := imul_nn (2079939/524288) (2088253/524288) hT hL28 (by norm_num)
  have hd28 := dtrig _ (8141/2048) (4157/524288) (by norm_num) hx28
  have hc28 : (-3390774169/5000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-6663943711/10000000000) := cos_encl2 _ (8141/2048) (isub (-3390774169/5000000000) (-6663943711/10000000000) (imul_py (-3361425843/5000000000) (-6722640363/10000000000) pt78.1 hd28.1 (by norm_num)) (imul_nx (-14674163/2500000000) (14674163/2500000000) pt78.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28 : (-372811361/500000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (-3674692789/5000000000) := sin_encl2 _ (8141/2048) (iadd (-372811361/500000000) (-3674692789/5000000000) (imul_py (-7402922749/10000000000) (-7402690049/10000000000) pt78.2 hd28.1 (by norm_num)) (imul_nx (-53304471/10000000000) (53304471/10000000000) pt78.1 hd28.2 (by norm_num)) (by norm_num))
  have hr28 : (-124866031/1000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-242227283/2000000000) := imul_px (-124866031/1000000000) (-242227283/2000000000) hp28 hc28 (by norm_num)
  have hi28 : (-171610791/1250000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (-667855919/5000000000) := imul_px (-171610791/1250000000) (-667855919/5000000000) hp28 hs28 (by norm_num)
  have hS28 : (-8980622697/2500000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (-17469980233/5000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (9281187149/5000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (9793883689/5000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (2994905/16777216) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (758641/4194304) := rpow_mid 29 (by norm_num) rp82 rp83 h1 h2
  have hx29 : (131373/32768) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (131891/32768) := imul_nn (131373/32768) (131891/32768) hT hL29 (by norm_num)
  have hd29 := dtrig _ (8227/2048) (259/32768) (by norm_num) hx29
  have hc29 : (-1293368773/2000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-3172629651/5000000000) := cos_encl2 _ (8227/2048) (isub (-1293368773/2000000000) (-3172629651/5000000000) (imul_py (-6406151639/10000000000) (-800743941/1250000000) pt81.1 hd29.1 (by norm_num)) (imul_nx (-30346113/5000000000) (30346113/5000000000) pt81.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29 : (-966156951/1250000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (-7627746627/10000000000) := sin_encl2 _ (8227/2048) (iadd (-966156951/1250000000) (-7627746627/10000000000) (imul_py (-7678621047/10000000000) (-1919595297/2500000000) pt81.2 hd29.1 (by norm_num)) (imul_nx (-50634561/10000000000) (50634561/10000000000) pt81.1 hd29.2 (by norm_num)) (by norm_num))
  have hr29 : (-73105289/625000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-226538763/2000000000) := imul_px (-73105289/625000000) (-226538763/2000000000) hp29 hc29 (by norm_num)
  have hi29 : (-87376389/625000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (-1361630947/10000000000) := imul_px (-87376389/625000000) (-1361630947/10000000000) hp29 hs29 (by norm_num)
  have hS29 : (-9273043853/2500000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (-36072654281/10000000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (8582176037/5000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (18226136431/10000000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (2943397/16777216) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (2982769/16777216) := rpow_mid 30 (by norm_num) rp85 rp86 h1 h2
  have hx30 : (4246261/1048576) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (4263179/1048576) := imul_nn (4246261/1048576) (4263179/1048576) hT hL30 (by norm_num)
  have hd30 := dtrig _ (4155/1024) (8459/1048576) (by norm_num) hx30
  have hc30 : (-769221239/1250000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-1205119379/2000000000) := cos_encl2 _ (4155/1024) (isub (-769221239/1250000000) (-1205119379/2000000000) (imul_py (-6089782483/10000000000) (-1522396081/2500000000) pt84.1 hd30.1 (by norm_num)) (imul_nx (-63987429/10000000000) (63987429/10000000000) pt84.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30 : (-3990498147/5000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-7882484047/10000000000) := sin_encl2 _ (4155/1024) (iadd (-3990498147/5000000000) (-7882484047/10000000000) (imul_py (-396593461/500000000) (-7931611121/10000000000) pt84.2 hd30.1 (by norm_num)) (imul_nx (-24563537/5000000000) (24563537/5000000000) pt84.1 hd30.2 (by norm_num)) (by norm_num))
  have hr30 : (-218811919/2000000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-528565759/5000000000) := imul_px (-218811919/2000000000) (-528565759/5000000000) hp30 hc30 (by norm_num)
  have hi30 : (-354729121/2500000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-691452023/5000000000) := imul_px (-354729121/2500000000) (-691452023/5000000000) hp30 hs30 (by norm_num)
  have hS30 : (-38186235007/10000000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-37129785799/10000000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (1574543559/1000000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (3368646477/2000000000) := SI_step 29 hI29 hi30 (by norm_num)
  have hL31 := logb31
  have hp31 : (1447211/8388608) ≤ (((31:ℕ)):ℝ)^(-σ) ∧ (((31:ℕ)):ℝ)^(-σ) ≤ (1466757/8388608) := rpow_mid 31 (by norm_num) rp88 rp89 h1 h2
  have hx31 : (2143599/524288) ≤ t * Real.log (((31:ℕ)):ℝ) ∧ t * Real.log (((31:ℕ)):ℝ) ≤ (2152081/524288) := imul_nn (2143599/524288) (2152081/524288) hT hL31 (by norm_num)
  have hd31 := dtrig _ (4195/1024) (4241/524288) (by norm_num) hx31
  have hc31 : (-5841413307/10000000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ≤ (-1141830383/2000000000) := cos_encl2 _ (4195/1024) (isub (-5841413307/10000000000) (-1141830383/2000000000) (imul_py (-5775377087/10000000000) (-1155037627/2000000000) pt87.1 hd31.1 (by norm_num)) (imul_nx (-3301811/500000000) (3301811/500000000) pt87.2 hd31.2 (by norm_num)) (by norm_num))
  have hs31 : (-4105178747/5000000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ≤ (-8116655599/10000000000) := sin_encl2 _ (4195/1024) (iadd (-4105178747/5000000000) (-8116655599/10000000000) (imul_py (-816364009/1000000000) (-8163373003/10000000000) pt87.2 hd31.1 (by norm_num)) (imul_nx (-11679351/2500000000) (11679351/2500000000) pt87.1 hd31.2 (by norm_num)) (by norm_num))
  have hr31 : (-1021377309/10000000000) ≤ rr 31 σ t ∧ rr 31 σ t ≤ (-984948569/10000000000) := imul_px (-1021377309/10000000000) (-984948569/10000000000) hp31 hc31 (by norm_num)
  have hi31 : (-1435589711/10000000000) ≤ ii 31 σ t ∧ ii 31 σ t ≤ (-1400293501/10000000000) := imul_px (-1435589711/10000000000) (-1400293501/10000000000) hp31 hs31 (by norm_num)
  have hS31 : (-9801903079/2500000000) ≤ SR 31 σ t ∧ SR 31 σ t ≤ (-1191085449/312500000) := SR_step 30 hS30 hr31 (by norm_num)
  have hI31 : (14309845879/10000000000) ≤ SI 31 σ t ∧ SI 31 σ t ≤ (3860734721/2500000000) := SI_step 30 hI30 hi31 (by norm_num)
  have hL32 := logb32
  have hp32 : (2847777/16777216) ≤ (((32:ℕ)):ℝ)^(-σ) ∧ (((32:ℕ)):ℝ)^(-σ) ≤ (1443299/8388608) := rpow_mid 32 (by norm_num) rp91 rp92 h1 h2
  have hx32 : (4326337/1048576) ≤ t * Real.log (((32:ℕ)):ℝ) ∧ t * Real.log (((32:ℕ)):ℝ) ≤ (4343871/1048576) := imul_nn (4326337/1048576) (4343871/1048576) hT hL32 (by norm_num)
  have hd32 := dtrig _ (8467/2048) (8767/1048576) (by norm_num) hx32
  have hc32 : (-5534456047/10000000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ≤ (-1078844253/2000000000) := cos_encl2 _ (8467/2048) (isub (-5534456047/10000000000) (-1078844253/2000000000) (imul_py (-5464434153/10000000000) (-5464243159/10000000000) pt90.1 hd32.1 (by norm_num)) (imul_nx (-35010947/5000000000) (35010947/5000000000) pt90.2 hd32.2 (by norm_num)) (by norm_num))
  have hs32 : (-8420647647/10000000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ≤ (-2082245039/2500000000) := sin_encl2 _ (8467/2048) (iadd (-8420647647/10000000000) (-2082245039/2500000000) (imul_py (-8374960263/10000000000) (-418733377/500000000) pt90.2 hd32.1 (by norm_num)) (imul_nx (-5710923/1250000000) (5710923/1250000000) pt90.1 hd32.2 (by norm_num)) (by norm_num))
  have hr32 : (-95222889/1000000000) ≤ rr 32 σ t ∧ rr 32 σ t ≤ (-91561909/1000000000) := imul_px (-95222889/1000000000) (-91561909/1000000000) hp32 hc32 (by norm_num)
  have hi32 : (-1448811571/10000000000) ≤ ii 32 σ t ∧ ii 32 σ t ≤ (-56550689/400000000) := imul_px (-1448811571/10000000000) (-56550689/400000000) hp32 hs32 (by norm_num)
  have hS32 : (-20079920603/5000000000) ≤ SR 32 σ t ∧ SR 32 σ t ≤ (-19515176729/5000000000) := SR_step 31 hS31 hr32 (by norm_num)
  have hI32 : (3215258577/2500000000) ≤ SI 32 σ t ∧ SI 32 σ t ≤ (14029171659/10000000000) := SI_step 31 hI31 hi32 (by norm_num)
  have hL33 := logb33
  have hp33 : (1401643/8388608) ≤ (((33:ℕ)):ℝ)^(-σ) ∧ (((33:ℕ)):ℝ)^(-σ) ≤ (1420921/8388608) := rpow_mid 33 (by norm_num) rp94 rp95 h1 h2
  have hx33 : (1091313/262144) ≤ t * Real.log (((33:ℕ)):ℝ) ∧ t * Real.log (((33:ℕ)):ℝ) ≤ (1095695/262144) := imul_nn (1091313/262144) (1095695/262144) hT hL33 (by norm_num)
  have hd33 := dtrig _ (8543/2048) (2191/262144) (by norm_num) hx33
  have hc33 : (-261079901/500000000) ≤ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ≤ (-634766217/1250000000) := cos_encl2 _ (8543/2048) (isub (-261079901/500000000) (-634766217/1250000000) (imul_py (-2574976909/5000000000) (-2574886969/5000000000) pt93.1 hd33.1 (by norm_num)) (imul_nx (-35822101/5000000000) (35822101/5000000000) pt93.2 hd33.2 (by norm_num)) (by norm_num))
  have hs33 : (-4307486421/5000000000) ≤ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ≤ (-8528586793/10000000000) := sin_encl2 _ (8543/2048) (iadd (-4307486421/5000000000) (-8528586793/10000000000) (imul_py (-8571929519/10000000000) (-2142907529/2500000000) pt93.2 hd33.1 (by norm_num)) (imul_nx (-43043323/10000000000) (43043323/10000000000) pt93.1 hd33.2 (by norm_num)) (by norm_num))
  have hr33 : (-176894147/2000000000) ≤ rr 33 σ t ∧ rr 33 σ t ≤ (-42424947/500000000) := imul_px (-176894147/2000000000) (-42424947/500000000) hp33 hc33 (by norm_num)
  have hi33 : (-729632129/5000000000) ≤ ii 33 σ t ∧ ii 33 σ t ≤ (-1425031897/10000000000) := imul_px (-729632129/5000000000) (-1425031897/10000000000) hp33 hs33 (by norm_num)
  have hS33 : (-41044311941/10000000000) ≤ SR 33 σ t ∧ SR 33 σ t ≤ (-19939426199/5000000000) := SR_step 32 hS32 hr33 (by norm_num)
  have hI33 : (228035401/200000000) ≤ SI 33 σ t ∧ SI 33 σ t ≤ (6302069881/5000000000) := SI_step 32 hI32 hi33 (by norm_num)
  have hL34 := logb34
  have hp34 : (690197/4194304) ≤ (((34:ℕ)):ℝ)^(-σ) ∧ (((34:ℕ)):ℝ)^(-σ) ≤ (2799085/16777216) := rpow_mid 34 (by norm_num) rp97 rp98 h1 h2
  have hx34 : (2201261/524288) ≤ t * Real.log (((34:ℕ)):ℝ) ∧ t * Real.log (((34:ℕ)):ℝ) ≤ (2210131/524288) := imul_nn (2201261/524288) (2210131/524288) hT hL34 (by norm_num)
  have hd34 := dtrig _ (1077/256) (4435/524288) (by norm_num) hx34
  have hc34 : (-4915222021/10000000000) ≤ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ≤ (-2383507243/5000000000) := cos_encl2 _ (1077/256) (isub (-4915222021/10000000000) (-2383507243/5000000000) (imul_py (-4841204859/10000000000) (-151282239/312500000) pt96.1 hd34.1 (by norm_num)) (imul_nx (-37008581/5000000000) (37008581/5000000000) pt96.2 hd34.2 (by norm_num)) (by norm_num))
  have hs34 : (-8790965653/10000000000) ≤ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ≤ (-1741749641/2000000000) := sin_encl2 _ (1077/256) (iadd (-8790965653/10000000000) (-1741749641/2000000000) (imul_py (-8750013459/10000000000) (-8749700399/10000000000) pt96.2 hd34.1 (by norm_num)) (imul_nx (-20476097/5000000000) (20476097/5000000000) pt96.1 hd34.2 (by norm_num)) (by norm_num))
  have hr34 : (-205012027/2500000000) ≤ rr 34 σ t ∧ rr 34 σ t ≤ (-31377593/400000000) := imul_px (-205012027/2500000000) (-31377593/400000000) hp34 hc34 (by norm_num)
  have hi34 : (-293334247/2000000000) ≤ ii 34 σ t ∧ ii 34 σ t ≤ (-1433074923/10000000000) := imul_px (-293334247/2000000000) (-1433074923/10000000000) hp34 hs34 (by norm_num)
  have hS34 : (-41864360049/10000000000) ≤ SR 34 σ t ∧ SR 34 σ t ≤ (-40663292223/10000000000) := SR_step 33 hS33 hr34 (by norm_num)
  have hI34 : (1987019763/2000000000) ≤ SI 34 σ t ∧ SI 34 σ t ≤ (11171064839/10000000000) := SI_step 33 hI33 hi34 (by norm_num)
  have hL35 := logb35
  have hp35 : (1360069/8388608) ≤ (((35:ℕ)):ℝ)^(-σ) ∧ (((35:ℕ)):ℝ)^(-σ) ≤ (344773/2097152) := rpow_mid 35 (by norm_num) rp100 rp101 h1 h2
  have hx35 : (1109569/262144) ≤ t * Real.log (((35:ℕ)):ℝ) ∧ t * Real.log (((35:ℕ)):ℝ) ≤ (1114047/262144) := imul_nn (1109569/262144) (1114047/262144) hT hL35 (by norm_num)
  have hd35 := dtrig _ (4343/1024) (2239/262144) (by norm_num) hx35
  have hc35 : (-1153866737/2500000000) ≤ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ≤ (-278943313/625000000) := cos_encl2 _ (4343/1024) (isub (-1153866737/2500000000) (-278943313/625000000) (imul_py (-2269681383/5000000000) (-453919719/1000000000) pt99.1 hd35.1 (by norm_num)) (imul_nx (-38052091/5000000000) (38052091/5000000000) pt99.2 hd35.2 (by norm_num)) (by norm_num))
  have hs35 : (-8949112687/10000000000) ≤ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ≤ (-8871245311/10000000000) := sin_encl2 _ (4343/1024) (iadd (-8949112687/10000000000) (-8871245311/10000000000) (imul_py (-8910341503/10000000000) (-1782003299/2000000000) pt99.2 hd35.1 (by norm_num)) (imul_nx (-2423199/625000000) (2423199/625000000) pt99.1 hd35.2 (by norm_num)) (by norm_num))
  have hr35 : (-94848179/1250000000) ≤ rr 35 σ t ∧ rr 35 σ t ≤ (-72361403/1000000000) := imul_px (-94848179/1250000000) (-72361403/1000000000) hp35 hc35 (by norm_num)
  have hi35 : (-294247859/2000000000) ≤ ii 35 σ t ∧ ii 35 σ t ≤ (-1438320367/10000000000) := imul_px (-294247859/2000000000) (-1438320367/10000000000) hp35 hs35 (by norm_num)
  have hS35 : (-42623145481/10000000000) ≤ SR 35 σ t ∧ SR 35 σ t ≤ (-41386906253/10000000000) := SR_step 34 hS34 hr35 (by norm_num)
  have hI35 : (26449561/31250000) ≤ SI 35 σ t ∧ SI 35 σ t ≤ (1216593059/1250000000) := SI_step 34 hI34 hi35 (by norm_num)
  have hL36 := logb36
  have hp36 : (2681207/16777216) ≤ (((36:ℕ)):ℝ)^(-σ) ∧ (((36:ℕ)):ℝ)^(-σ) ≤ (84969/524288) := rpow_mid 36 (by norm_num) rp103 rp104 h1 h2
  have hx36 : (4473623/1048576) ≤ t * Real.log (((36:ℕ)):ℝ) ∧ t * Real.log (((36:ℕ)):ℝ) ≤ (4491497/1048576) := imul_nn (4473623/1048576) (4491497/1048576) hT hL36 (by norm_num)
  have hd36 := dtrig _ (8755/2048) (8937/1048576) (by norm_num) hx36
  have hc36 : (-2156922197/5000000000) ≤ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ≤ (-4159284777/10000000000) := cos_encl2 _ (8755/2048) (isub (-2156922197/5000000000) (-4159284777/10000000000) (imul_py (-169465661/400000000) (-2118243823/5000000000) pt102.1 hd36.1 (by norm_num)) (imul_nx (-77202869/10000000000) (77202869/10000000000) pt102.2 hd36.2 (by norm_num)) (by norm_num))
  have hs36 : (-4547151147/5000000000) ≤ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ≤ (-9021755607/10000000000) := sin_encl2 _ (8755/2048) (iadd (-4547151147/5000000000) (-9021755607/10000000000) (imul_py (-9058193451/10000000000) (-181157289/200000000) pt102.2 hd36.1 (by norm_num)) (imul_nx (-36108843/10000000000) (36108843/10000000000) pt102.1 hd36.2 (by norm_num)) (by norm_num))
  have hr36 : (-5593003/80000000) ≤ rr 36 σ t ∧ rr 36 σ t ≤ (-166176311/2500000000) := imul_px (-5593003/80000000) (-166176311/2500000000) hp36 hc36 (by norm_num)
  have hi36 : (-1473872703/10000000000) ≤ ii 36 σ t ∧ ii 36 σ t ≤ (-360447083/2500000000) := imul_px (-1473872703/10000000000) (-360447083/2500000000) hp36 hs36 (by norm_num)
  have hS36 : (-5415283857/1250000000) ≤ SR 36 σ t ∧ SR 36 σ t ≤ (-42051611497/10000000000) := SR_step 35 hS35 hr36 (by norm_num)
  have hI36 : (6989986817/10000000000) ≤ SI 36 σ t ∧ SI 36 σ t ≤ (414547807/500000000) := SI_step 35 hI35 hi36 (by norm_num)
  have hL37 := logb37
  have hp37 : (2643877/16777216) ≤ (((37:ℕ)):ℝ)^(-σ) ∧ (((37:ℕ)):ℝ)^(-σ) ≤ (2681439/16777216) := rpow_mid 37 (by norm_num) rp106 rp107 h1 h2
  have hx37 : (2253945/524288) ≤ t * Real.log (((37:ℕ)):ℝ) ∧ t * Real.log (((37:ℕ)):ℝ) ≤ (2262919/524288) := imul_nn (2253945/524288) (2262919/524288) hT hL37 (by norm_num)
  have hd37 := dtrig _ (4411/1024) (4487/524288) (by norm_num) hx37
  have hc37 : (-2008378517/5000000000) ≤ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ≤ (-1929639417/5000000000) := cos_encl2 _ (4411/1024) (isub (-2008378517/5000000000) (-1929639417/5000000000) (imul_py (-787618009/2000000000) (-3937945823/10000000000) pt105.1 hd37.1 (by norm_num)) (imul_nx (-78666989/10000000000) (78666989/10000000000) pt105.2 hd37.2 (by norm_num)) (by norm_num))
  have hs37 : (-9225626163/10000000000) ≤ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ≤ (-9157883033/10000000000) := sin_encl2 _ (4411/1024) (iadd (-9225626163/10000000000) (-9157883033/10000000000) (imul_py (-287247591/312500000) (-2297896571/2500000000) pt105.2 hd37.1 (by norm_num)) (imul_nx (-33703251/10000000000) (33703251/10000000000) pt105.1 hd37.2 (by norm_num)) (by norm_num))
  have hr37 : (-64198309/1000000000) ≤ rr 37 σ t ∧ rr 37 σ t ≤ (-304086761/5000000000) := imul_px (-64198309/1000000000) (-304086761/5000000000) hp37 hc37 (by norm_num)
  have hi37 : (-1474496949/10000000000) ≤ ii 37 σ t ∧ ii 37 σ t ≤ (-1443166513/10000000000) := imul_px (-1474496949/10000000000) (-1443166513/10000000000) hp37 hs37 (by norm_num)
  have hS37 : (-21982126973/5000000000) ≤ SR 37 σ t ∧ SR 37 σ t ≤ (-42659785019/10000000000) := SR_step 36 hS36 hr37 (by norm_num)
  have hI37 : (1378872467/2500000000) ≤ SI 37 σ t ∧ SI 37 σ t ≤ (6847789627/10000000000) := SI_step 36 hI36 hi37 (by norm_num)
  have hL38 := logb38
  have hp38 : (1304021/8388608) ≤ (((38:ℕ)):ℝ)^(-σ) ∧ (((38:ℕ)):ℝ)^(-σ) ≤ (1322685/8388608) := rpow_mid 38 (by norm_num) rp109 rp110 h1 h2
  have hx38 : (141907/32768) ≤ t * Real.log (((38:ℕ)):ℝ) ∧ t * Real.log (((38:ℕ)):ℝ) ≤ (142477/32768) := imul_nn (141907/32768) (142477/32768) hT hL38 (by norm_num)
  have hd38 := dtrig _ (8887/2048) (285/32768) (by norm_num) hx38
  have hc38 : (-1862706689/5000000000) ≤ Real.cos (t * Real.log (((38:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((38:ℕ)):ℝ)) ≤ (-356328857/1000000000) := cos_encl2 _ (8887/2048) (isub (-1862706689/5000000000) (-356328857/1000000000) (imul_py (-3644419897/10000000000) (-3644282051/10000000000) pt108.1 hd38.1 (by norm_num)) (imul_nx (-80993481/10000000000) (80993481/10000000000) pt108.2 hd38.2 (by norm_num)) (by norm_num))
  have hs38 : (-2335989577/2500000000) ≤ Real.sin (t * Real.log (((38:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((38:ℕ)):ℝ)) ≤ (-928021133/1000000000) := sin_encl2 _ (8887/2048) (iadd (-2335989577/2500000000) (-928021133/1000000000) (imul_py (-931226093/1000000000) (-2327977177/2500000000) pt108.2 hd38.1 (by norm_num)) (imul_nx (-15848689/5000000000) (15848689/5000000000) pt108.1 hd38.2 (by norm_num)) (by norm_num))
  have hr38 : (-73426193/1250000000) ≤ rr 38 σ t ∧ rr 38 σ t ≤ (-553918257/10000000000) := imul_px (-73426193/1250000000) (-553918257/10000000000) hp38 hc38 (by norm_num)
  have hi38 : (-73666057/500000000) ≤ ii 38 σ t ∧ ii 38 σ t ≤ (-1442622001/10000000000) := imul_px (-73666057/500000000) (-1442622001/10000000000) hp38 hs38 (by norm_num)
  have hS38 : (-4455166349/1000000000) ≤ SR 38 σ t ∧ SR 38 σ t ≤ (-10803425819/2500000000) := SR_step 37 hS37 hr38 (by norm_num)
  have hI38 : (505271091/1250000000) ≤ SI 38 σ t ∧ SI 38 σ t ≤ (2702583813/5000000000) := SI_step 37 hI37 hi38 (by norm_num)
  have hL39 := logb39
  have hp39 : (2573605/16777216) ≤ (((39:ℕ)):ℝ)^(-σ) ∧ (((39:ℕ)):ℝ)^(-σ) ≤ (2610705/16777216) := rpow_mid 39 (by norm_num) rp112 rp113 h1 h2
  have hx39 : (4573813/1048576) ≤ t * Real.log (((39:ℕ)):ℝ) ∧ t * Real.log (((39:ℕ)):ℝ) ≤ (4592011/1048576) := imul_nn (4573813/1048576) (4592011/1048576) hT hL39 (by norm_num)
  have hd39 := dtrig _ (8951/2048) (9099/1048576) (by norm_num) hx39
  have hc39 : (-3433435379/10000000000) ≤ Real.cos (t * Real.log (((39:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((39:ℕ)):ℝ)) ≤ (-3269797927/10000000000) := cos_encl2 _ (8951/2048) (isub (-3433435379/10000000000) (-3269797927/10000000000) (imul_py (-837919937/2500000000) (-1675776779/5000000000) pt111.1 hd39.1 (by norm_num)) (imul_nx (-81755631/10000000000) (81755631/10000000000) pt111.2 hd39.2 (by norm_num)) (by norm_num))
  have hs39 : (-9450668027/10000000000) ≤ Real.sin (t * Real.log (((39:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((39:ℕ)):ℝ)) ≤ (-9392145023/10000000000) := sin_encl2 _ (8951/2048) (iadd (-9450668027/10000000000) (-9392145023/10000000000) (imul_py (-2355395971/2500000000) (-4710614583/5000000000) pt111.2 hd39.1 (by norm_num)) (imul_nx (-29084143/10000000000) (29084143/10000000000) pt111.1 hd39.2 (by norm_num)) (by norm_num))
  have hr39 : (-4274219/80000000) ≤ rr 39 σ t ∧ rr 39 σ t ≤ (-125395779/2500000000) := imul_px (-4274219/80000000) (-125395779/2500000000) hp39 hc39 (by norm_num)
  have hi39 : (-735309907/5000000000) ≤ ii 39 σ t ∧ ii 39 σ t ≤ (-720371943/5000000000) := imul_px (-735309907/5000000000) (-720371943/5000000000) hp39 hs39 (by norm_num)
  have hS39 : (-9017188173/2000000000) ≤ SR 39 σ t ∧ SR 39 σ t ≤ (-5464410799/1250000000) := SR_step 38 hS38 hr39 (by norm_num)
  have hI39 : (1285774457/5000000000) ≤ SI 39 σ t ∧ SI 39 σ t ≤ (198221187/500000000) := SI_step 38 hI38 hi39 (by norm_num)
  have hL40 := logb40
  have hp40 : (2540477/16777216) ≤ (((40:ℕ)):ℝ)^(-σ) ∧ (((40:ℕ)):ℝ)^(-σ) ≤ (2577355/16777216) := rpow_mid 40 (by norm_num) rp115 rp116 h1 h2
  have hx40 : (4605421/1048576) ≤ t * Real.log (((40:ℕ)):ℝ) ∧ t * Real.log (((40:ℕ)):ℝ) ≤ (4623891/1048576) := imul_nn (4605421/1048576) (4623891/1048576) hT hL40 (by norm_num)
  have hd40 := dtrig _ (9013/2048) (9235/1048576) (by norm_num) hx40
  have hc40 : (-3148796911/10000000000) ≤ Real.cos (t * Real.log (((40:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((40:ℕ)):ℝ)) ≤ (-1490505933/5000000000) := cos_encl2 _ (9013/2048) (isub (-3148796911/10000000000) (-1490505933/5000000000) (imul_py (-191560239/625000000) (-3064844953/10000000000) pt114.1 hd40.1 (by norm_num)) (imul_nx (-83833087/10000000000) (83833087/10000000000) pt114.2 hd40.2 (by norm_num)) (by norm_num))
  have hs40 : (-9545711927/10000000000) ≤ Real.sin (t * Real.log (((40:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((40:ℕ)):ℝ)) ≤ (-9491355367/10000000000) := sin_encl2 _ (9013/2048) (iadd (-9545711927/10000000000) (-9491355367/10000000000) (imul_py (-9518718231/10000000000) (-9518349063/10000000000) pt114.2 hd40.1 (by norm_num)) (imul_nx (-843553/312500000) (843553/312500000) pt114.1 hd40.2 (by norm_num)) (by norm_num))
  have hr40 : (-120931379/2500000000) ≤ rr 40 σ t ∧ rr 40 σ t ≤ (-451397423/10000000000) := imul_px (-120931379/2500000000) (-451397423/10000000000) hp40 hc40 (by norm_num)
  have hi40 : (-1466434501/10000000000) ≤ ii 40 σ t ∧ ii 40 σ t ≤ (-1437221169/10000000000) := imul_px (-1466434501/10000000000) (-1437221169/10000000000) hp40 hs40 (by norm_num)
  have hS40 : (-45569666381/10000000000) ≤ SR 40 σ t ∧ SR 40 σ t ≤ (-8833336763/2000000000) := SR_step 39 hS39 hr40 (by norm_num)
  have hI40 : (1105114413/10000000000) ≤ SI 40 σ t ∧ SI 40 σ t ≤ (2527202571/10000000000) := SI_step 39 hI39 hi40 (by norm_num)
  have hL41 := logb41
  have hp41 : (2508579/16777216) ≤ (((41:ℕ)):ℝ)^(-σ) ∧ (((41:ℕ)):ℝ)^(-σ) ≤ (2545239/16777216) := rpow_mid 41 (by norm_num) rp118 rp119 h1 h2
  have hx41 : (4636249/1048576) ≤ t * Real.log (((41:ℕ)):ℝ) ∧ t * Real.log (((41:ℕ)):ℝ) ≤ (4654503/1048576) := imul_nn (4636249/1048576) (4654503/1048576) hT hL41 (by norm_num)
  have hd41 := dtrig _ (9073/2048) (9127/1048576) (by norm_num) hx41
  have hc41 : (-2868418377/10000000000) ≤ Real.cos (t * Real.log (((41:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((41:ℕ)):ℝ)) ≤ (-2701115671/10000000000) := cos_encl2 _ (9073/2048) (isub (-2868418377/10000000000) (-2701115671/10000000000) (imul_py (-2784819771/10000000000) (-2784714277/10000000000) pt117.1 hd41.1 (by norm_num)) (imul_nx (-41799303/5000000000) (41799303/5000000000) pt117.2 hd41.2 (by norm_num)) (by norm_num))
  have hs41 : (-4814327069/5000000000) ≤ Real.sin (t * Real.log (((41:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((41:ℕ)):ℝ)) ≤ (-2394952783/2500000000) := sin_encl2 _ (9073/2048) (iadd (-4814327069/5000000000) (-2394952783/2500000000) (imul_py (-192088291/200000000) (-60025317/62500000) pt117.2 hd41.1 (by norm_num)) (imul_nx (-6059897/2500000000) (6059897/2500000000) pt117.1 hd41.2 (by norm_num)) (by norm_num))
  have hr41 : (-217581103/5000000000) ≤ rr 41 σ t ∧ rr 41 σ t ≤ (-40387881/1000000000) := imul_px (-217581103/5000000000) (-40387881/1000000000) hp41 hc41 (by norm_num)
  have hi41 : (-730372251/5000000000) ≤ ii 41 σ t ∧ ii 41 σ t ≤ (-716200859/5000000000) := imul_px (-730372251/5000000000) (-716200859/5000000000) hp41 hs41 (by norm_num)
  have hS41 : (-46004828587/10000000000) ≤ SR 41 σ t ∧ SR 41 σ t ≤ (-356564501/80000000) := SR_step 40 hS40 hr41 (by norm_num)
  have hI41 : (-355630089/10000000000) ≤ SI 41 σ t ∧ SI 41 σ t ≤ (1094800853/10000000000) := SI_step 40 hI40 hi41 (by norm_num)
  have hL42 := logb42
  have hp42 : (2477835/16777216) ≤ (((42:ℕ)):ℝ)^(-σ) ∧ (((42:ℕ)):ℝ)^(-σ) ≤ (1257141/8388608) := rpow_mid 42 (by norm_num) rp121 rp122 h1 h2
  have hx42 : (2333167/524288) ≤ t * Real.log (((42:ℕ)):ℝ) ∧ t * Real.log (((42:ℕ)):ℝ) ≤ (2342417/524288) := imul_nn (2333167/524288) (2342417/524288) hT hL42 (by norm_num)
  have hd42 := dtrig _ (2283/512) (4625/524288) (by norm_num) hx42
  have hc42 : (-2592410523/10000000000) ≤ Real.cos (t * Real.log (((42:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((42:ℕ)):ℝ)) ≤ (-2421517599/10000000000) := cos_encl2 _ (2283/512) (isub (-2592410523/10000000000) (-2421517599/10000000000) (imul_py (-501402567/2000000000) (-2506915287/10000000000) pt120.1 hd42.1 (by norm_num)) (imul_nx (-10674711/1250000000) (10674711/1250000000) pt120.2 hd42.2 (by norm_num)) (by norm_num))
  have hs42 : (-9702760533/10000000000) ≤ Real.sin (t * Real.log (((42:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((42:ℕ)):ℝ)) ≤ (-4829076349/5000000000) := sin_encl2 _ (2283/512) (iadd (-9702760533/10000000000) (-4829076349/5000000000) (imul_py (-193612899/200000000) (-9680268281/10000000000) pt120.2 hd42.1 (by norm_num)) (imul_nx (-22115583/10000000000) (22115583/10000000000) pt120.1 hd42.2 (by norm_num)) (by norm_num))
  have hr42 : (-194253061/5000000000) ≤ rr 42 σ t ∧ rr 42 σ t ≤ (-89408771/2500000000) := imul_px (-194253061/5000000000) (-89408771/2500000000) hp42 hc42 (by norm_num)
  have hi42 : (-1454083691/10000000000) ≤ ii 42 σ t ∧ ii 42 σ t ≤ (-1426417159/10000000000) := imul_px (-1454083691/10000000000) (-1426417159/10000000000) hp42 hs42 (by norm_num)
  have hS42 : (-46393334709/10000000000) ≤ SR 42 σ t ∧ SR 42 σ t ≤ (-44928197709/10000000000) := SR_step 41 hS41 hr42 (by norm_num)
  have hI42 : (-90485689/500000000) ≤ SI 42 σ t ∧ SI 42 σ t ≤ (-165808153/5000000000) := SI_step 41 hI41 hi42 (by norm_num)
  have e1 := imul_nx (21937596537/10000000000) (5708554857/2500000000) hM hS42 (by norm_num)
  have e2 := imul_px (-2163173503/10000000000) (-49353833/1250000000) hT hI42 (by norm_num)
  have e3 := icmul (-4079314281/2500000000) (-1877584191/1250000000) (((42:ℕ)):ℝ) (by positivity) hr42 (by norm_num)
  have hPR : (345716591/1000000000) ≤ PRe 42 σ t ∧ PRe 42 σ t ≤ (1854678809/2500000000) := iadd (345716591/1000000000) (1854678809/2500000000) (iadd (9887211517/5000000000) (5609847191/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-11090906579/2000000000) (-53492635397/10000000000) hT hS42 (by norm_num)
  have f2 := imul_nx (20240253/1250000000) (445359251/5000000000) hM hI42 (by norm_num)
  have f3 := icmul (-30535757511/5000000000) (-29954760339/5000000000) (((42:ℕ)):ℝ) (by positivity) hi42 (by norm_num)
  have hPI : (3564269281/10000000000) ≤ PIm 42 σ t ∧ PIm 42 σ t ≤ (7416957601/10000000000) := isub (3564269281/10000000000) (7416957601/10000000000) (isub (-56345251397/10000000000) (-53654557421/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (345716591/1000000000)^2 ≤ PRe 42 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3564269281/10000000000)^2 ≤ PIm 42 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 42 σ t (65/128) (131/256) (153/128) (1257141/8388608) (345716591/1000000000) (3564269281/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp42.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx1 (σ t : ℝ) (h1 : (131/256) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (381/320) ≤ t) (h4 : t ≤ (153/128)) : ZC σ t := by
  refine ⟨38, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (381/320) ≤ t ∧ t ≤ (153/128) := ⟨h3, h4⟩
  have hM : (-125/256) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11767313/16777216) := rpow_mid 2 (by norm_num) rp123 rp124 h1 h2
  have hx2 : (864857/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (868775/1048576) := imul_nn (864857/1048576) (868775/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1693/2048) (1959/1048576) (by norm_num) hx2
  have hc2 : (6759609647/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (6787109873/10000000000) := cos_encl2 _ (1693/2048) (isub (6759609647/10000000000) (6787109873/10000000000) (imul_nn (6773353849/10000000000) (6773365671/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-6872101/5000000000) (6872101/5000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3672032817/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (921173391/1250000000) := sin_encl2 _ (1693/2048) (iadd (3672032817/5000000000) (921173391/1250000000) (imul_nn (7356719961/10000000000) (7356732801/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-12654327/10000000000) (12654327/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (472827741/1000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1190096829/2500000000) := imul_nn (472827741/1000000000) (1190096829/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (128427459/250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (5168788729/10000000000) := imul_nn (128427459/250000000) (5168788729/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1472827741/1000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3690096829/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (128427459/250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (5168788729/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9562427/16777216) := rpow_mid 3 (by norm_num) rp125 rp126 h1 h2
  have hx3 : (1371441/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1376975/1048576) := imul_nn (1371441/1048576) (1376975/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (671/512) (2767/1048576) (by norm_num) hx3
  have hc3 : (2547707587/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1299357843/5000000000) := cos_encl2 _ (671/512) (isub (2547707587/10000000000) (1299357843/5000000000) (imul_nn (643301789/2500000000) (2573216117/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-25499569/10000000000) (25499569/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1207054287/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2417512109/2500000000) := sin_encl2 _ (671/512) (iadd (1207054287/1250000000) (2417512109/2500000000) (imul_nn (9663224543/10000000000) (9663258189/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-6790247/10000000000) (6790247/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1445885241/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (740588577/5000000000) := imul_nn (1445885241/10000000000) (740588577/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (548025837/1000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5511589781/10000000000) := imul_nn (548025837/1000000000) (5511589781/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (16174162651/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1624156447/1000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1061735673/1000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1068037851/1000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8253433/16777216) := rpow_mid 4 (by norm_num) rp127 rp128 h1 h2
  have hx4 : (865367/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (868777/524288) := imul_nn (865367/524288) (868777/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3387/2048) (1705/524288) (by norm_num) hx4
  have hc4 : (-215394477/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-398378451/5000000000) := cos_encl2 _ (3387/2048) (isub (-215394477/2500000000) (-398378451/5000000000) (imul_py (-414584799/5000000000) (-207291303/2500000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-3240831/1000000000) (3240831/1000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4981407709/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2492065271/2500000000) := sin_encl2 _ (3387/2048) (iadd (4981407709/5000000000) (2492065271/2500000000) (imul_nn (4982755951/5000000000) (49827823/50000000) pt6.2 hd4.1 (by norm_num)) (imul_nx (-674121/2500000000) (674121/2500000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-423847171/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-194920953/5000000000) := imul_px (-423847171/10000000000) (-194920953/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (4874664971/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2451907843/5000000000) := imul_nn (4874664971/10000000000) (2451907843/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (393757887/250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3962930641/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (15492021701/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3896048549/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7362817/16777216) := rpow_mid 5 (by norm_num) rp129 rp130 h1 h2
  have hx5 : (2009137/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2017231/1048576) := imul_nn (2009137/1048576) (2017231/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (983/512) (4047/1048576) (by norm_num) hx5
  have hc5 : (-3457029241/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-423058761/1250000000) := cos_encl2 _ (983/512) (isub (-3457029241/10000000000) (-423058761/1250000000) (imul_py (-855190601/2500000000) (-136829477/400000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-36266837/10000000000) (36266837/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2345862381/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4704962257/5000000000) := sin_encl2 _ (983/512) (iadd (2345862381/2500000000) (4704962257/5000000000) (imul_nn (375866081/400000000) (9396722013/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-13202501/10000000000) (13202501/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-1517145257/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-36899811/250000000) := imul_px (-1517145257/10000000000) (-36899811/250000000) hp5 hc5 (by norm_num)
  have hi5 : (4092191747/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4129621517/10000000000) := imul_nn (4092191747/10000000000) (4129621517/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (14233170223/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (3593932531/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2448026681/1250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19713815713/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1676739/4194304) := rpow_mid 6 (by norm_num) rp131 rp132 h1 h2
  have hx6 : (2236941/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2246131/1048576) := imul_nn (2236941/1048576) (2246131/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (2189/1024) (4595/1048576) (by norm_num) hx6
  have hc6 : (-1351788373/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1333292293/2500000000) := cos_encl2 _ (2189/1024) (isub (-1351788373/2500000000) (-1333292293/2500000000) (imul_py (-2685093557/5000000000) (-107402711/200000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-18483189/5000000000) (18483189/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4206044719/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (8459236189/10000000000) := sin_encl2 _ (2189/1024) (iadd (4206044719/5000000000) (8459236189/10000000000) (imul_nn (1687124463/2000000000) (527231457/625000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-23532877/10000000000) (23532877/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-2161594663/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-2117146809/10000000000) := imul_px (-2161594663/10000000000) (-2117146809/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (104356503/312500000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (338171273/1000000000) := imul_nn (104356503/312500000) (338171273/1000000000) hp6 hs6 (by norm_num)
  have hS6 : (301789389/250000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2451716663/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (2865452693/1250000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (23095528443/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1549557/4194304) := rpow_mid 7 (by norm_num) rp133 rp134 h1 h2
  have hx7 : (1214569/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1219479/524288) := imul_nn (1214569/524288) (1219479/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2377/1024) (2455/524288) (by norm_num) hx7
  have hc7 : (-1370847593/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1357134279/2000000000) := cos_encl2 _ (2377/1024) (isub (-1370847593/2000000000) (-1357134279/2000000000) (imul_py (-1363998413/2000000000) (-1363983459/2000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-342459/100000000) (342459/100000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (1820378513/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (459091501/625000000) := sin_encl2 _ (2377/1024) (iadd (1820378513/2500000000) (459091501/625000000) (imul_nn (457090559/625000000) (1828382281/2500000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-7983723/2500000000) (7983723/2500000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1266125729/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-2487934769/10000000000) := imul_px (-1266125729/5000000000) (-2487934769/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2669733167/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (678432893/2500000000) := imul_nn (2669733167/10000000000) (678432893/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (4769662051/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (4885324273/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (25593354711/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (5161852003/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2894423/8388608) := rpow_mid 8 (by norm_num) rp135 rp136 h1 h2
  have hx8 : (2595597/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2606323/1048576) := imul_nn (2595597/1048576) (2606323/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (635/256) (5363/1048576) (by norm_num) hx8
  have hc8 : (-7924430077/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-982689957/1250000000) := cos_encl2 _ (635/256) (isub (-7924430077/10000000000) (-982689957/1250000000) (imul_py (-1578605297/2000000000) (-493307703/625000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-3925449/1250000000) (3925449/1250000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (6099593767/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (3090206359/5000000000) := sin_encl2 _ (635/256) (iadd (6099593767/10000000000) (3090206359/5000000000) (imul_nn (383747693/625000000) (6140043397/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-40369321/10000000000) (40369321/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2734262071/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-21020381/78125000) := imul_px (-2734262071/10000000000) (-21020381/78125000) hp8 hc8 (by norm_num)
  have hi8 : (2087588811/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1066251321/5000000000) := imul_nn (2087588811/10000000000) (1066251321/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (6805062031/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (3540019889/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (13840471761/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (27941762657/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5450249/16777216) := rpow_mid 9 (by norm_num) rp137 rp138 h1 h2
  have hx9 : (2742883/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2753949/1048576) := imul_nn (2742883/1048576) (2753949/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (671/256) (5533/1048576) (by norm_num) hx9
  have hc9 : (-8701953383/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1729869873/2000000000) := cos_encl2 _ (671/256) (isub (-8701953383/10000000000) (-1729869873/2000000000) (imul_py (-1735142353/2000000000) (-8675590983/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-13120809/5000000000) (13120809/5000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (98545643/200000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (313681831/625000000) := sin_encl2 _ (671/256) (iadd (98545643/200000000) (313681831/625000000) (imul_nn (994612221/2000000000) (4973130341/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-9155791/2000000000) (9155791/2000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-282691793/1000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2785812999/10000000000) := imul_px (-282691793/1000000000) (-2785812999/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (793498221/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (326088731/2000000000) := imul_nn (793498221/5000000000) (326088731/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (3978144101/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (4294226779/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (7316984991/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (3696525789/1250000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1291045/4194304) := rpow_mid 10 (by norm_num) rp139 rp140 h1 h2
  have hx10 : (2874687/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2886337/1048576) := imul_nn (2874687/1048576) (2886337/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (2813/1024) (5825/1048576) (by norm_num) hx10
  have hc10 : (-2313288713/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-368412321/400000000) := cos_encl2 _ (2813/1024) (isub (-2313288713/2500000000) (-368412321/400000000) (imul_py (-4615901331/5000000000) (-1846332043/2000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-2135219/1000000000) (2135219/1000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (3792329289/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (15579827/40000000) := sin_encl2 _ (2813/1024) (iadd (3792329289/10000000000) (15579827/40000000) (imul_nn (768722673/2000000000) (1921836337/5000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-12821019/2500000000) (12821019/2500000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2848205401/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-70240719/250000000) := imul_px (-2848205401/10000000000) (-70240719/250000000) hp10 hc10 (by norm_num)
  have hi10 : (1156860053/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1198903189/10000000000) := imul_nn (1156860053/10000000000) (1198903189/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (11299387/100000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1484598019/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (30424800017/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (30771109501/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (1229589/4194304) := rpow_mid 11 (by norm_num) rp141 rp142 h1 h2
  have hx11 : (1496839/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1502969/524288) := imul_nn (1496839/524288) (1502969/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5859/2048) (3065/524288) (by norm_num) hx11
  have hc11 : (-1203083667/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-9592108929/10000000000) := cos_encl2 _ (5859/2048) (isub (-1203083667/1250000000) (-9592108929/10000000000) (imul_py (-2402117807/2500000000) (-9608307037/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-4049527/2500000000) (4049527/2500000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (2714571923/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (706740493/2500000000) := sin_encl2 _ (5859/2048) (iadd (2714571923/10000000000) (706740493/2500000000) (imul_nn (2770743273/10000000000) (1385395311/5000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-1123427/200000000) (1123427/200000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2821537863/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-557154679/2000000000) := imul_px (-2821537863/10000000000) (-557154679/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (15767507/200000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (414371651/5000000000) := imul_nn (15767507/200000000) (414371651/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (-1691599163/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (-81323461/625000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (31213175367/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (31599852803/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (588021/2097152) := rpow_mid 12 (by norm_num) rp143 rp144 h1 h2
  have hx12 : (3102181/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (3114523/1048576) := imul_nn (3102181/1048576) (3114523/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (6071/2048) (6171/1048576) (by norm_num) hx12
  have hc12 : (-4926860867/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4916399531/5000000000) := cos_encl2 _ (6071/2048) (isub (-4926860867/5000000000) (-4916399531/5000000000) (imul_py (-9843345629/10000000000) (-9843175167/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-2075221/2000000000) (2075221/2000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (426286827/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (910518233/5000000000) := sin_encl2 _ (6071/2048) (iadd (426286827/2500000000) (910518233/5000000000) (imul_nn (88153831/500000000) (881553577/5000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-1810291/312500000) (1810291/312500000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-22103101/80000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-170649131/625000000) := imul_px (-22103101/80000000) (-170649131/625000000) hp12 hc12 (by norm_num)
  have hi12 : (47348781/1000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (510600893/10000000000) := imul_nn (47348781/1000000000) (510600893/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-1113621697/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-15748287/39062500) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (31686663177/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (501725839/156250000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4515381/16777216) := rpow_mid 13 (by norm_num) rp145 rp146 h1 h2
  have hx13 : (1601119/524288) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1607585/524288) := imul_nn (1601119/524288) (1607585/524288) hT hL13 (by norm_num)
  have hd13 := dtrig _ (6267/2048) (3233/524288) (by norm_num) hx13
  have hc13 : (-9971801591/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1992313541/2000000000) := cos_encl2 _ (6267/2048) (isub (-9971801591/10000000000) (-1992313541/2000000000) (imul_py (-2491694849/2500000000) (-99665899/100000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-1004439/2000000000) (1004439/2000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (150592463/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (875897257/10000000000) := sin_encl2 _ (6267/2048) (iadd (150592463/2000000000) (875897257/10000000000) (imul_nn (814422043/10000000000) (814437529/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-3841233/625000000) (3841233/625000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2683787551/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-331787793/1250000000) := imul_px (-2683787551/10000000000) (-331787793/1250000000) hp13 hc13 (by norm_num)
  have hi13 : (200630031/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (235736957/10000000000) := imul_nn (200630031/10000000000) (235736957/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-7138274339/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-835732977/1250000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (3985911651/1250000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (32346190653/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4347353/16777216) := rpow_mid 14 (by norm_num) rp147 rp148 h1 h2
  have hx14 : (3294759/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3307993/1048576) := imul_nn (3294759/1048576) (3307993/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (403/128) (6617/1048576) (by norm_num) hx14
  have hc14 : (-10000197681/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1249891837/1250000000) := cos_encl2 _ (403/128) (isub (-10000197681/10000000000) (-1249891837/1250000000) (imul_py (-4999882871/5000000000) (-1999913327/2000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-431939/10000000000) (431939/10000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (-65775541/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-2671707/5000000000) := sin_encl2 _ (403/128) (iadd (-65775541/5000000000) (-2671707/5000000000) (imul_py (-6844793/1000000000) (-34223283/5000000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-3943947/625000000) (3943947/625000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-2591275537/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-2564424681/10000000000) := imul_px (-2591275537/10000000000) (-2564424681/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-34087837/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-342599/2500000000) := imul_px (-34087837/10000000000) (-342599/2500000000) hp14 hs14 (by norm_num)
  have hS14 : (-2432387469/2500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-9250288497/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (31853205371/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (32344820257/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1049137/4194304) := rpow_mid 15 (by norm_num) rp149 rp150 h1 h2
  have hx15 : (1690289/524288) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1697103/524288) := imul_nn (1690289/524288) (1697103/524288) hT hL15 (by norm_num)
  have hd15 := dtrig _ (827/256) (3407/524288) (by norm_num) hx15
  have hc15 : (-622893691/625000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-995455301/1000000000) := cos_encl2 _ (827/256) (isub (-622893691/625000000) (-995455301/1000000000) (imul_py (-2490132797/2500000000) (-4980160439/5000000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-1441967/2500000000) (1441967/2500000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (-476159133/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-3291383/40000000) := sin_encl2 _ (827/256) (iadd (-476159133/5000000000) (-3291383/40000000) (imul_py (-887591379/10000000000) (-887572637/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_nx (-64726887/10000000000) (64726887/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-498581557/2000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-2463766133/10000000000) := imul_px (-498581557/2000000000) (-2463766133/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-119103471/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-101827751/5000000000) := imul_px (-119103471/5000000000) (-101827751/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (-12222457661/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-1171405463/1000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (31614998429/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (6428232951/2000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2030109/8388608) := rpow_mid 16 (by norm_num) rp151 rp152 h1 h2
  have hx16 : (865367/262144) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (868777/262144) := imul_nn (865367/262144) (868777/262144) hT hL16 (by norm_num)
  have hd16 := dtrig _ (3387/1024) (1705/262144) (by norm_num) hx16
  have hc16 : (-197464887/200000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-1970307631/2000000000) := cos_encl2 _ (3387/1024) (isub (-197464887/200000000) (-1970307631/2000000000) (imul_py (-2465623889/2500000000) (-9862286949/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_nx (-5374397/5000000000) (5374397/5000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-1716774889/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-397111857/2500000000) := sin_encl2 _ (3387/1024) (iadd (-1716774889/10000000000) (-397111857/2500000000) (imul_py (-1652628637/10000000000) (-20657421/125000000) pt42.2 hd16.1 (by norm_num)) (imul_nx (-16036563/2500000000) (16036563/2500000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-1194701327/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-117923249/500000000) := imul_px (-1194701327/5000000000) (-117923249/500000000) hp16 hc16 (by norm_num)
  have hi16 : (-415473003/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-190137701/5000000000) := imul_px (-415473003/10000000000) (-190137701/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (-2922372063/2000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-1407251961/1000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (15599762713/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (31760889353/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3892865/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3936193/16777216) := rpow_mid 17 (by norm_num) rp153 rp154 h1 h2
  have hx17 : (1768523/524288) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (1775541/524288) := imul_nn (1768523/524288) (1775541/524288) hT hL17 (by norm_num)
  have hd17 := dtrig _ (3461/1024) (3509/524288) (by norm_num) hx17
  have hc17 : (-9733227871/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-9701414253/10000000000) := cos_encl2 _ (3461/1024) (isub (-9733227871/10000000000) (-9701414253/10000000000) (imul_py (-1943485977/2000000000) (-9717212239/10000000000) pt45.1 hd17.1 (by norm_num)) (imul_nx (-7898993/5000000000) (7898993/5000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-606363029/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-2295323939/10000000000) := sin_encl2 _ (3461/1024) (iadd (-606363029/2500000000) (-2295323939/10000000000) (imul_py (-1180207231/5000000000) (-2360361593/10000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-32518827/5000000000) (32518827/5000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-228356501/1000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-2251046657/10000000000) := imul_px (-228356501/1000000000) (-2251046657/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (-8891381/156250000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-532590521/10000000000) := imul_px (-8891381/156250000) (-532590521/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (-675817013/400000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-16323566267/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (15315238521/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1951768677/625000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (118119/524288) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3822731/16777216) := rpow_mid 18 (by norm_num) rp155 rp156 h1 h2
  have hx18 : (3608515/1048576) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (3622973/1048576) := imul_nn (3608515/1048576) (3622973/1048576) hT hL18 (by norm_num)
  have hd18 := dtrig _ (3531/1024) (7229/1048576) (by norm_num) hx18
  have hc18 : (-1910862821/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-2378116391/2500000000) := cos_encl2 _ (3531/1024) (isub (-1910862821/2000000000) (-2378116391/2500000000) (imul_py (-4766751557/5000000000) (-1906655311/2000000000) pt48.1 hd18.1 (by norm_num)) (imul_nx (-20810991/10000000000) (20810991/10000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-771096681/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-738216229/2500000000) := sin_encl2 _ (3531/1024) (iadd (-771096681/2500000000) (-738216229/2500000000) (imul_py (-3018661689/10000000000) (-3018589951/10000000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-13145007/2000000000) (13145007/2000000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-1088487289/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-2143102493/10000000000) := imul_px (-1088487289/5000000000) (-2143102493/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (-351392649/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-332631541/5000000000) := imul_px (-351392649/5000000000) (-332631541/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (-19072399903/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-461666719/250000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (935240367/312500000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (122252143/40000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (229743/1048576) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (232401/1048576) := rpow_mid 19 (by norm_num) rp157 rp158 h1 h2
  have hx19 : (229751/65536) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (230665/65536) := imul_nn (229751/65536) (230665/65536) hT hL19 (by norm_num)
  have hd19 := dtrig _ (3597/1024) (457/65536) (by norm_num) hx19
  have hc19 : (-4672284243/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9293765741/10000000000) := cos_encl2 _ (3597/1024) (isub (-4672284243/5000000000) (-9293765741/10000000000) (imul_py (-1863856081/2000000000) (-4659526911/5000000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-25288081/10000000000) (25288081/10000000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-3691418337/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-3561358511/10000000000) := sin_encl2 _ (3597/1024) (iadd (-3691418337/10000000000) (-3561358511/10000000000) (imul_py (-362643251/1000000000) (-1813172169/5000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-64985827/10000000000) (64985827/10000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-1035541087/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-2036264059/10000000000) := imul_px (-1035541087/5000000000) (-2036264059/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-163629401/2000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-195073411/2500000000) := imul_px (-163629401/2000000000) (-195073411/2500000000) hp19 hs19 (by norm_num)
  have hS19 : (-21143482077/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-20502932819/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (29109544739/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (14891371053/5000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (1789971/8388608) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1811043/8388608) := rpow_mid 20 (by norm_num) rp159 rp160 h1 h2
  have hx20 : (3739877/1048576) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (3754779/1048576) := imul_nn (3739877/1048576) (3754779/1048576) hT hL20 (by norm_num)
  have hd20 := dtrig _ (7319/2048) (7451/1048576) (by norm_num) hx20
  have hc20 : (-9110484939/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-1131341927/1250000000) := cos_encl2 _ (7319/2048) (isub (-9110484939/10000000000) (-1131341927/1250000000) (imul_py (-4540362403/5000000000) (-9080495549/10000000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-29760133/10000000000) (29760133/10000000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-850531311/2000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-1030874673/2500000000) := sin_encl2 _ (7319/2048) (iadd (-850531311/2000000000) (-1030874673/2500000000) (imul_py (-1047032623/2500000000) (-837604951/2000000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-64526063/10000000000) (64526063/10000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-983445643/5000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1931256523/10000000000) := imul_px (-983445643/5000000000) (-1931256523/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-918119417/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-43993849/500000000) := imul_px (-918119417/10000000000) (-43993849/500000000) hp20 hs20 (by norm_num)
  have hS20 : (-23110373363/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-11217094671/5000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (14095712661/5000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (14451432563/5000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3491003/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1766387/8388608) := rpow_mid 21 (by norm_num) rp161 rp162 h1 h2
  have hx21 : (950145/262144) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (953983/262144) := imul_nn (950145/262144) (953983/262144) hT hL21 (by norm_num)
  have hd21 := dtrig _ (3719/1024) (1919/262144) (by norm_num) hx21
  have hc21 : (-4428325399/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4393739777/5000000000) := cos_encl2 _ (3719/1024) (isub (-4428325399/5000000000) (-4393739777/5000000000) (imul_py (-1102772921/1250000000) (-1102743373/1250000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-3446743/1000000000) (3446743/1000000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-37288963/78125000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4643697211/10000000000) := sin_encl2 _ (3719/1024) (iadd (-37288963/78125000) (-4643697211/10000000000) (imul_py (-4708405317/10000000000) (-2354139579/5000000000) pt57.2 hd21.1 (by norm_num)) (imul_nx (-64581947/10000000000) (64581947/10000000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-37298853/200000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-182849869/1000000000) := imul_px (-37298853/200000000) (-182849869/1000000000) hp21 hc21 (by norm_num)
  have hi21 : (-201009337/2000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-483130243/5000000000) := imul_px (-201009337/2000000000) (-483130243/5000000000) hp21 hs21 (by norm_num)
  have hS21 : (-24975316013/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-758209001/312500000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (27186378637/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (174603779/62500000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3408261/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (862417/4194304) := rpow_mid 22 (by norm_num) rp163 rp164 h1 h2
  have hx22 : (3859009/1048576) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (3874239/1048576) := imul_nn (3859009/1048576) (3874239/1048576) hT hL22 (by norm_num)
  have hd22 := dtrig _ (59/16) (7615/1048576) (by norm_num) hx22
  have hc22 : (-8584270587/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-8508635121/10000000000) := cos_encl2 _ (59/16) (isub (-8584270587/10000000000) (-8508635121/10000000000) (imul_py (-8546565541/10000000000) (-8546340167/10000000000) pt60.1 hd22.1 (by norm_num)) (imul_nx (-18852523/5000000000) (18852523/5000000000) pt60.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-5254004861/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-51297337/100000000) := sin_encl2 _ (59/16) (iadd (-5254004861/10000000000) (-51297337/100000000) (imul_py (-5191937737/10000000000) (-648975103/1250000000) pt60.2 hd22.1 (by norm_num)) (imul_nx (-15516781/2500000000) (15516781/2500000000) pt60.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-353013081/2000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-1728513791/10000000000) := imul_px (-353013081/2000000000) (-1728513791/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-1080308703/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-32565503/312500000) := imul_px (-1080308703/10000000000) (-32565503/312500000) hp22 hs22 (by norm_num)
  have hS22 : (-13370190709/5000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-25991201823/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (13053034967/5000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (52528337/19531250) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3331031/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (3372085/16777216) := rpow_mid 23 (by norm_num) rp165 rp166 h1 h2
  have hx23 : (3914541/1048576) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (3930323/1048576) := imul_nn (3914541/1048576) (3930323/1048576) hT hL23 (by norm_num)
  have hd23 := dtrig _ (7661/2048) (7891/1048576) (by norm_num) hx23
  have hc23 : (-4150351601/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-4107796877/5000000000) := cos_encl2 _ (7661/2048) (isub (-4150351601/5000000000) (-4107796877/5000000000) (imul_py (-41291327/50000000) (-2064507889/2500000000) pt63.1 hd23.1 (by norm_num)) (imul_nx (-21218901/5000000000) (21218901/5000000000) pt63.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-1425347329/2500000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-5576935403/10000000000) := sin_encl2 _ (7661/2048) (iadd (-1425347329/2500000000) (-5576935403/10000000000) (imul_py (-5639242201/10000000000) (-2819541259/5000000000) pt63.2 hd23.1 (by norm_num)) (imul_nx (-12429423/2000000000) (12429423/2000000000) pt63.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-834187173/5000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-4077911/25000000) := imul_px (-834187173/5000000000) (-4077911/25000000) hp23 hc23 (by norm_num)
  have hi23 : (-229186647/2000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-110727219/1000000000) := imul_px (-229186647/2000000000) (-110727219/1000000000) hp23 hs23 (by norm_num)
  have hS23 : (-7102188941/2500000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-27622366223/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (24960136699/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (12893618177/5000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (407341/2097152) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (206215/1048576) := rpow_mid 24 (by norm_num) rp167 rp168 h1 h2
  have hx24 : (3967675/1048576) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (3983685/1048576) := imul_nn (3967675/1048576) (3983685/1048576) hT hL24 (by norm_num)
  have hd24 := dtrig _ (7765/2048) (8005/1048576) (by norm_num) hx24
  have hc24 : (-2001892641/2500000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (-24734211/31250000) := cos_encl2 _ (7765/2048) (isub (-2001892641/2500000000) (-24734211/31250000) (imul_py (-7961375041/10000000000) (-7961143043/10000000000) pt66.1 hd24.1 (by norm_num)) (imul_nx (-46195523/10000000000) (46195523/10000000000) pt66.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24 : (-1222387193/2000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (-5990202763/10000000000) := sin_encl2 _ (7765/2048) (iadd (-1222387193/2000000000) (-5990202763/10000000000) (imul_py (-6051157531/10000000000) (-6050981197/10000000000) pt66.2 hd24.1 (by norm_num)) (imul_nx (-30389217/5000000000) (30389217/5000000000) pt66.1 hd24.2 (by norm_num)) (by norm_num))
  have hr24 : (-393696109/2500000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (-768681201/5000000000) := imul_px (-393696109/2500000000) (-768681201/5000000000) hp24 hc24 (by norm_num)
  have hi24 : (-1201985241/10000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (-1163508979/10000000000) := imul_px (-1201985241/10000000000) (-1163508979/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (-149917701/50000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (-233277829/80000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (11879075729/5000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (196989819/80000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (3190853/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (6311/32768) := rpow_mid 25 (by norm_num) rp169 rp170 h1 h2
  have hx25 : (2009137/524288) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (2017231/524288) := imul_nn (2009137/524288) (2017231/524288) hT hL25 (by norm_num)
  have hd25 := dtrig _ (983/256) (4047/524288) (by norm_num) hx25
  have hc25 : (-7709301009/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (-1902456157/2500000000) := cos_encl2 _ (983/256) (isub (-7709301009/10000000000) (-1902456157/2500000000) (imul_py (-7659676917/10000000000) (-95743109/125000000) pt69.1 hd25.1 (by norm_num)) (imul_nx (-12406023/2500000000) (12406023/2500000000) pt69.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25 : (-6487916027/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (-1592368449/2500000000) := sin_encl2 _ (983/256) (iadd (-6487916027/10000000000) (-1592368449/2500000000) (imul_py (-257151627/400000000) (-1607149787/2500000000) pt69.2 hd25.1 (by norm_num)) (imul_nx (-7390669/1250000000) (7390669/1250000000) pt69.1 hd25.2 (by norm_num)) (by norm_num))
  have hr25 : (-296956779/2000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (-289461991/2000000000) := imul_px (-296956779/2000000000) (-289461991/2000000000) hp25 hc25 (by norm_num)
  have hi25 : (-1249549501/10000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (-1211408053/10000000000) := imul_px (-1249549501/10000000000) (-1211408053/10000000000) hp25 hs25 (by norm_num)
  have hS25 : (-6293664819/2000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (-1530351929/500000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (22508601957/10000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (11706159661/5000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (3126971/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (791757/4194304) := rpow_mid 26 (by norm_num) rp171 rp172 h1 h2
  have hx26 : (4067419/1048576) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (4083621/1048576) := imul_nn (4067419/1048576) (4083621/1048576) hT hL26 (by norm_num)
  have hd26 := dtrig _ (995/256) (8101/1048576) (by norm_num) hx26
  have hc26 : (-7402409403/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-3648709691/5000000000) := cos_encl2 _ (995/256) (isub (-7402409403/10000000000) (-3648709691/5000000000) (imul_py (-1837506017/2500000000) (-7349804717/10000000000) pt72.1 hd26.1 (by norm_num)) (imul_nx (-10477067/2000000000) (10477067/2000000000) pt72.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26 : (-6837429167/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (-420228651/625000000) := sin_encl2 _ (995/256) (iadd (-6837429167/10000000000) (-420228651/625000000) (imul_py (-6780644971/10000000000) (-1695110653/2500000000) pt72.2 hd26.1 (by norm_num)) (imul_nx (-14196049/2500000000) (14196049/2500000000) pt72.1 hd26.2 (by norm_num)) (by norm_num))
  have hr26 : (-1397349707/10000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-1360107587/10000000000) := imul_px (-1397349707/10000000000) (-1360107587/10000000000) hp26 hc26 (by norm_num)
  have hi26 : (-10325589/80000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (-1253168873/10000000000) := imul_px (-10325589/80000000) (-1253168873/10000000000) hp26 hs26 (by norm_num)
  have hS26 : (-16432836901/5000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (-31967146167/10000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (5304475833/2500000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (22159150449/10000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (3066709/16777216) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (3106451/16777216) := rpow_mid 27 (by norm_num) rp173 rp174 h1 h2
  have hx27 : (4114325/1048576) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (4130923/1048576) := imul_nn (4114325/1048576) (4130923/1048576) hT hL27 (by norm_num)
  have hd27 := dtrig _ (2013/512) (8299/1048576) (by norm_num) hx27
  have hc27 : (-7094336271/10000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-3490834029/5000000000) := cos_encl2 _ (2013/512) (isub (-7094336271/10000000000) (-3490834029/5000000000) (imul_py (-3519056191/5000000000) (-7037891947/10000000000) pt75.1 hd27.1 (by norm_num)) (imul_nx (-56223889/10000000000) (56223889/10000000000) pt75.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27 : (-3579786903/5000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (-7047944421/10000000000) := sin_encl2 _ (2013/512) (iadd (-3579786903/5000000000) (-7047944421/10000000000) (imul_py (-7103870361/10000000000) (-3551823933/5000000000) pt75.2 hd27.1 (by norm_num)) (imul_nx (-11140689/2000000000) (11140689/2000000000) pt75.1 hd27.2 (by norm_num)) (by norm_num))
  have hr27 : (-32839489/250000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-638089903/5000000000) := imul_px (-32839489/250000000) (-638089903/5000000000) hp27 hc27 (by norm_num)
  have hi27 : (-1325658871/10000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (-1288294469/10000000000) := imul_px (-1325658871/10000000000) (-1288294469/10000000000) hp27 hs27 (by norm_num)
  have hS27 : (-17089626681/5000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (-33243325973/10000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (19892244461/10000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (1043542799/500000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (1504869/8388608) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (3049175/16777216) := rpow_mid 28 (by norm_num) rp175 rp176 h1 h2
  have hx28 : (2079939/524288) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (2088253/524288) := imul_nn (2079939/524288) (2088253/524288) hT hL28 (by norm_num)
  have hd28 := dtrig _ (8141/2048) (4157/524288) (by norm_num) hx28
  have hc28 : (-3390774169/5000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-6663943711/10000000000) := cos_encl2 _ (8141/2048) (isub (-3390774169/5000000000) (-6663943711/10000000000) (imul_py (-3361425843/5000000000) (-6722640363/10000000000) pt78.1 hd28.1 (by norm_num)) (imul_nx (-14674163/2500000000) (14674163/2500000000) pt78.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28 : (-372811361/500000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (-3674692789/5000000000) := sin_encl2 _ (8141/2048) (iadd (-372811361/500000000) (-3674692789/5000000000) (imul_py (-7402922749/10000000000) (-7402690049/10000000000) pt78.2 hd28.1 (by norm_num)) (imul_nx (-53304471/10000000000) (53304471/10000000000) pt78.1 hd28.2 (by norm_num)) (by norm_num))
  have hr28 : (-616256227/5000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-597736973/5000000000) := imul_px (-616256227/5000000000) (-597736973/5000000000) hp28 hc28 (by norm_num)
  have hi28 : (-677565981/5000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (-659219177/5000000000) := imul_px (-677565981/5000000000) (-659219177/5000000000) hp28 hs28 (by norm_num)
  have hS28 : (-4426470727/1250000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (-34438799919/10000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (18537112499/10000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (9776208813/5000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (2955769/16777216) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (1497455/8388608) := rpow_mid 29 (by norm_num) rp177 rp178 h1 h2
  have hx29 : (131373/32768) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (131891/32768) := imul_nn (131373/32768) (131891/32768) hT hL29 (by norm_num)
  have hd29 := dtrig _ (8227/2048) (259/32768) (by norm_num) hx29
  have hc29 : (-1293368773/2000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-3172629651/5000000000) := cos_encl2 _ (8227/2048) (isub (-1293368773/2000000000) (-3172629651/5000000000) (imul_py (-6406151639/10000000000) (-800743941/1250000000) pt81.1 hd29.1 (by norm_num)) (imul_nx (-30346113/5000000000) (30346113/5000000000) pt81.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29 : (-966156951/1250000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (-7627746627/10000000000) := sin_encl2 _ (8227/2048) (iadd (-966156951/1250000000) (-7627746627/10000000000) (imul_py (-7678621047/10000000000) (-1919595297/2500000000) pt81.2 hd29.1 (by norm_num)) (imul_nx (-50634561/10000000000) (50634561/10000000000) pt81.1 hd29.2 (by norm_num)) (by norm_num))
  have hr29 : (-577199917/5000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-1117892309/10000000000) := imul_px (-577199917/5000000000) (-1117892309/10000000000) hp29 hc29 (by norm_num)
  have hi29 : (-275950729/2000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (-671918899/5000000000) := imul_px (-275950729/2000000000) (-671918899/5000000000) hp29 hs29 (by norm_num)
  have hS29 : (-731323313/200000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (-8889173057/2500000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (8578679427/5000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (4552144957/2500000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (1452275/8388608) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (1471701/8388608) := rpow_mid 30 (by norm_num) rp179 rp180 h1 h2
  have hx30 : (4246261/1048576) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (4263179/1048576) := imul_nn (4246261/1048576) (4263179/1048576) hT hL30 (by norm_num)
  have hd30 := dtrig _ (4155/1024) (8459/1048576) (by norm_num) hx30
  have hc30 : (-769221239/1250000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-1205119379/2000000000) := cos_encl2 _ (4155/1024) (isub (-769221239/1250000000) (-1205119379/2000000000) (imul_py (-6089782483/10000000000) (-1522396081/2500000000) pt84.1 hd30.1 (by norm_num)) (imul_nx (-63987429/10000000000) (63987429/10000000000) pt84.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30 : (-3990498147/5000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-7882484047/10000000000) := sin_encl2 _ (4155/1024) (iadd (-3990498147/5000000000) (-7882484047/10000000000) (imul_py (-396593461/500000000) (-7931611121/10000000000) pt84.2 hd30.1 (by norm_num)) (imul_nx (-24563537/5000000000) (24563537/5000000000) pt84.1 hd30.2 (by norm_num)) (by norm_num))
  have hr30 : (-269905011/2500000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-1043179479/10000000000) := imul_px (-269905011/2500000000) (-1043179479/10000000000) hp30 hc30 (by norm_num)
  have hi30 : (-1400189427/10000000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-1364652457/10000000000) := imul_px (-1400189427/10000000000) (-1364652457/10000000000) hp30 hs30 (by norm_num)
  have hS30 : (-18822892847/5000000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-36599871707/10000000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (15757169427/10000000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (16843927371/10000000000) := SI_step 29 hI29 hi30 (by norm_num)
  have hL31 := logb31
  have hp31 : (2855855/16777216) ≤ (((31:ℕ)):ℝ)^(-σ) ∧ (((31:ℕ)):ℝ)^(-σ) ≤ (2894427/16777216) := rpow_mid 31 (by norm_num) rp181 rp182 h1 h2
  have hx31 : (2143599/524288) ≤ t * Real.log (((31:ℕ)):ℝ) ∧ t * Real.log (((31:ℕ)):ℝ) ≤ (2152081/524288) := imul_nn (2143599/524288) (2152081/524288) hT hL31 (by norm_num)
  have hd31 := dtrig _ (4195/1024) (4241/524288) (by norm_num) hx31
  have hc31 : (-5841413307/10000000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ≤ (-1141830383/2000000000) := cos_encl2 _ (4195/1024) (isub (-5841413307/10000000000) (-1141830383/2000000000) (imul_py (-5775377087/10000000000) (-1155037627/2000000000) pt87.1 hd31.1 (by norm_num)) (imul_nx (-3301811/500000000) (3301811/500000000) pt87.2 hd31.2 (by norm_num)) (by norm_num))
  have hs31 : (-4105178747/5000000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ≤ (-8116655599/10000000000) := sin_encl2 _ (4195/1024) (iadd (-4105178747/5000000000) (-8116655599/10000000000) (imul_py (-816364009/1000000000) (-8163373003/10000000000) pt87.2 hd31.1 (by norm_num)) (imul_nx (-11679351/2500000000) (11679351/2500000000) pt87.1 hd31.2 (by norm_num)) (by norm_num))
  have hr31 : (-503884089/5000000000) ≤ rr 31 σ t ∧ rr 31 σ t ≤ (-971824529/10000000000) := imul_px (-503884089/5000000000) (-971824529/10000000000) hp31 hc31 (by norm_num)
  have hi31 : (-1416461493/10000000000) ≤ ii 31 σ t ∧ ii 31 σ t ≤ (-1381635157/10000000000) := imul_px (-1416461493/10000000000) (-1381635157/10000000000) hp31 hs31 (by norm_num)
  have hS31 : (-2415847117/625000000) ≤ SR 31 σ t ∧ SR 31 σ t ≤ (-9392924059/2500000000) := SR_step 30 hS30 hr31 (by norm_num)
  have hI31 : (7170353967/5000000000) ≤ SI 31 σ t ∧ SI 31 σ t ≤ (7731146107/5000000000) := SI_step 30 hI30 hi31 (by norm_num)
  have hL32 := logb32
  have hp32 : (702371/4194304) ≤ (((32:ℕ)):ℝ)^(-σ) ∧ (((32:ℕ)):ℝ)^(-σ) ≤ (1423891/8388608) := rpow_mid 32 (by norm_num) rp183 rp184 h1 h2
  have hx32 : (4326337/1048576) ≤ t * Real.log (((32:ℕ)):ℝ) ∧ t * Real.log (((32:ℕ)):ℝ) ≤ (4343871/1048576) := imul_nn (4326337/1048576) (4343871/1048576) hT hL32 (by norm_num)
  have hd32 := dtrig _ (8467/2048) (8767/1048576) (by norm_num) hx32
  have hc32 : (-5534456047/10000000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ≤ (-1078844253/2000000000) := cos_encl2 _ (8467/2048) (isub (-5534456047/10000000000) (-1078844253/2000000000) (imul_py (-5464434153/10000000000) (-5464243159/10000000000) pt90.1 hd32.1 (by norm_num)) (imul_nx (-35010947/5000000000) (35010947/5000000000) pt90.2 hd32.2 (by norm_num)) (by norm_num))
  have hs32 : (-8420647647/10000000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ≤ (-2082245039/2500000000) := sin_encl2 _ (8467/2048) (iadd (-8420647647/10000000000) (-2082245039/2500000000) (imul_py (-8374960263/10000000000) (-418733377/500000000) pt90.2 hd32.1 (by norm_num)) (imul_nx (-5710923/1250000000) (5710923/1250000000) pt90.1 hd32.2 (by norm_num)) (by norm_num))
  have hr32 : (-187884859/2000000000) ≤ rr 32 σ t ∧ rr 32 σ t ≤ (-9033071/100000000) := imul_px (-187884859/2000000000) (-9033071/100000000) hp32 hc32 (by norm_num)
  have hi32 : (-1429329443/10000000000) ≤ ii 32 σ t ∧ ii 32 σ t ≤ (-697378411/5000000000) := imul_px (-1429329443/10000000000) (-697378411/5000000000) hp32 hs32 (by norm_num)
  have hS32 : (-39592978167/10000000000) ≤ SR 32 σ t ∧ SR 32 σ t ≤ (-4809375417/1250000000) := SR_step 31 hS31 hr32 (by norm_num)
  have hI32 : (12911378491/10000000000) ≤ SI 32 σ t ∧ SI 32 σ t ≤ (439610481/312500000) := SI_step 31 hI31 hi32 (by norm_num)
  have hL33 := logb33
  have hp33 : (2765259/16777216) ≤ (((33:ℕ)):ℝ)^(-σ) ∧ (((33:ℕ)):ℝ)^(-σ) ≤ (2803291/16777216) := rpow_mid 33 (by norm_num) rp185 rp186 h1 h2
  have hx33 : (1091313/262144) ≤ t * Real.log (((33:ℕ)):ℝ) ∧ t * Real.log (((33:ℕ)):ℝ) ≤ (1095695/262144) := imul_nn (1091313/262144) (1095695/262144) hT hL33 (by norm_num)
  have hd33 := dtrig _ (8543/2048) (2191/262144) (by norm_num) hx33
  have hc33 : (-261079901/500000000) ≤ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ≤ (-634766217/1250000000) := cos_encl2 _ (8543/2048) (isub (-261079901/500000000) (-634766217/1250000000) (imul_py (-2574976909/5000000000) (-2574886969/5000000000) pt93.1 hd33.1 (by norm_num)) (imul_nx (-35822101/5000000000) (35822101/5000000000) pt93.2 hd33.2 (by norm_num)) (by norm_num))
  have hs33 : (-4307486421/5000000000) ≤ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ≤ (-8528586793/10000000000) := sin_encl2 _ (8543/2048) (iadd (-4307486421/5000000000) (-8528586793/10000000000) (imul_py (-8571929519/10000000000) (-2142907529/2500000000) pt93.2 hd33.1 (by norm_num)) (imul_nx (-43043323/10000000000) (43043323/10000000000) pt93.1 hd33.2 (by norm_num)) (by norm_num))
  have hr33 : (-17449449/200000000) ≤ rr 33 σ t ∧ rr 33 σ t ≤ (-836988923/10000000000) := imul_px (-17449449/200000000) (-836988923/10000000000) hp33 hc33 (by norm_num)
  have hi33 : (-1439468613/10000000000) ≤ ii 33 σ t ∧ ii 33 σ t ≤ (-1405701123/10000000000) := imul_px (-1439468613/10000000000) (-1405701123/10000000000) hp33 hs33 (by norm_num)
  have hS33 : (-40465450617/10000000000) ≤ SR 33 σ t ∧ SR 33 σ t ≤ (-39311992259/10000000000) := SR_step 32 hS32 hr33 (by norm_num)
  have hI33 : (5735954939/5000000000) ≤ SI 33 σ t ∧ SI 33 σ t ≤ (12661834269/10000000000) := SI_step 32 hI32 hi33 (by norm_num)
  have hL34 := logb34
  have hp34 : (2723019/16777216) ≤ (((34:ℕ)):ℝ)^(-σ) ∧ (((34:ℕ)):ℝ)^(-σ) ≤ (2760793/16777216) := rpow_mid 34 (by norm_num) rp187 rp188 h1 h2
  have hx34 : (2201261/524288) ≤ t * Real.log (((34:ℕ)):ℝ) ∧ t * Real.log (((34:ℕ)):ℝ) ≤ (2210131/524288) := imul_nn (2201261/524288) (2210131/524288) hT hL34 (by norm_num)
  have hd34 := dtrig _ (1077/256) (4435/524288) (by norm_num) hx34
  have hc34 : (-4915222021/10000000000) ≤ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ≤ (-2383507243/5000000000) := cos_encl2 _ (1077/256) (isub (-4915222021/10000000000) (-2383507243/5000000000) (imul_py (-4841204859/10000000000) (-151282239/312500000) pt96.1 hd34.1 (by norm_num)) (imul_nx (-37008581/5000000000) (37008581/5000000000) pt96.2 hd34.2 (by norm_num)) (by norm_num))
  have hs34 : (-8790965653/10000000000) ≤ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ≤ (-1741749641/2000000000) := sin_encl2 _ (1077/256) (iadd (-8790965653/10000000000) (-1741749641/2000000000) (imul_py (-8750013459/10000000000) (-8749700399/10000000000) pt96.2 hd34.1 (by norm_num)) (imul_nx (-20476097/5000000000) (20476097/5000000000) pt96.1 hd34.2 (by norm_num)) (by norm_num))
  have hr34 : (-404414849/5000000000) ≤ rr 34 σ t ∧ rr 34 σ t ≤ (-154741657/2000000000) := imul_px (-404414849/5000000000) (-154741657/2000000000) hp34 hc34 (by norm_num)
  have hi34 : (-1446606901/10000000000) ≤ ii 34 σ t ∧ ii 34 σ t ≤ (-1413469721/10000000000) := imul_px (-1446606901/10000000000) (-1413469721/10000000000) hp34 hs34 (by norm_num)
  have hS34 : (-8254856063/2000000000) ≤ SR 34 σ t ∧ SR 34 σ t ≤ (-626339071/156250000) := SR_step 33 hS33 hr34 (by norm_num)
  have hI34 : (10025302977/10000000000) ≤ SI 34 σ t ∧ SI 34 σ t ≤ (2812091137/2500000000) := SI_step 33 hI33 hi34 (by norm_num)
  have hL35 := logb35
  have hp35 : (1341311/8388608) ≤ (((35:ℕ)):ℝ)^(-σ) ∧ (((35:ℕ)):ℝ)^(-σ) ≤ (2720143/16777216) := rpow_mid 35 (by norm_num) rp189 rp190 h1 h2
  have hx35 : (1109569/262144) ≤ t * Real.log (((35:ℕ)):ℝ) ∧ t * Real.log (((35:ℕ)):ℝ) ≤ (1114047/262144) := imul_nn (1109569/262144) (1114047/262144) hT hL35 (by norm_num)
  have hd35 := dtrig _ (4343/1024) (2239/262144) (by norm_num) hx35
  have hc35 : (-1153866737/2500000000) ≤ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ≤ (-278943313/625000000) := cos_encl2 _ (4343/1024) (isub (-1153866737/2500000000) (-278943313/625000000) (imul_py (-2269681383/5000000000) (-453919719/1000000000) pt99.1 hd35.1 (by norm_num)) (imul_nx (-38052091/5000000000) (38052091/5000000000) pt99.2 hd35.2 (by norm_num)) (by norm_num))
  have hs35 : (-8949112687/10000000000) ≤ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ≤ (-8871245311/10000000000) := sin_encl2 _ (4343/1024) (iadd (-8949112687/10000000000) (-8871245311/10000000000) (imul_py (-8910341503/10000000000) (-1782003299/2000000000) pt99.2 hd35.1 (by norm_num)) (imul_nx (-2423199/625000000) (2423199/625000000) pt99.1 hd35.2 (by norm_num)) (by norm_num))
  have hr35 : (-748320229/10000000000) ≤ rr 35 σ t ∧ rr 35 σ t ≤ (-713633983/10000000000) := imul_px (-748320229/10000000000) (-713633983/10000000000) hp35 hc35 (by norm_num)
  have hi35 : (-290189579/2000000000) ≤ ii 35 σ t ∧ ii 35 σ t ≤ (-177310391/1250000000) := imul_px (-290189579/2000000000) (-177310391/1250000000) hp35 hs35 (by norm_num)
  have hS35 : (-1313206267/312500000) ≤ SR 35 σ t ∧ SR 35 σ t ≤ (-40799334527/10000000000) := SR_step 34 hS34 hr35 (by norm_num)
  have hI35 : (4287177541/5000000000) ≤ SI 35 σ t ∧ SI 35 σ t ≤ (491494071/500000000) := SI_step 34 hI34 hi35 (by norm_num)
  have hL36 := logb36
  have hp36 : (82623/524288) ≤ (((36:ℕ)):ℝ)^(-σ) ∧ (((36:ℕ)):ℝ)^(-σ) ≤ (670303/4194304) := rpow_mid 36 (by norm_num) rp191 rp192 h1 h2
  have hx36 : (4473623/1048576) ≤ t * Real.log (((36:ℕ)):ℝ) ∧ t * Real.log (((36:ℕ)):ℝ) ≤ (4491497/1048576) := imul_nn (4473623/1048576) (4491497/1048576) hT hL36 (by norm_num)
  have hd36 := dtrig _ (8755/2048) (8937/1048576) (by norm_num) hx36
  have hc36 : (-2156922197/5000000000) ≤ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ≤ (-4159284777/10000000000) := cos_encl2 _ (8755/2048) (isub (-2156922197/5000000000) (-4159284777/10000000000) (imul_py (-169465661/400000000) (-2118243823/5000000000) pt102.1 hd36.1 (by norm_num)) (imul_nx (-77202869/10000000000) (77202869/10000000000) pt102.2 hd36.2 (by norm_num)) (by norm_num))
  have hs36 : (-4547151147/5000000000) ≤ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ≤ (-9021755607/10000000000) := sin_encl2 _ (8755/2048) (iadd (-4547151147/5000000000) (-9021755607/10000000000) (imul_py (-9058193451/10000000000) (-181157289/200000000) pt102.2 hd36.1 (by norm_num)) (imul_nx (-36108843/10000000000) (36108843/10000000000) pt102.1 hd36.2 (by norm_num)) (by norm_num))
  have hr36 : (-21543971/312500000) ≤ rr 36 σ t ∧ rr 36 σ t ≤ (-65546529/1000000000) := imul_px (-21543971/312500000) (-65546529/1000000000) hp36 hc36 (by norm_num)
  have hi36 : (-1453384903/10000000000) ≤ ii 36 σ t ∧ ii 36 σ t ≤ (-1421746279/10000000000) := imul_px (-1453384903/10000000000) (-1421746279/10000000000) hp36 hs36 (by norm_num)
  have hS36 : (-667375119/156250000) ≤ SR 36 σ t ∧ SR 36 σ t ≤ (-41454799817/10000000000) := SR_step 35 hS35 hr36 (by norm_num)
  have hI36 : (7120970179/10000000000) ≤ SI 36 σ t ∧ SI 36 σ t ≤ (8408135141/10000000000) := SI_step 35 hI35 hi36 (by norm_num)
  have hL37 := logb37
  have hp37 : (2606847/16777216) ≤ (((37:ℕ)):ℝ)^(-σ) ∧ (((37:ℕ)):ℝ)^(-σ) ≤ (1321941/8388608) := rpow_mid 37 (by norm_num) rp193 rp194 h1 h2
  have hx37 : (2253945/524288) ≤ t * Real.log (((37:ℕ)):ℝ) ∧ t * Real.log (((37:ℕ)):ℝ) ≤ (2262919/524288) := imul_nn (2253945/524288) (2262919/524288) hT hL37 (by norm_num)
  have hd37 := dtrig _ (4411/1024) (4487/524288) (by norm_num) hx37
  have hc37 : (-2008378517/5000000000) ≤ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ≤ (-1929639417/5000000000) := cos_encl2 _ (4411/1024) (isub (-2008378517/5000000000) (-1929639417/5000000000) (imul_py (-787618009/2000000000) (-3937945823/10000000000) pt105.1 hd37.1 (by norm_num)) (imul_nx (-78666989/10000000000) (78666989/10000000000) pt105.2 hd37.2 (by norm_num)) (by norm_num))
  have hs37 : (-9225626163/10000000000) ≤ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ≤ (-9157883033/10000000000) := sin_encl2 _ (4411/1024) (iadd (-9225626163/10000000000) (-9157883033/10000000000) (imul_py (-287247591/312500000) (-2297896571/2500000000) pt105.2 hd37.1 (by norm_num)) (imul_nx (-33703251/10000000000) (33703251/10000000000) pt105.1 hd37.2 (by norm_num)) (by norm_num))
  have hr37 : (-158247823/2500000000) ≤ rr 37 σ t ∧ rr 37 σ t ≤ (-149913869/2500000000) := imul_px (-158247823/2500000000) (-149913869/2500000000) hp37 hc37 (by norm_num)
  have hi37 : (-363461181/2500000000) ≤ ii 37 σ t ∧ ii 37 σ t ≤ (-444673/3125000) := imul_px (-363461181/2500000000) (-444673/3125000) hp37 hs37 (by norm_num)
  have hS37 : (-10836249727/2500000000) ≤ SR 37 σ t ∧ SR 37 σ t ≤ (-42054455293/10000000000) := SR_step 36 hS36 hr37 (by norm_num)
  have hI37 : (1133425091/2000000000) ≤ SI 37 σ t ∧ SI 37 σ t ≤ (6985181541/10000000000) := SI_step 36 hI36 hi37 (by norm_num)
  have hL38 := logb38
  have hp38 : (1285623/8388608) ≤ (((38:ℕ)):ℝ)^(-σ) ∧ (((38:ℕ)):ℝ)^(-σ) ≤ (2608047/16777216) := rpow_mid 38 (by norm_num) rp195 rp196 h1 h2
  have hx38 : (141907/32768) ≤ t * Real.log (((38:ℕ)):ℝ) ∧ t * Real.log (((38:ℕ)):ℝ) ≤ (142477/32768) := imul_nn (141907/32768) (142477/32768) hT hL38 (by norm_num)
  have hd38 := dtrig _ (8887/2048) (285/32768) (by norm_num) hx38
  have hc38 : (-1862706689/5000000000) ≤ Real.cos (t * Real.log (((38:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((38:ℕ)):ℝ)) ≤ (-356328857/1000000000) := cos_encl2 _ (8887/2048) (isub (-1862706689/5000000000) (-356328857/1000000000) (imul_py (-3644419897/10000000000) (-3644282051/10000000000) pt108.1 hd38.1 (by norm_num)) (imul_nx (-80993481/10000000000) (80993481/10000000000) pt108.2 hd38.2 (by norm_num)) (by norm_num))
  have hs38 : (-2335989577/2500000000) ≤ Real.sin (t * Real.log (((38:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((38:ℕ)):ℝ)) ≤ (-928021133/1000000000) := sin_encl2 _ (8887/2048) (iadd (-2335989577/2500000000) (-928021133/1000000000) (imul_py (-931226093/1000000000) (-2327977177/2500000000) pt108.2 hd38.1 (by norm_num)) (imul_nx (-15848689/5000000000) (15848689/5000000000) pt108.1 hd38.2 (by norm_num)) (by norm_num))
  have hr38 : (-579121899/10000000000) ≤ rr 38 σ t ∧ rr 38 σ t ≤ (-68262901/1250000000) := imul_px (-579121899/10000000000) (-68262901/1250000000) hp38 hc38 (by norm_num)
  have hi38 : (-181566793/1250000000) ≤ ii 38 σ t ∧ ii 38 σ t ≤ (-56890741/400000000) := imul_px (-181566793/1250000000) (-56890741/400000000) hp38 hs38 (by norm_num)
  have hS38 : (-43924120807/10000000000) ≤ SR 38 σ t ∧ SR 38 σ t ≤ (-42600558501/10000000000) := SR_step 37 hS37 hr38 (by norm_num)
  have hI38 : (4214591111/10000000000) ≤ SI 38 σ t ∧ SI 38 σ t ≤ (695364127/1250000000) := SI_step 37 hI37 hi38 (by norm_num)
  have e1 := imul_nx (20634645523/10000000000) (21447324613/10000000000) hM hS38 (by norm_num)
  have e2 := imul_nn (5017997541/10000000000) (1329883893/2000000000) hT hI38 (by norm_num)
  have e3 := icmul (-11003316081/5000000000) (-1296995119/625000000) (((38:ℕ)):ℝ) (by positivity) hr38 (by norm_num)
  have hPR : (1823005451/5000000000) ≤ PRe 38 σ t ∧ PRe 38 σ t ≤ (3672411087/5000000000) := iadd (1823005451/5000000000) (3672411087/5000000000) (iadd (3206580383/1250000000) (14048372039/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-52503050653/10000000000) (-10144257993/2000000000) hT hS38 (by norm_num)
  have f2 := imul_py (-1358133061/5000000000) (-2041442569/10000000000) hM hI38 (by norm_num)
  have f3 := icmul (-3449769067/625000000) (-1080924079/200000000) (((38:ℕ)):ℝ) (by positivity) hi38 (by norm_num)
  have hPI : (1792297933/5000000000) ≤ PIm 38 σ t ∧ PIm 38 σ t ≤ (7191281229/10000000000) := isub (1792297933/5000000000) (7191281229/10000000000) (isub (-12615402021/2500000000) (-48005023843/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1823005451/5000000000)^2 ≤ PRe 38 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1792297933/5000000000)^2 ≤ PIm 38 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 38 σ t (131/256) (33/64) (153/128) (2608047/16777216) (1823005451/5000000000) (1792297933/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp38.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx2 (σ t : ℝ) (h1 : (65/128) ≤ σ) (h2 : σ ≤ (131/256)) (h3 : (153/128) ≤ t) (h4 : t ≤ (6/5)) : ZC σ t := by
  refine ⟨44, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (153/128) ≤ t ∧ t ≤ (6/5) := ⟨h3, h4⟩
  have hM : (-63/128) ≤ σ - 1 ∧ σ - 1 ≤ (-125/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2941827/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11799217/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (868619/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (872181/1048576) := imul_nn (868619/1048576) (872181/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (425/512) (1781/1048576) (by norm_num) hx2
  have hc2 : (6735636721/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (845089461/1250000000) := cos_encl2 _ (425/512) (isub (6735636721/10000000000) (845089461/1250000000) (imul_nn (6748171337/10000000000) (421761317/625000000) pt197.1 hd2.1 (by norm_num)) (imul_px (-1566827/1250000000) (1566827/1250000000) pt197.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1473673709/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (7391302681/10000000000) := sin_encl2 _ (425/512) (iadd (1473673709/2000000000) (7391302681/10000000000) (imul_nn (737983029/1000000000) (922480117/1250000000) pt197.2 hd2.1 (by norm_num)) (imul_px (-2292349/2000000000) (2292349/2000000000) pt197.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4724282733/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1188682787/2500000000) := imul_nn (4724282733/10000000000) (1188682787/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (5168072111/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (10396431/20000000) := imul_nn (5168072111/10000000000) (10396431/20000000) hp2 hs2 (by norm_num)
  have hS2 : (14724282733/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3688682787/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (5168072111/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (10396431/20000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4781211/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (300111/524288) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (688487/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (691353/524288) := imul_nn (688487/524288) (691353/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2695/2048) (1433/524288) (by norm_num) hx3
  have hc3 : (2494818257/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (636931573/2500000000) := cos_encl2 _ (2695/2048) (isub (2494818257/10000000000) (636931573/2500000000) (imul_nn (504253513/2000000000) (315159623/1250000000) pt198.1 hd3.1 (by norm_num)) (imul_px (-6612327/2500000000) (6612327/2500000000) pt198.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4835006171/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4841915477/5000000000) := sin_encl2 _ (2695/2048) (iadd (4835006171/5000000000) (4841915477/5000000000) (imul_nn (4838451787/5000000000) (4838469861/5000000000) pt198.2 hd3.1 (by norm_num)) (imul_px (-215351/312500000) (215351/312500000) pt198.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (284391701/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (182295009/1250000000) := imul_nn (284391701/2000000000) (182295009/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (2755783163/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5543182739/10000000000) := imul_nn (2755783163/5000000000) (5543182739/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (8073120619/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (810654561/500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (10679638437/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10741398239/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2063357/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8298249/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (868619/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (872181/524288) := imul_nn (868619/524288) (872181/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (425/256) (1781/524288) (by norm_num) hx4
  have hc4 : (-231561197/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-429285477/5000000000) := cos_encl2 _ (425/256) (isub (-231561197/2500000000) (-429285477/5000000000) (imul_py (-446205223/5000000000) (-55775331/625000000) pt199.1 hd4.1 (by norm_num)) (imul_px (-16917171/5000000000) (16917171/5000000000) pt199.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (1991402321/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (996313209/1000000000) := sin_encl2 _ (425/256) (iadd (1991402321/2000000000) (996313209/1000000000) (imul_nn (9960043113/10000000000) (4980050291/5000000000) pt199.2 hd4.1 (by norm_num)) (imul_nx (-757877/2500000000) (757877/2500000000) pt199.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-45813381/1000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-84473533/2000000000) := imul_px (-45813381/1000000000) (-84473533/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (612284827/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (307994153/625000000) := imul_nn (612284827/1250000000) (307994153/625000000) hp4 hs4 (by norm_num)
  have hS4 : (3922026857/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3158144711/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (15577917053/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (15669304687/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1840703/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1852313/4194304) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1008615/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1012761/524288) := imul_nn (1008615/524288) (1012761/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (987/512) (2073/524288) (by norm_num) hx5
  have hc5 : (-3531116371/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-27655957/80000000) := cos_encl2 _ (987/512) (isub (-3531116371/10000000000) (-27655957/80000000) (imul_py (-698813831/2000000000) (-3494041841/10000000000) pt200.1 hd5.1 (by norm_num)) (imul_px (-2315451/625000000) (2315451/625000000) pt200.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4677911127/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9383526133/10000000000) := sin_encl2 _ (987/512) (iadd (4677911127/5000000000) (9383526133/10000000000) (imul_nn (2342409393/2500000000) (1873942163/2000000000) pt200.2 hd5.1 (by norm_num)) (imul_nx (-6907659/5000000000) (6907659/5000000000) pt200.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-1559432211/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-758564517/5000000000) := imul_px (-1559432211/10000000000) (-758564517/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (4105875513/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (82880151/200000000) := imul_nn (4105875513/10000000000) (82880151/200000000) hp5 hs5 (by norm_num)
  have hS5 : (14128675217/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (14273594521/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (9841896283/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19813312237/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6706951/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6754063/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (561437/262144) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (563683/262144) := imul_nn (561437/262144) (563683/262144) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4395/2048) (1123/262144) (by norm_num) hx6
  have hc6 : (-219038791/400000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2702014381/5000000000) := cos_encl2 _ (4395/2048) (isub (-219038791/400000000) (-2702014381/5000000000) (imul_py (-1360006057/2500000000) (-5439974309/10000000000) pt201.1 hd6.1 (by norm_num)) (imul_px (-35945547/10000000000) (35945547/10000000000) pt201.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (130741483/156250000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (8414141003/10000000000) := sin_encl2 _ (4395/2048) (iadd (130741483/156250000) (8414141003/10000000000) (imul_nn (419537973/500000000) (1678167291/2000000000) pt201.2 hd6.1 (by norm_num)) (imul_nx (-5826137/2500000000) (5826137/2500000000) pt201.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-2204480461/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-2160343891/10000000000) := imul_px (-2204480461/10000000000) (-2160343891/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (1672509613/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (846827603/2500000000) := imul_nn (1672509613/5000000000) (846827603/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (2981048689/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1211325063/1000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (1439300737/625000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (23200622649/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6198223/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3122761/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (2438957/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2448595/1048576) := imul_nn (2438957/1048576) (2448595/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4773/2048) (4819/1048576) (by norm_num) hx7
  have hc7 : (-69208667/100000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-6854156009/10000000000) := cos_encl2 _ (4773/2048) (isub (-69208667/100000000) (-6854156009/10000000000) (imul_py (-6887547723/10000000000) (-3443737493/5000000000) pt202.1 hd7.1 (by norm_num)) (imul_px (-33318977/10000000000) (33318977/10000000000) pt202.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (7218213831/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (7281597381/10000000000) := sin_encl2 _ (4773/2048) (iadd (7218213831/10000000000) (7281597381/10000000000) (imul_nn (1812466831/2500000000) (453121493/625000000) pt202.2 hd7.1 (by norm_num)) (imul_nx (-31653493/10000000000) (31653493/10000000000) pt202.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-40255883/156250000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-9891481/39062500) := imul_px (-40255883/156250000) (-9891481/39062500) hp7 hc7 (by norm_num)
  have hi7 : (2666717707/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (16941643/62500000) := imul_nn (2666717707/10000000000) (16941643/62500000) hp7 hs7 (by norm_num)
  have hS7 : (2336954561/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (4790515747/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (25695529499/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (25911285529/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5788841/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5836059/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (2605857/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2616543/1048576) := imul_nn (2605857/1048576) (2616543/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (1275/512) (5343/1048576) (by norm_num) hx8
  have hc8 : (-7983502761/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7921615053/10000000000) := cos_encl2 _ (1275/512) (isub (-7983502761/10000000000) (-7921615053/10000000000) (imul_py (-248519079/312500000) (-3976253643/5000000000) pt203.1 hd8.1 (by norm_num)) (imul_px (-30892233/10000000000) (30892233/10000000000) pt203.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3011035209/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (6103193891/10000000000) := sin_encl2 _ (1275/512) (iadd (3011035209/5000000000) (6103193891/10000000000) (imul_nn (6062592801/10000000000) (1515667877/2500000000) pt203.2 hd8.1 (by norm_num)) (imul_nx (-40522383/10000000000) (40522383/10000000000) pt203.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1388555561/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2733288407/10000000000) := imul_px (-1388555561/5000000000) (-2733288407/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (415573217/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2123033979/10000000000) := imul_nn (415573217/2000000000) (2123033979/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (3285353561/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (6847743087/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (216979653/78125000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (7008579877/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1362561/4194304) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5497229/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (2753587/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2764749/1048576) := imul_nn (2753587/1048576) (2764749/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5389/2048) (5581/1048576) (by norm_num) hx9
  have hc9 : (-1750448639/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8700130791/10000000000) := cos_encl2 _ (5389/2048) (isub (-1750448639/2000000000) (-8700130791/10000000000) (imul_py (-4363124397/5000000000) (-1090765649/1250000000) pt204.1 hd9.1 (by norm_num)) (imul_px (-25994401/10000000000) (25994401/10000000000) pt204.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (2418698133/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (4930355603/10000000000) := sin_encl2 _ (5389/2048) (iadd (2418698133/5000000000) (4930355603/10000000000) (imul_nn (976768269/2000000000) (1220977631/2500000000) pt204.2 hd9.1 (by norm_num)) (imul_nx (-46445079/10000000000) (46445079/10000000000) pt204.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2867763347/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2826323249/10000000000) := imul_px (-2867763347/10000000000) (-2826323249/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (1571475861/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (8077411/50000000) := imul_nn (1571475861/10000000000) (8077411/50000000) hp9 hs9 (by norm_num)
  have hS9 : (148117751/400000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2010709919/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (5868974289/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (7412450427/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5164175/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2605419/8388608) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (721501/262144) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (724387/262144) := imul_nn (721501/262144) (724387/262144) hT hL10 (by norm_num)
  have hd10 := dtrig _ (353/128) (1443/262144) (by norm_num) hx10
  have hc10 : (-9293169487/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-9251807379/10000000000) := cos_encl2 _ (353/128) (isub (-9293169487/10000000000) (-9251807379/10000000000) (imul_py (-370902347/400000000) (-9272418191/10000000000) pt205.1 hd10.1 (by norm_num)) (imul_px (-5152703/2500000000) (5152703/2500000000) pt205.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (3693184527/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1897662431/5000000000) := sin_encl2 _ (353/128) (iadd (3693184527/10000000000) (1897662431/5000000000) (imul_nn (374422633/1000000000) (3744283059/10000000000) pt205.2 hd10.1 (by norm_num)) (imul_nx (-51041803/10000000000) (51041803/10000000000) pt205.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2886366887/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2847787879/10000000000) := imul_px (-2886366887/10000000000) (-2847787879/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (568397379/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1178790511/10000000000) := imul_nn (568397379/5000000000) (1178790511/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (102072111/1250000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1173631959/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (30481666203/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (30828592219/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4918351/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4964641/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (375683/131072) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (377213/131072) := imul_nn (375683/131072) (377213/131072) hT hL11 (by norm_num)
  have hd11 := dtrig _ (2941/1024) (765/131072) (by norm_num) hx11
  have hc11 : (-4827261403/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-9623276881/10000000000) := cos_encl2 _ (2941/1024) (isub (-4827261403/5000000000) (-9623276881/10000000000) (imul_py (-9638981931/10000000000) (-2409704439/2500000000) pt206.1 hd11.1 (by norm_num)) (imul_px (-124327/80000000) (124327/80000000) pt206.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (2606407381/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2718968317/10000000000) := sin_encl2 _ (2941/1024) (iadd (2606407381/10000000000) (2718968317/10000000000) (imul_nn (665666293/2500000000) (1331355263/5000000000) pt206.2 hd11.1 (by norm_num)) (imul_nx (-56257791/10000000000) (56257791/10000000000) pt206.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-71423113/250000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2821126787/10000000000) := imul_px (-71423113/250000000) (-2821126787/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (95510679/1250000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (804585313/10000000000) := imul_nn (95510679/1250000000) (804585313/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (-127521727/625000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (-411873707/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (6249150327/2000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (7908294383/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4704163/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1187513/4194304) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (1557261/524288) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1563379/524288) := imul_nn (1557261/524288) (1563379/524288) hT hL12 (by norm_num)
  have hd12 := dtrig _ (6095/2048) (3059/524288) (by norm_num) hx12
  have hc12 : (-9872943957/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-985354953/1000000000) := cos_encl2 _ (6095/2048) (isub (-9872943957/10000000000) (-985354953/1000000000) (imul_py (-9863330687/10000000000) (-24657907/25000000) pt207.1 hd12.1 (by norm_num)) (imul_px (-961327/1000000000) (961327/1000000000) pt207.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (1590060593/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1705185413/10000000000) := sin_encl2 _ (6095/2048) (iadd (1590060593/10000000000) (1705185413/10000000000) (imul_nn (82380449/500000000) (823818513/5000000000) pt207.2 hd12.1 (by norm_num)) (imul_nx (-57548387/10000000000) (57548387/10000000000) pt207.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2795278859/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2762836403/10000000000) := imul_px (-2795278859/10000000000) (-2762836403/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (445837033/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (482780897/10000000000) := imul_nn (445837033/10000000000) (482780897/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-4835626491/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-4410331231/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (7922897167/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (32115958429/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (282211/1048576) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2280425/8388608) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (1607265/524288) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1613727/524288) := imul_nn (1607265/524288) (1613727/524288) hT hL13 (by norm_num)
  have hd13 := dtrig _ (6291/2048) (3231/524288) (by norm_num) hx13
  have hc13 : (-1995987597/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1994230121/2000000000) := cos_encl2 _ (6291/2048) (isub (-1995987597/2000000000) (-1994230121/2000000000) (imul_py (-997563901/1000000000) (-498772479/500000000) pt208.1 hd13.1 (by norm_num)) (imul_px (-171959/400000000) (171959/400000000) pt208.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (39756033/625000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (75906239/1000000000) := sin_encl2 _ (6291/2048) (iadd (39756033/625000000) (75906239/1000000000) (imul_nn (139514567/2000000000) (697586083/10000000000) pt208.2 hd13.1 (by norm_num)) (imul_nx (-61476307/10000000000) (61476307/10000000000) pt208.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-1356512313/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1341804687/5000000000) := imul_px (-1356512313/5000000000) (-1341804687/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (85598677/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (8253979/400000000) := imul_nn (85598677/5000000000) (8253979/400000000) hp13 hs13 (by norm_num)
  have hS13 : (-7548651117/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1418788121/2000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (15931393011/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (505036061/156250000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1086837/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4392401/16777216) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14 : (3307649/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3320703/1048576) := imul_nn (3307649/1048576) (3320703/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (6473/2048) (6527/1048576) (by norm_num) hx14
  have hc14 : (-9999371023/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-199936113/200000000) := cos_encl2 _ (6473/2048) (isub (-9999371023/10000000000) (-199936113/200000000) (imul_py (-1999637037/2000000000) (-156218617/156250000) pt209.1 hd14.1 (by norm_num)) (imul_nx (-592919/5000000000) (592919/5000000000) pt209.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (-252742279/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-128268533/10000000000) := sin_encl2 _ (6473/2048) (iadd (-252742279/10000000000) (-128268533/10000000000) (imul_py (-47626813/2500000000) (-4762589/250000000) pt209.2 hd14.1 (by norm_num)) (imul_nx (-62235027/10000000000) (62235027/10000000000) pt209.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-2617910343/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-518078721/2000000000) := imul_px (-2617910343/10000000000) (-518078721/2000000000) hp14 hc14 (by norm_num)
  have hi14 : (-2646793/400000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-6647443/2000000000) := imul_px (-2646793/400000000) (-6647443/2000000000) hp14 hs14 (by norm_num)
  have hS14 : (-508328073/500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-968433421/1000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (31796616197/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (32289070689/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4196543/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (530147/2097152) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15 : (848473/262144) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (851879/262144) := imul_nn (848473/262144) (851879/262144) hT hL15 (by norm_num)
  have hd15 := dtrig _ (3321/1024) (1703/262144) (by norm_num) hx15
  have hc15 : (-9955047753/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-9941663471/10000000000) := cos_encl2 _ (3321/1024) (isub (-9955047753/10000000000) (-9941663471/10000000000) (imul_py (-4974230289/5000000000) (-4974125323/5000000000) pt210.1 hd15.1 (by norm_num)) (imul_nx (-263487/400000000) (263487/400000000) pt210.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (-215719597/2000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-949317641/10000000000) := sin_encl2 _ (3321/1024) (iadd (-215719597/2000000000) (-949317641/10000000000) (imul_py (-7921629/78125000) (-506973557/5000000000) pt210.2 hd15.1 (by norm_num)) (imul_nx (-64629473/10000000000) (64629473/10000000000) pt210.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-2516574241/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-248674263/1000000000) := imul_px (-2516574241/10000000000) (-248674263/1000000000) hp15 hc15 (by norm_num)
  have hi15 : (-34082859/1250000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-237456101/10000000000) := imul_px (-34082859/1250000000) (-237456101/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (-12683135701/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-304276921/250000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (1260958133/400000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (8012903647/2500000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4060213/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (4104431/16777216) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16 : (434387/131072) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (436141/131072) := imul_nn (434387/131072) (436141/131072) hT hL16 (by norm_num)
  have hd16 := dtrig _ (6801/2048) (877/131072) (by norm_num) hx16
  have hc16 : (-9851778229/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-4913852283/5000000000) := cos_encl2 _ (6801/2048) (isub (-9851778229/10000000000) (-4913852283/5000000000) (imul_py (-9839851529/10000000000) (-4919815633/5000000000) pt211.1 hd16.1 (by norm_num)) (imul_nx (-119267/100000000) (119267/100000000) pt211.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-462085657/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-858313123/5000000000) := sin_encl2 _ (6801/2048) (iadd (-462085657/2500000000) (-858313123/5000000000) (imul_py (-445626097/2500000000) (-891232243/5000000000) pt211.2 hd16.1 (by norm_num)) (imul_nx (-411489/62500000) (411489/62500000) pt211.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-2410170077/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-2378378739/10000000000) := imul_px (-2410170077/10000000000) (-2378378739/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (-452184367/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-207718259/5000000000) := imul_px (-452184367/10000000000) (-207718259/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (-7546652889/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-14549455579/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (15535884479/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (3163617807/1000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (984047/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1989999/8388608) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17 : (221923/65536) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (222813/65536) := imul_nn (221923/65536) (222813/65536) hT hL17 (by norm_num)
  have hd17 := dtrig _ (6949/2048) (445/65536) (by norm_num) hx17
  have hc17 : (-9702363643/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-9668348223/10000000000) := cos_encl2 _ (6949/2048) (isub (-9702363643/10000000000) (-9668348223/10000000000) (imul_py (-4842733787/5000000000) (-2421311073/2500000000) pt212.1 hd17.1 (by norm_num)) (imul_nx (-16896069/10000000000) (16896069/10000000000) pt212.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-31926027/125000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-2422493023/10000000000) := sin_encl2 _ (6949/2048) (iadd (-31926027/125000000) (-2422493023/10000000000) (imul_py (-1244158137/5000000000) (-2488258909/10000000000) pt212.2 hd17.1 (by norm_num)) (imul_nx (-32882943/5000000000) (32882943/5000000000) pt212.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-2301656479/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-567085091/2500000000) := imul_px (-2301656479/10000000000) (-567085091/2500000000) hp17 hc17 (by norm_num)
  have hi17 : (-37868477/625000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-142088353/2500000000) := imul_px (-37868477/625000000) (-142088353/2500000000) hp17 hs17 (by norm_num)
  have hS17 : (-17394962257/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-16817795943/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (15232936663/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (15533912329/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (1911363/8388608) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (483267/2097152) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18 : (1811361/524288) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1818719/524288) := imul_nn (1811361/524288) (1818719/524288) hT hL18 (by norm_num)
  have hd18 := dtrig _ (3545/1024) (3679/524288) (by norm_num) hx18
  have hc18 : (-594589851/625000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9469013997/10000000000) := cos_encl2 _ (3545/1024) (isub (-594589851/625000000) (-9469013997/10000000000) (imul_py (-4745671323/5000000000) (-9491108967/10000000000) pt213.1 hd18.1 (by norm_num)) (imul_nx (-2209497/1000000000) (2209497/1000000000) pt213.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-321531841/1000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-3082036809/10000000000) := sin_encl2 _ (3545/1024) (iadd (-321531841/1000000000) (-3082036809/10000000000) (imul_py (-3148716371/10000000000) (-24598741/78125000) pt213.2 hd18.1 (by norm_num)) (imul_nx (-66602039/10000000000) (66602039/10000000000) pt213.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-1096136679/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-215753591/1000000000) := imul_px (-1096136679/5000000000) (-215753591/1000000000) hp18 hc18 (by norm_num)
  have hi18 : (-740936891/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-140449789/2000000000) := imul_px (-740936891/10000000000) (-140449789/2000000000) hp18 hs18 (by norm_num)
  have hS18 : (-3917447123/2000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-18975331853/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (5944987287/2000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (30365575713/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3718411/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3761431/16777216) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19 : (1845183/524288) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (1852481/524288) := imul_nn (1845183/524288) (1852481/524288) hT hL19 (by norm_num)
  have hd19 := dtrig _ (3611/1024) (3649/524288) (by norm_num) hx19
  have hc19 : (-1161869363/1250000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9242482301/10000000000) := cos_encl2 _ (3611/1024) (isub (-1161869363/1250000000) (-9242482301/10000000000) (imul_py (-185376617/200000000) (-1853721271/2000000000) pt214.1 hd19.1 (by norm_num)) (imul_nx (-13062027/5000000000) (13062027/5000000000) pt214.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-3818011933/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-3688900467/10000000000) := sin_encl2 _ (3611/1024) (iadd (-3818011933/10000000000) (-3688900467/10000000000) (imul_py (-469187707/1250000000) (-469176343/1250000000) pt214.2 hd19.1 (by norm_num)) (imul_nx (-64510277/10000000000) (64510277/10000000000) pt214.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-2083917351/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-51211339/250000000) := imul_px (-2083917351/10000000000) (-51211339/250000000) hp19 hc19 (by norm_num)
  have hi19 : (-13374899/156250000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-51099241/625000000) := imul_px (-13374899/156250000) (-51099241/625000000) hp19 hs19 (by norm_num)
  have hS19 : (-10835576483/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-21023785413/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (28868942899/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (29547987857/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3622081/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3664721/16777216) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20 : (1877389/524288) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (1884787/524288) := imul_nn (1877389/524288) (1884787/524288) hT hL20 (by norm_num)
  have hd20 := dtrig _ (1837/512) (3699/524288) (by norm_num) hx20
  have hc20 : (-1810192897/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-561864667/625000000) := cos_encl2 _ (1837/512) (isub (-1810192897/2000000000) (-561864667/625000000) (imul_py (-9020511833/10000000000) (-2255071831/2500000000) pt215.1 hd20.1 (by norm_num)) (imul_nx (-7613163/2500000000) (7613163/2500000000) pt215.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-547491633/1250000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2126270557/5000000000) := sin_encl2 _ (1837/512) (iadd (-547491633/1250000000) (-2126270557/5000000000) (imul_py (-4316290803/10000000000) (-34529467/80000000) pt215.2 hd20.1 (by norm_num)) (imul_nx (-63642261/10000000000) (63642261/10000000000) pt215.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-988520969/5000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-24260513/125000000) := imul_px (-988520969/5000000000) (-24260513/125000000) hp20 hc20 (by norm_num)
  have hi20 : (-478364011/5000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-459046613/5000000000) := imul_px (-478364011/5000000000) (-459046613/5000000000) hp20 hs20 (by norm_num)
  have hS20 : (-2956024363/1250000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-22964626453/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (27912214877/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (28629894631/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3532769/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1787519/8388608) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21 : (3815931/1048576) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (3831301/1048576) := imul_nn (3815931/1048576) (3831301/1048576) hT hL21 (by norm_num)
  have hd21 := dtrig _ (1867/512) (7685/1048576) (by norm_num) hx21
  have hc21 : (-8787719793/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-2179145563/2500000000) := cos_encl2 _ (1867/512) (isub (-8787719793/10000000000) (-2179145563/2500000000) (imul_py (-8752268553/10000000000) (-2188008373/2500000000) pt216.1 hd21.1 (by norm_num)) (imul_nx (-886281/250000000) (886281/250000000) pt216.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-4901272013/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4772851573/10000000000) := sin_encl2 _ (1867/512) (iadd (-4901272013/10000000000) (-4772851573/10000000000) (imul_py (-4837126749/10000000000) (-4836996837/10000000000) pt216.2 hd21.1 (by norm_num)) (imul_nx (-4009079/625000000) (4009079/625000000) pt216.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-1872565281/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-367089171/2000000000) := imul_px (-1872565281/10000000000) (-367089171/2000000000) hp21 hc21 (by norm_num)
  have hi21 : (-261101629/2500000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-1005016689/10000000000) := imul_px (-261101629/2500000000) (-1005016689/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-5104152037/2000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-6200018077/2500000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (26867808361/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (13812438971/5000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3449663/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (1745787/8388608) := rpow_mid 22 (by norm_num) rp61 rp62 h1 h2
  have hx22 : (1937119/524288) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (1944865/524288) := imul_nn (1937119/524288) (1944865/524288) hT hL22 (by norm_num)
  have hd22 := dtrig _ (3791/1024) (3873/524288) (by norm_num) hx22
  have hc22 : (-2127217979/2500000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-8430092099/10000000000) := cos_encl2 _ (3791/1024) (isub (-2127217979/2500000000) (-8430092099/10000000000) (imul_py (-1693919511/2000000000) (-423468323/500000000) pt217.1 hd22.1 (by norm_num)) (imul_nx (-39274361/10000000000) (39274361/10000000000) pt217.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-107582727/200000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-5253858719/10000000000) := sin_encl2 _ (3791/1024) (iadd (-107582727/200000000) (-5253858719/10000000000) (imul_py (-5316570067/10000000000) (-2658212501/5000000000) pt217.2 hd22.1 (by norm_num)) (imul_nx (-62566283/10000000000) (62566283/10000000000) pt217.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-221351951/1250000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-1733361291/10000000000) := imul_px (-221351951/1250000000) (-1733361291/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-1119473733/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1080277087/10000000000) := imul_px (-1119473733/10000000000) (-1080277087/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-27291575793/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-26533433599/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (6437083657/2500000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (5308920171/2000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (210755/1048576) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (3413641/16777216) := rpow_mid 23 (by norm_num) rp64 rp65 h1 h2
  have hx23 : (3929953/1048576) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (3945631/1048576) := imul_nn (3929953/1048576) (3945631/1048576) hT hL23 (by norm_num)
  have hd23 := dtrig _ (7691/2048) (7839/1048576) (by norm_num) hx23
  have hc23 : (-8217834217/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-4065744939/5000000000) := cos_encl2 _ (7691/2048) (isub (-8217834217/10000000000) (-4065744939/5000000000) (imul_py (-8174776267/10000000000) (-2043636957/2500000000) pt218.1 hd23.1 (by norm_num)) (imul_nx (-861159/200000000) (861159/200000000) pt218.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-5820716971/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-569832917/1000000000) := sin_encl2 _ (7691/2048) (iadd (-5820716971/10000000000) (-569832917/1000000000) (imul_py (-1151920709/2000000000) (-1439860649/2500000000) pt218.2 hd23.1 (by norm_num)) (imul_nx (-30556713/5000000000) (30556713/5000000000) pt218.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-836036677/5000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-1634361409/10000000000) := imul_px (-836036677/5000000000) (-1634361409/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-592167321/5000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-1145316471/10000000000) := imul_px (-592167321/5000000000) (-1145316471/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (-28963649147/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-440121797/156250000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (12281999993/5000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (793727637/312500000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3299435/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (208791/1048576) := rpow_mid 24 (by norm_num) rp67 rp68 h1 h2
  have hx24 : (1991581/524288) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (1999459/524288) := imul_nn (1991581/524288) (1999459/524288) hT hL24 (by norm_num)
  have hd24 := dtrig _ (7795/2048) (3939/524288) (by norm_num) hx24
  have hc24 : (-7918217963/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (-782532799/1000000000) := cos_encl2 _ (7795/2048) (isub (-7918217963/10000000000) (-782532799/1000000000) (imul_py (-7871884061/10000000000) (-1967915473/2500000000) pt219.1 hd24.1 (by norm_num)) (imul_nx (-23166951/5000000000) (23166951/5000000000) pt219.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24 : (-778283461/1250000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (-1526952493/2500000000) := sin_encl2 _ (7795/2048) (iadd (-778283461/1250000000) (-1526952493/2500000000) (imul_py (-3083562929/5000000000) (-3083475901/5000000000) pt219.2 hd24.1 (by norm_num)) (imul_nx (-5914183/1000000000) (5914183/1000000000) pt219.1 hd24.2 (by norm_num)) (by norm_num))
  have hr24 : (-394166147/2500000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (-1538941923/10000000000) := imul_px (-394166147/2500000000) (-1538941923/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (-619882897/5000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (-1201171993/10000000000) := imul_px (-619882897/5000000000) (-1201171993/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (-6108062747/2000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (-29706736931/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (1457764637/625000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (24198112391/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (3231227/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (3272117/16777216) := rpow_mid 25 (by norm_num) rp70 rp71 h1 h2
  have hx25 : (1008549/262144) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (1012571/262144) := imul_nn (1008549/262144) (1012571/262144) hT hL25 (by norm_num)
  have hd25 := dtrig _ (7895/2048) (2011/262144) (by norm_num) hx25
  have hc25 : (-1522338731/2000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (-938883571/1250000000) := cos_encl2 _ (7895/2048) (isub (-1522338731/2000000000) (-938883571/1250000000) (imul_py (-189037309/250000000) (-7561269863/10000000000) pt220.1 hd25.1 (by norm_num)) (imul_nx (-10040259/2000000000) (10040259/2000000000) pt220.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25 : (-412624941/625000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (-3242896347/5000000000) := sin_encl2 _ (7895/2048) (iadd (-412624941/625000000) (-3242896347/5000000000) (imul_py (-3271996077/5000000000) (-1635949899/2500000000) pt220.2 hd25.1 (by norm_num)) (imul_nx (-29003451/5000000000) (29003451/5000000000) pt220.1 hd25.2 (by norm_num)) (by norm_num))
  have hr25 : (-371133569/2500000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (-723301397/5000000000) := imul_px (-371133569/2500000000) (-723301397/5000000000) hp25 hc25 (by norm_num)
  have hi25 : (-257522027/2000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (-1249138621/10000000000) := imul_px (-257522027/2000000000) (-1249138621/10000000000) hp25 hs25 (by norm_num)
  have hS25 : (-32024848011/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (-1246133589/400000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (22036624057/10000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (2294897377/1000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (3167023/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (400949/2097152) := rpow_mid 26 (by norm_num) rp73 rp74 h1 h2
  have hx26 : (4083149/1048576) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (4099635/1048576) := imul_nn (4083149/1048576) (4099635/1048576) hT hL26 (by norm_num)
  have hd26 := dtrig _ (7991/2048) (8243/1048576) (by norm_num) hx26
  have hc26 : (-7300721303/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-3596076661/5000000000) := cos_encl2 _ (7991/2048) (isub (-7300721303/10000000000) (-3596076661/5000000000) (imul_py (-1811637317/2500000000) (-7246325357/10000000000) pt221.1 hd26.1 (by norm_num)) (imul_nx (-10834407/2000000000) (10834407/2000000000) pt221.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26 : (-6948085313/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (-1366788029/2000000000) := sin_encl2 _ (7991/2048) (iadd (-6948085313/10000000000) (-1366788029/2000000000) (imul_py (-6891119193/10000000000) (-1378181253/2000000000) pt221.2 hd26.1 (by norm_num)) (imul_nx (-1424153/250000000) (1424153/250000000) pt221.1 hd26.2 (by norm_num)) (by norm_num))
  have hr26 : (-1395805791/10000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-135765761/1000000000) := imul_px (-1395805791/10000000000) (-135765761/1000000000) hp26 hc26 (by norm_num)
  have hi26 : (-4151207/31250000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (-645018983/5000000000) := imul_px (-4151207/31250000) (-645018983/5000000000) hp26 hs26 (by norm_num)
  have hS26 : (-16710326901/5000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (-6502199467/2000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (20708237817/10000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (5414733951/2500000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (1553223/8388608) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (196669/1048576) := rpow_mid 27 (by norm_num) rp76 rp77 h1 h2
  have hx27 : (4130893/1048576) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (4147123/1048576) := imul_nn (4130893/1048576) (4147123/1048576) hT hL27 (by norm_num)
  have hd27 := dtrig _ (2021/512) (8115/1048576) (by norm_num) hx27
  have hc27 : (-139641629/200000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-274809229/400000000) := cos_encl2 _ (2021/512) (isub (-139641629/200000000) (-274809229/400000000) (imul_py (-6926259797/10000000000) (-3463026189/5000000000) pt222.1 hd27.1 (by norm_num)) (imul_nx (-55821653/10000000000) (55821653/10000000000) pt222.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27 : (-1816643007/2500000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (-7159150443/10000000000) := sin_encl2 _ (2021/512) (iadd (-1816643007/2500000000) (-7159150443/10000000000) (imul_py (-3606484619/5000000000) (-7212753233/10000000000) pt222.2 hd27.1 (by norm_num)) (imul_nx (-5360279/1000000000) (5360279/1000000000) pt222.1 hd27.2 (by norm_num)) (by norm_num))
  have hr27 : (-1309546449/10000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-1272082373/10000000000) := imul_px (-1309546449/10000000000) (-1272082373/10000000000) hp27 hc27 (by norm_num)
  have hi27 : (-681452491/5000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (-1325578347/10000000000) := imul_px (-681452491/5000000000) (-1325578347/10000000000) hp27 hs27 (by norm_num)
  have hS27 : (-34730200251/10000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (-8445769927/2500000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (3869066567/2000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (20333357457/10000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (1524585/8388608) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (772281/4194304) := rpow_mid 28 (by norm_num) rp79 rp80 h1 h2
  have hx28 : (1044067/262144) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (1048221/262144) := imul_nn (1044067/262144) (1048221/262144) hT hL28 (by norm_num)
  have hd28 := dtrig _ (8173/2048) (2077/262144) (by norm_num) hx28
  have hc28 : (-6665844459/10000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-6546678339/10000000000) := cos_encl2 _ (8173/2048) (isub (-6665844459/10000000000) (-6546678339/10000000000) (imul_py (-165159127/250000000) (-3303078859/5000000000) pt223.1 hd28.1 (by norm_num)) (imul_nx (-59479379/10000000000) (59479379/10000000000) pt223.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28 : (-7559402439/10000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (-1863620169/2500000000) := sin_encl2 _ (8173/2048) (iadd (-7559402439/10000000000) (-1863620169/2500000000) (imul_py (-3753529687/5000000000) (-7506823741/10000000000) pt223.2 hd28.1 (by norm_num)) (imul_nx (-10468613/2000000000) (10468613/2000000000) pt223.1 hd28.2 (by norm_num)) (by norm_num))
  have hr28 : (-613678101/5000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-148728007/1250000000) := imul_px (-613678101/5000000000) (-148728007/1250000000) hp28 hc28 (by norm_num)
  have hi28 : (-695941791/5000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (-677406157/5000000000) := imul_px (-695941791/5000000000) (-677406157/5000000000) hp28 hs28 (by norm_num)
  have hS28 : (-35957556453/10000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (-8743225941/2500000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (17953449253/10000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (18978545143/10000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (2994905/16777216) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (758641/4194304) := rpow_mid 29 (by norm_num) rp82 rp83 h1 h2
  have hx29 : (4220177/1048576) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (4237039/1048576) := imul_nn (4220177/1048576) (4237039/1048576) hT hL29 (by norm_num)
  have hd29 := dtrig _ (8259/2048) (8431/1048576) (by norm_num) hx29
  have hc29 : (-634793273/1000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-3111328131/5000000000) := cos_encl2 _ (8259/2048) (isub (-634793273/1000000000) (-3111328131/5000000000) (imul_py (-3142698041/5000000000) (-628519291/1000000000) pt224.1 hd29.1 (by norm_num)) (imul_nx (-7817081/1250000000) (7817081/1250000000) pt224.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29 : (-7828313057/10000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (-7726987093/10000000000) := sin_encl2 _ (8259/2048) (iadd (-7828313057/10000000000) (-7726987093/10000000000) (imul_py (-7777775781/10000000000) (-7777524369/10000000000) pt224.2 hd29.1 (by norm_num)) (imul_nx (-12634319/2500000000) (12634319/2500000000) pt224.1 hd29.2 (by norm_num)) (by norm_num))
  have hr29 : (-1148176679/10000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-277701979/2500000000) := imul_px (-1148176679/10000000000) (-277701979/2500000000) hp29 hc29 (by norm_num)
  have hi29 : (-88496197/625000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (-1379346387/10000000000) := imul_px (-88496197/625000000) (-1379346387/10000000000) hp29 hs29 (by norm_num)
  have hS29 : (-9276433283/2500000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (-112761599/31250000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (16537510101/10000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (4399799689/2500000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (2943397/16777216) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (2982769/16777216) := rpow_mid 30 (by norm_num) rp85 rp86 h1 h2
  have hx30 : (4262511/1048576) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (4279697/1048576) := imul_nn (4262511/1048576) (4279697/1048576) hT hL30 (by norm_num)
  have hd30 := dtrig _ (4171/1024) (8593/1048576) (by norm_num) hx30
  have hc30 : (-188465049/312500000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-2949567769/5000000000) := cos_encl2 _ (4171/1024) (isub (-188465049/312500000) (-2949567769/5000000000) (imul_py (-5965108703/10000000000) (-5964908403/10000000000) pt225.1 hd30.1 (by norm_num)) (imul_nx (-13154573/2000000000) (13154573/2000000000) pt225.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30 : (-4037466791/5000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-7976896861/10000000000) := sin_encl2 _ (4171/1024) (iadd (-4037466791/5000000000) (-7976896861/10000000000) (imul_py (-8026049973/10000000000) (-802578047/1000000000) pt225.2 hd30.1 (by norm_num)) (imul_nx (-48883609/10000000000) (48883609/10000000000) pt225.1 hd30.2 (by norm_num)) (by norm_num))
  have hr30 : (-536105829/5000000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-1034945121/10000000000) := imul_px (-536105829/5000000000) (-1034945121/10000000000) hp30 hc30 (by norm_num)
  have hi30 : (-717808651/5000000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-1399467843/10000000000) := imul_px (-717808651/5000000000) (-1399467843/10000000000) hp30 hs30 (by norm_num)
  have hS30 : (-3817794479/1000000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-37118656801/10000000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (15101892799/10000000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (16199730913/10000000000) := SI_step 29 hI29 hi30 (by norm_num)
  have hL31 := logb31
  have hp31 : (1447211/8388608) ≤ (((31:ℕ)):ℝ)^(-σ) ∧ (((31:ℕ)):ℝ)^(-σ) ≤ (1466757/8388608) := rpow_mid 31 (by norm_num) rp88 rp89 h1 h2
  have hx31 : (4304077/1048576) ≤ t * Real.log (((31:ℕ)):ℝ) ∧ t * Real.log (((31:ℕ)):ℝ) ≤ (4321075/1048576) := imul_nn (4304077/1048576) (4321075/1048576) hT hL31 (by norm_num)
  have hd31 := dtrig _ (8423/2048) (8499/1048576) (by norm_num) hx31
  have hc31 : (-1427501061/2500000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ≤ (-278799521/500000000) := cos_encl2 _ (8423/2048) (isub (-1427501061/2500000000) (-278799521/500000000) (imul_py (-2821545007/5000000000) (-112858093/200000000) pt226.1 hd31.1 (by norm_num)) (imul_nx (-6691423/1000000000) (6691423/1000000000) pt226.2 hd31.2 (by norm_num)) (by norm_num))
  have hs31 : (-415068769/500000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ≤ (-8209626571/10000000000) := sin_encl2 _ (8423/2048) (iadd (-415068769/500000000) (-8209626571/10000000000) (imul_py (-4127818283/5000000000) (-1651073077/2000000000) pt226.2 hd31.1 (by norm_num)) (imul_nx (-22869407/5000000000) (22869407/5000000000) pt226.1 hd31.2 (by norm_num)) (by norm_num))
  have hr31 : (-199680059/2000000000) ≤ rr 31 σ t ∧ rr 31 σ t ≤ (-120246927/1250000000) := imul_px (-199680059/2000000000) (-120246927/1250000000) hp31 hc31 (by norm_num)
  have hi31 : (-362876071/2500000000) ≤ ii 31 σ t ∧ ii 31 σ t ≤ (-283266589/2000000000) := imul_px (-362876071/2500000000) (-283266589/2000000000) hp31 hs31 (by norm_num)
  have hS31 : (-7835269017/2000000000) ≤ SR 31 σ t ∧ SR 31 σ t ≤ (-38080632217/10000000000) := SR_step 30 hS30 hr31 (by norm_num)
  have hI31 : (2730077703/2000000000) ≤ SI 31 σ t ∧ SI 31 σ t ≤ (923962373/625000000) := SI_step 30 hI30 hi31 (by norm_num)
  have hL32 := logb32
  have hp32 : (2847777/16777216) ≤ (((32:ℕ)):ℝ)^(-σ) ∧ (((32:ℕ)):ℝ)^(-σ) ≤ (1443299/8388608) := rpow_mid 32 (by norm_num) rp91 rp92 h1 h2
  have hx32 : (2171935/524288) ≤ t * Real.log (((32:ℕ)):ℝ) ∧ t * Real.log (((32:ℕ)):ℝ) ≤ (2180577/524288) := imul_nn (2171935/524288) (2180577/524288) hT hL32 (by norm_num)
  have hd32 := dtrig _ (8501/2048) (4321/524288) (by norm_num) hx32
  have hc32 : (-5394411741/10000000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ≤ (-5254707617/10000000000) := cos_encl2 _ (8501/2048) (isub (-5394411741/10000000000) (-5254707617/10000000000) (imul_py (-5324650099/10000000000) (-5324469259/10000000000) pt227.1 hd32.1 (by norm_num)) (imul_nx (-34880821/5000000000) (34880821/5000000000) pt227.2 hd32.2 (by norm_num)) (by norm_num))
  have hs32 : (-8508404069/10000000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ≤ (-6736279/8000000) := sin_encl2 _ (8501/2048) (iadd (-8508404069/10000000000) (-6736279/8000000) (imul_py (-2116130037/2500000000) (-8464232671/10000000000) pt227.2 hd32.1 (by norm_num)) (imul_nx (-43883921/10000000000) (43883921/10000000000) pt227.1 hd32.2 (by norm_num)) (by norm_num))
  have hr32 : (-58008351/625000000) ≤ rr 32 σ t ∧ rr 32 σ t ≤ (-44596897/500000000) := imul_px (-58008351/625000000) (-44596897/500000000) hp32 hc32 (by norm_num)
  have hi32 : (-1463910471/10000000000) ≤ ii 32 σ t ∧ ii 32 σ t ≤ (-714638099/5000000000) := imul_px (-1463910471/10000000000) (-714638099/5000000000) hp32 hs32 (by norm_num)
  have hS32 : (-40104478701/10000000000) ≤ SR 32 σ t ∧ SR 32 σ t ≤ (-38972570157/10000000000) := SR_step 31 hS31 hr32 (by norm_num)
  have hI32 : (3046619511/2500000000) ≤ SI 32 σ t ∧ SI 32 σ t ≤ (1335412177/1000000000) := SI_step 31 hI31 hi32 (by norm_num)
  have hL33 := logb33
  have hp33 : (1401643/8388608) ≤ (((33:ℕ)):ℝ)^(-σ) ∧ (((33:ℕ)):ℝ)^(-σ) ≤ (1420921/8388608) := rpow_mid 33 (by norm_num) rp94 rp95 h1 h2
  have hx33 : (4382199/1048576) ≤ t * Real.log (((33:ℕ)):ℝ) ∧ t * Real.log (((33:ℕ)):ℝ) ≤ (4399625/1048576) := imul_nn (4382199/1048576) (4399625/1048576) hT hL33 (by norm_num)
  have hd33 := dtrig _ (67/16) (8713/1048576) (by norm_num) hx33
  have hc33 : (-63538461/125000000) ≤ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ≤ (-4939088793/10000000000) := cos_encl2 _ (67/16) (isub (-63538461/125000000) (-4939088793/10000000000) (imul_py (-5011169337/10000000000) (-313187271/625000000) pt228.1 hd33.1 (by norm_num)) (imul_nx (-71907543/10000000000) (71907543/10000000000) pt228.2 hd33.2 (by norm_num)) (by norm_num))
  have hs33 : (-108692943/125000000) ≤ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ≤ (-4305928711/5000000000) := sin_encl2 _ (67/16) (iadd (-108692943/125000000) (-4305928711/5000000000) (imul_py (-270431119/312500000) (-4326748527/5000000000) pt228.2 hd33.1 (by norm_num)) (imul_nx (-2602477/625000000) (2602477/625000000) pt228.1 hd33.2 (by norm_num)) (by norm_num))
  have hr33 : (-861007057/10000000000) ≤ rr 33 σ t ∧ rr 33 σ t ≤ (-412633373/5000000000) := imul_px (-861007057/10000000000) (-412633373/5000000000) hp33 hc33 (by norm_num)
  have hi33 : (-58915743/400000000) ≤ ii 33 σ t ∧ ii 33 σ t ≤ (-359736373/2500000000) := imul_px (-58915743/400000000) (-359736373/2500000000) hp33 hs33 (by norm_num)
  have hS33 : (-20482742879/5000000000) ≤ SR 33 σ t ∧ SR 33 σ t ≤ (-39797836903/10000000000) := SR_step 32 hS32 hr33 (by norm_num)
  have hI33 : (10713584469/10000000000) ≤ SI 33 σ t ∧ SI 33 σ t ≤ (5957588139/5000000000) := SI_step 32 hI32 hi33 (by norm_num)
  have hL34 := logb34
  have hp34 : (690197/4194304) ≤ (((34:ℕ)):ℝ)^(-σ) ∧ (((34:ℕ)):ℝ)^(-σ) ≤ (2799085/16777216) := rpow_mid 34 (by norm_num) rp97 rp98 h1 h2
  have hx34 : (4419387/1048576) ≤ t * Real.log (((34:ℕ)):ℝ) ∧ t * Real.log (((34:ℕ)):ℝ) ≤ (4437189/1048576) := imul_nn (4419387/1048576) (4437189/1048576) hT hL34 (by norm_num)
  have hd34 := dtrig _ (8649/2048) (8901/1048576) (by norm_num) hx34
  have hc34 : (-2387259711/5000000000) ≤ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ≤ (-4624493389/10000000000) := cos_encl2 _ (8649/2048) (isub (-2387259711/5000000000) (-4624493389/10000000000) (imul_py (-2349795533/5000000000) (-939884349/2000000000) pt229.1 hd34.1 (by norm_num)) (imul_nx (-18732089/2500000000) (18732089/2500000000) pt229.2 hd34.2 (by norm_num)) (by norm_num))
  have hs34 : (-4433387547/5000000000) ≤ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ≤ (-137291729/156250000) := sin_encl2 _ (8649/2048) (iadd (-4433387547/5000000000) (-137291729/156250000) (imul_py (-4413440943/5000000000) (-1103320483/1250000000) pt229.2 hd34.1 (by norm_num)) (imul_nx (-4986651/1250000000) (4986651/1250000000) pt229.1 hd34.2 (by norm_num)) (by norm_num))
  have hr34 : (-398286751/5000000000) ≤ rr 34 σ t ∧ rr 34 σ t ≤ (-760987153/10000000000) := imul_px (-398286751/5000000000) (-760987153/10000000000) hp34 hc34 (by norm_num)
  have hi34 : (-295863833/2000000000) ≤ ii 34 σ t ∧ ii 34 σ t ≤ (-722948757/5000000000) := imul_px (-295863833/2000000000) (-722948757/5000000000) hp34 hs34 (by norm_num)
  have hS34 : (-2088102963/500000000) ≤ SR 34 σ t ∧ SR 34 σ t ≤ (-5069853007/1250000000) := SR_step 33 hS33 hr34 (by norm_num)
  have hI34 : (1154283163/1250000000) ≤ SI 34 σ t ∧ SI 34 σ t ≤ (2617319691/2500000000) := SI_step 33 hI33 hi34 (by norm_num)
  have hL35 := logb35
  have hp35 : (1360069/8388608) ≤ (((35:ℕ)):ℝ)^(-σ) ∧ (((35:ℕ)):ℝ)^(-σ) ≤ (344773/2097152) := rpow_mid 35 (by norm_num) rp100 rp101 h1 h2
  have hx35 : (4456187/1048576) ≤ t * Real.log (((35:ℕ)):ℝ) ∧ t * Real.log (((35:ℕ)):ℝ) ≤ (4474117/1048576) := imul_nn (4456187/1048576) (4474117/1048576) hT hL35 (by norm_num)
  have hd35 := dtrig _ (8721/2048) (8965/1048576) (by norm_num) hx35
  have hc35 : (-1115815931/2500000000) ≤ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ≤ (-4309437879/10000000000) := cos_encl2 _ (8721/2048) (isub (-1115815931/2500000000) (-4309437879/10000000000) (imul_py (-4386430961/10000000000) (-2193135321/5000000000) pt230.1 hd35.1 (by norm_num)) (imul_nx (-76832763/10000000000) (76832763/10000000000) pt230.2 hd35.2 (by norm_num)) (by norm_num))
  have hs35 : (-2256029049/2500000000) ≤ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ≤ (-2237195623/2500000000) := sin_encl2 _ (8721/2048) (iadd (-2256029049/2500000000) (-2237195623/2500000000) (imul_py (-8986613569/10000000000) (-8986285119/10000000000) pt230.2 hd35.1 (by norm_num)) (imul_nx (-37502627/10000000000) (37502627/10000000000) pt230.1 hd35.2 (by norm_num)) (by norm_num))
  have hr35 : (-366881567/5000000000) ≤ rr 35 σ t ∧ rr 35 σ t ≤ (-174675371/2500000000) := imul_px (-366881567/5000000000) (-174675371/2500000000) hp35 hc35 (by norm_num)
  have hi35 : (-296713983/2000000000) ≤ ii 35 σ t ∧ ii 35 σ t ≤ (-362722923/2500000000) := imul_px (-296713983/2000000000) (-362722923/2500000000) hp35 hs35 (by norm_num)
  have hS35 : (-21247911197/5000000000) ≤ SR 35 σ t ∧ SR 35 σ t ≤ (-2062876277/500000000) := SR_step 34 hS34 hr35 (by norm_num)
  have hI35 : (7750695389/10000000000) ≤ SI 35 σ t ∧ SI 35 σ t ≤ (70456149/78125000) := SI_step 34 hI34 hi35 (by norm_num)
  have hL36 := logb36
  have hp36 : (2681207/16777216) ≤ (((36:ℕ)):ℝ)^(-σ) ∧ (((36:ℕ)):ℝ)^(-σ) ≤ (84969/524288) := rpow_mid 36 (by norm_num) rp103 rp104 h1 h2
  have hx36 : (561437/131072) ≤ t * Real.log (((36:ℕ)):ℝ) ∧ t * Real.log (((36:ℕ)):ℝ) ≤ (563683/131072) := imul_nn (561437/131072) (563683/131072) hT hL36 (by norm_num)
  have hd36 := dtrig _ (4395/1024) (1123/131072) (by norm_num) hx36
  have hc36 : (-207972257/500000000) ≤ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ≤ (-2001429813/5000000000) := cos_encl2 _ (4395/1024) (isub (-207972257/500000000) (-2001429813/5000000000) (imul_py (-2040613641/5000000000) (-1020269371/2500000000) pt231.1 hd36.1 (by norm_num)) (imul_nx (-39108929/5000000000) (39108929/5000000000) pt231.2 hd36.2 (by norm_num)) (by norm_num))
  have hs36 : (-9164237901/10000000000) ≤ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ≤ (-454698423/500000000) := sin_encl2 _ (4395/1024) (iadd (-9164237901/10000000000) (-454698423/500000000) (imul_py (-28528971/31250000) (-9128935641/10000000000) pt231.2 hd36.1 (by norm_num)) (imul_nx (-34967181/10000000000) (34967181/10000000000) pt231.1 hd36.2 (by norm_num)) (by norm_num))
  have hr36 : (-337051291/5000000000) ≤ rr 36 σ t ∧ rr 36 σ t ≤ (-319853283/5000000000) := imul_px (-337051291/5000000000) (-319853283/5000000000) hp36 hc36 (by norm_num)
  have hi36 : (-1485206853/10000000000) ≤ ii 36 σ t ∧ ii 36 σ t ≤ (-1453328841/10000000000) := imul_px (-1485206853/10000000000) (-1453328841/10000000000) hp36 hs36 (by norm_num)
  have hS36 : (-2698120311/625000000) ≤ SR 36 σ t ∧ SR 36 σ t ≤ (-20948616053/5000000000) := SR_step 35 hS35 hr36 (by norm_num)
  have hI36 : (783186067/1250000000) ≤ SI 36 σ t ∧ SI 36 σ t ≤ (7565058231/10000000000) := SI_step 35 hI35 hi36 (by norm_num)
  have hL37 := logb37
  have hp37 : (2643877/16777216) ≤ (((37:ℕ)):ℝ)^(-σ) ∧ (((37:ℕ)):ℝ)^(-σ) ≤ (2681439/16777216) := rpow_mid 37 (by norm_num) rp106 rp107 h1 h2
  have hx37 : (4525837/1048576) ≤ t * Real.log (((37:ℕ)):ℝ) ∧ t * Real.log (((37:ℕ)):ℝ) ≤ (4543731/1048576) := imul_nn (4525837/1048576) (4543731/1048576) hT hL37 (by norm_num)
  have hd37 := dtrig _ (8857/2048) (8947/1048576) (by norm_num) hx37
  have hc37 : (-120607099/312500000) ≤ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ≤ (-3701303403/10000000000) := cos_encl2 _ (8857/2048) (isub (-120607099/312500000) (-3701303403/10000000000) (imul_py (-1890217047/5000000000) (-3780296477/10000000000) pt232.1 hd37.1 (by norm_num)) (imul_nx (-39496537/5000000000) (39496537/5000000000) pt232.2 hd37.2 (by norm_num)) (by norm_num))
  have hs37 : (-9290135349/10000000000) ≤ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ≤ (-184505701/200000000) := sin_encl2 _ (8857/2048) (iadd (-9290135349/10000000000) (-184505701/200000000) (imul_py (-9257878703/10000000000) (-144649089/156250000) pt232.2 hd37.1 (by norm_num)) (imul_nx (-16128323/5000000000) (16128323/5000000000) pt232.1 hd37.2 (by norm_num)) (by norm_num))
  have hr37 : (-616837653/10000000000) ≤ rr 37 σ t ∧ rr 37 σ t ≤ (-569608/9765625) := imul_px (-616837653/10000000000) (-569608/9765625) hp37 hc37 (by norm_num)
  have hi37 : (-185600901/1250000000) ≤ ii 37 σ t ∧ ii 37 σ t ≤ (-726894109/5000000000) := imul_px (-185600901/1250000000) (-726894109/5000000000) hp37 hs37 (by norm_num)
  have hS37 : (-43786762629/10000000000) ≤ SR 37 σ t ∧ SR 37 σ t ≤ (-21240255349/5000000000) := SR_step 36 hS36 hr37 (by norm_num)
  have hI37 : (298792583/625000000) ≤ SI 37 σ t ∧ SI 37 σ t ≤ (6111270013/10000000000) := SI_step 36 hI36 hi37 (by norm_num)
  have hL38 := logb38
  have hp38 : (1304021/8388608) ≤ (((38:ℕ)):ℝ)^(-σ) ∧ (((38:ℕ)):ℝ)^(-σ) ≤ (1322685/8388608) := rpow_mid 38 (by norm_num) rp109 rp110 h1 h2
  have hx38 : (4558985/1048576) ≤ t * Real.log (((38:ℕ)):ℝ) ∧ t * Real.log (((38:ℕ)):ℝ) ≤ (4577143/1048576) := imul_nn (4558985/1048576) (4577143/1048576) hT hL38 (by norm_num)
  have hd38 := dtrig _ (4461/1024) (9079/1048576) (by norm_num) hx38
  have hc38 : (-1782953603/5000000000) ≤ Real.cos (t * Real.log (((38:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((38:ℕ)):ℝ)) ≤ (-850865729/2500000000) := cos_encl2 _ (4461/1024) (isub (-1782953603/5000000000) (-850865729/2500000000) (imul_py (-3484750373/10000000000) (-3484619749/10000000000) pt233.1 hd38.1 (by norm_num)) (imul_nx (-81156833/10000000000) (81156833/10000000000) pt233.2 hd38.2 (by norm_num)) (by norm_num))
  have hs38 : (-9403353011/10000000000) ≤ Real.sin (t * Real.log (((38:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((38:ℕ)):ℝ)) ≤ (-14948251/16000000) := sin_encl2 _ (4461/1024) (iadd (-9403353011/10000000000) (-14948251/16000000) (imul_py (-1171647577/1250000000) (-937282927/1000000000) pt233.2 hd38.1 (by norm_num)) (imul_nx (-6034479/2000000000) (6034479/2000000000) pt233.1 hd38.2 (by norm_num)) (by norm_num))
  have hr38 : (-281129597/5000000000) ≤ rr 38 σ t ∧ rr 38 σ t ≤ (-132268283/2500000000) := imul_px (-281129597/5000000000) (-132268283/2500000000) hp38 hc38 (by norm_num)
  have hi38 : (-1482686279/10000000000) ≤ ii 38 σ t ∧ ii 38 σ t ≤ (-1452329249/10000000000) := imul_px (-1482686279/10000000000) (-1452329249/10000000000) hp38 hs38 (by norm_num)
  have hS38 : (-44349021823/10000000000) ≤ SR 38 σ t ∧ SR 38 σ t ≤ (-4300958383/1000000000) := SR_step 37 hS37 hr38 (by norm_num)
  have hI38 : (3297995049/10000000000) ≤ SI 38 σ t ∧ SI 38 σ t ≤ (1164735191/2500000000) := SI_step 37 hI37 hi38 (by norm_num)
  have hL39 := logb39
  have hp39 : (2573605/16777216) ≤ (((39:ℕ)):ℝ)^(-σ) ∧ (((39:ℕ)):ℝ)^(-σ) ≤ (2610705/16777216) := rpow_mid 39 (by norm_num) rp112 rp113 h1 h2
  have hx39 : (1147955/262144) ≤ t * Real.log (((39:ℕ)):ℝ) ∧ t * Real.log (((39:ℕ)):ℝ) ≤ (1152461/262144) := imul_nn (1147955/262144) (1152461/262144) hT hL39 (by norm_num)
  have hd39 := dtrig _ (4493/1024) (2253/262144) (by norm_num) hx39
  have hc39 : (-3271639119/10000000000) ≤ Real.cos (t * Real.log (((39:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((39:ℕ)):ℝ)) ≤ (-3108612559/10000000000) := cos_encl2 _ (4493/1024) (isub (-3271639119/10000000000) (-3108612559/10000000000) (imul_py (-3190184751/10000000000) (-3190066927/10000000000) pt234.1 hd39.1 (by norm_num)) (imul_nx (-2545449/312500000) (2545449/312500000) pt234.2 hd39.2 (by norm_num)) (by norm_num))
  have hs39 : (-190098061/200000000) ≤ Real.sin (t * Real.log (((39:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((39:ℕ)):ℝ)) ≤ (-590607303/625000000) := sin_encl2 _ (4493/1024) (iadd (-190098061/200000000) (-590607303/625000000) (imul_py (-1895496993/2000000000) (-9477134933/10000000000) pt234.2 hd39.1 (by norm_num)) (imul_nx (-5483617/2000000000) (5483617/2000000000) pt234.1 hd39.2 (by norm_num)) (by norm_num))
  have hr39 : (-101820047/2000000000) ≤ rr 39 σ t ∧ rr 39 σ t ≤ (-3725449/78125000) := imul_px (-101820047/2000000000) (-3725449/78125000) hp39 hc39 (by norm_num)
  have hi39 : (-739529667/5000000000) ≤ ii 39 σ t ∧ ii 39 σ t ≤ (-181196917/1250000000) := imul_px (-739529667/5000000000) (-181196917/1250000000) hp39 hs39 (by norm_num)
  have hS39 : (-22429061029/5000000000) ≤ SR 39 σ t ∧ SR 39 σ t ≤ (-21743220651/5000000000) := SR_step 38 hS38 hr39 (by norm_num)
  have hI39 : (363787143/2000000000) ≤ SI 39 σ t ∧ SI 39 σ t ≤ (802341357/2500000000) := SI_step 38 hI38 hi39 (by norm_num)
  have hL40 := logb40
  have hp40 : (2540477/16777216) ≤ (((40:ℕ)):ℝ)^(-σ) ∧ (((40:ℕ)):ℝ)^(-σ) ≤ (2577355/16777216) := rpow_mid 40 (by norm_num) rp115 rp116 h1 h2
  have hx40 : (4623467/1048576) ≤ t * Real.log (((40:ℕ)):ℝ) ∧ t * Real.log (((40:ℕ)):ℝ) ≤ (4641685/1048576) := imul_nn (4623467/1048576) (4641685/1048576) hT hL40 (by norm_num)
  have hd40 := dtrig _ (1131/256) (9109/1048576) (by norm_num) hx40
  have hc40 : (-1492491491/5000000000) ≤ Real.cos (t * Real.log (((40:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((40:ℕ)):ℝ)) ≤ (-2818609053/10000000000) := cos_encl2 _ (1131/256) (isub (-1492491491/5000000000) (-2818609053/10000000000) (imul_py (-580370153/2000000000) (-290174127/1000000000) pt235.1 hd40.1 (by norm_num)) (imul_nx (-83132217/10000000000) (83132217/10000000000) pt235.2 hd40.2 (by norm_num)) (by norm_num))
  have hs40 : (-9594913871/10000000000) ≤ Real.sin (t * Real.log (((40:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((40:ℕ)):ℝ)) ≤ (-2386033979/2500000000) := sin_encl2 _ (1131/256) (iadd (-9594913871/10000000000) (-2386033979/2500000000) (imul_py (-9569705437/10000000000) (-191386887/200000000) pt235.2 hd40.1 (by norm_num)) (imul_nx (-12604217/5000000000) (12604217/5000000000) pt235.1 hd40.2 (by norm_num)) (by norm_num))
  have hr40 : (-458560039/10000000000) ≤ rr 40 σ t ∧ rr 40 σ t ≤ (-426805703/10000000000) := imul_px (-458560039/10000000000) (-426805703/10000000000) hp40 hc40 (by norm_num)
  have hi40 : (-736996509/5000000000) ≤ ii 40 σ t ∧ ii 40 σ t ≤ (-1445213423/10000000000) := imul_px (-736996509/5000000000) (-1445213423/10000000000) hp40 hs40 (by norm_num)
  have hS40 : (-45316682097/10000000000) ≤ SR 40 σ t ∧ SR 40 σ t ≤ (-8782649401/2000000000) := SR_step 39 hS39 hr40 (by norm_num)
  have hI40 : (344942697/10000000000) ≤ SI 40 σ t ∧ SI 40 σ t ≤ (352830401/2000000000) := SI_step 39 hI39 hi40 (by norm_num)
  have hL41 := logb41
  have hp41 : (2508579/16777216) ≤ (((41:ℕ)):ℝ)^(-σ) ∧ (((41:ℕ)):ℝ)^(-σ) ≤ (2545239/16777216) := rpow_mid 41 (by norm_num) rp118 rp119 h1 h2
  have hx41 : (2327251/524288) ≤ t * Real.log (((41:ℕ)):ℝ) ∧ t * Real.log (((41:ℕ)):ℝ) ≤ (2336557/524288) := imul_nn (2327251/524288) (2336557/524288) hT hL41 (by norm_num)
  have hd41 := dtrig _ (9109/2048) (4653/524288) (by norm_num) hx41
  have hc41 : (-1350615021/5000000000) ≤ Real.cos (t * Real.log (((41:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((41:ℕ)):ℝ)) ≤ (-1264904111/5000000000) := cos_encl2 _ (9109/2048) (isub (-1350615021/5000000000) (-1264904111/5000000000) (imul_py (-653892659/2500000000) (-653866907/2500000000) pt236.1 hd41.1 (by norm_num)) (imul_nx (-42829703/5000000000) (42829703/5000000000) pt236.2 hd41.2 (by norm_num)) (by norm_num))
  have hs41 : (-2418773263/2500000000) ≤ Real.sin (t * Real.log (((41:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((41:ℕ)):ℝ)) ≤ (-9628287119/10000000000) := sin_encl2 _ (9109/2048) (iadd (-2418773263/2500000000) (-9628287119/10000000000) (imul_py (-9651880141/10000000000) (-965150003/1000000000) pt236.2 hd41.1 (by norm_num)) (imul_nx (-23212911/10000000000) (23212911/10000000000) pt236.1 hd41.2 (by norm_num)) (by norm_num))
  have hr41 : (-409798387/10000000000) ≤ rr 41 σ t ∧ rr 41 σ t ≤ (-189132207/5000000000) := imul_px (-409798387/10000000000) (-189132207/5000000000) hp41 hc41 (by norm_num)
  have hi41 : (-73389483/500000000) ≤ ii 41 σ t ∧ ii 41 σ t ≤ (-1439649991/10000000000) := imul_px (-73389483/500000000) (-1439649991/10000000000) hp41 hs41 (by norm_num)
  have hS41 : (-11431620121/2500000000) ≤ SR 41 σ t ∧ SR 41 σ t ≤ (-44291511419/10000000000) := SR_step 40 hS40 hr41 (by norm_num)
  have hI41 : (-1122846963/10000000000) ≤ SI 41 σ t ∧ SI 41 σ t ≤ (162251007/5000000000) := SI_step 40 hI40 hi41 (by norm_num)
  have hL42 := logb42
  have hp42 : (2477835/16777216) ≤ (((42:ℕ)):ℝ)^(-σ) ∧ (((42:ℕ)):ℝ)^(-σ) ≤ (1257141/8388608) := rpow_mid 42 (by norm_num) rp121 rp122 h1 h2
  have hx42 : (4684705/1048576) ≤ t * Real.log (((42:ℕ)):ℝ) ∧ t * Real.log (((42:ℕ)):ℝ) ≤ (4703327/1048576) := imul_nn (4684705/1048576) (4703327/1048576) hT hL42 (by norm_num)
  have hd42 := dtrig _ (573/128) (9311/1048576) (by norm_num) hx42
  have hc42 : (-484561113/2000000000) ≤ Real.cos (t * Real.log (((42:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((42:ℕ)):ℝ)) ≤ (-56250893/250000000) := cos_encl2 _ (573/128) (isub (-484561113/2000000000) (-56250893/250000000) (imul_py (-23364667/100000000) (-467274917/2000000000) pt237.1 hd42.1 (by norm_num)) (imul_nx (-17267773/2000000000) (17267773/2000000000) pt237.2 hd42.2 (by norm_num)) (by norm_num))
  have hs42 : (-389758509/400000000) ≤ Real.sin (t * Real.log (((42:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((42:ℕ)):ℝ)) ≤ (-4851042663/5000000000) := sin_encl2 _ (573/128) (iadd (-389758509/400000000) (-4851042663/5000000000) (imul_py (-9723215691/10000000000) (-243070809/250000000) pt237.2 hd42.1 (by norm_num)) (imul_nx (-10373517/5000000000) (10373517/5000000000) pt237.1 hd42.2 (by norm_num)) (by norm_num))
  have hr42 : (-363088633/10000000000) ≤ rr 42 σ t ∧ rr 42 σ t ≤ (-83077211/2500000000) := imul_px (-363088633/10000000000) (-83077211/2500000000) hp42 hc42 (by norm_num)
  have hi42 : (-146025837/1000000000) ≤ ii 42 σ t ∧ ii 42 σ t ≤ (-143290559/1000000000) := imul_px (-146025837/1000000000) (-143290559/1000000000) hp42 hs42 (by norm_num)
  have hS42 : (-46089569117/10000000000) ≤ SR 42 σ t ∧ SR 42 σ t ≤ (-44623820263/10000000000) := SR_step 41 hS41 hr42 (by norm_num)
  have hI42 : (-2583105333/10000000000) ≤ SI 42 σ t ∧ SI 42 σ t ≤ (-138550447/1250000000) := SI_step 41 hI41 hi42 (by norm_num)
  have hL43 := logb43
  have hp43 : (1224089/8388608) ≤ (((43:ℕ)):ℝ)^(-σ) ∧ (((43:ℕ)):ℝ)^(-σ) ≤ (1242209/8388608) := rpow_mid 43 (by norm_num) rp239 rp240 h1 h2
  have hx43 : (2356857/524288) ≤ t * Real.log (((43:ℕ)):ℝ) ∧ t * Real.log (((43:ℕ)):ℝ) ≤ (2366343/524288) := imul_nn (2356857/524288) (2366343/524288) hT hL43 (by norm_num)
  have hd43 := dtrig _ (9225/2048) (4743/524288) (by norm_num) hx43
  have hc43 : (-269186957/1250000000) ≤ Real.cos (t * Real.log (((43:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((43:ℕ)):ℝ)) ≤ (-1976379667/10000000000) := cos_encl2 _ (9225/2048) (isub (-269186957/1250000000) (-1976379667/10000000000) (imul_py (-258122489/1250000000) (-2064895411/10000000000) pt238.1 hd43.1 (by norm_num)) (imul_nx (-2766117/312500000) (2766117/312500000) pt238.2 hd43.2 (by norm_num)) (by norm_num))
  have hs43 : (-9803151199/10000000000) ≤ Real.sin (t * Real.log (((43:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((43:ℕ)):ℝ)) ≤ (-2441347227/2500000000) := sin_encl2 _ (9225/2048) (iadd (-9803151199/10000000000) (-2441347227/2500000000) (imul_py (-1956894049/2000000000) (-4892034931/5000000000) pt238.2 hd43.1 (by norm_num)) (imul_nx (-9340477/5000000000) (9340477/5000000000) pt238.1 hd43.2 (by norm_num)) (by norm_num))
  have hr43 : (-15944789/500000000) ≤ rr 43 σ t ∧ rr 43 σ t ≤ (-57679763/2000000000) := imul_px (-15944789/500000000) (-57679763/2000000000) hp43 hc43 (by norm_num)
  have hi43 : (-11341239/78125000) ≤ ii 43 σ t ∧ ii 43 σ t ≤ (-1424992697/10000000000) := imul_px (-11341239/78125000) (-1424992697/10000000000) hp43 hs43 (by norm_num)
  have hS43 : (-46408464897/10000000000) ≤ SR 43 σ t ∧ SR 43 σ t ≤ (-22456109539/5000000000) := SR_step 42 hS42 hr43 (by norm_num)
  have hI43 : (-161391357/400000000) ≤ SI 43 σ t ∧ SI 43 σ t ≤ (-2533396273/10000000000) := SI_step 42 hI42 hi43 (by norm_num)
  have hL44 := logb44
  have hp44 : (1209773/8388608) ≤ (((44:ℕ)):ℝ)^(-σ) ∧ (((44:ℕ)):ℝ)^(-σ) ≤ (1227791/8388608) := rpow_mid 44 (by norm_num) rp242 rp243 h1 h2
  have hx44 : (1185753/262144) ≤ t * Real.log (((44:ℕ)):ℝ) ∧ t * Real.log (((44:ℕ)):ℝ) ≤ (1190439/262144) := imul_nn (1185753/262144) (1190439/262144) hT hL44 (by norm_num)
  have hd44 := dtrig _ (4641/1024) (2343/262144) (by norm_num) hx44
  have hc44 : (-939912691/5000000000) ≤ Real.cos (t * Real.log (((44:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((44:ℕ)):ℝ)) ≤ (-851945171/5000000000) := cos_encl2 _ (4641/1024) (isub (-939912691/5000000000) (-851945171/5000000000) (imul_py (-1791893649/10000000000) (-71672883/400000000) pt241.1 hd44.1 (by norm_num)) (imul_nx (-87931733/10000000000) (87931733/10000000000) pt241.2 hd44.2 (by norm_num)) (by norm_num))
  have hs44 : (-394166467/400000000) ≤ Real.sin (t * Real.log (((44:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((44:ℕ)):ℝ)) ≤ (-982173741/1000000000) := sin_encl2 _ (4641/1024) (iadd (-394166467/400000000) (-982173741/1000000000) (imul_py (-9838146023/10000000000) (-4918876531/5000000000) pt241.2 hd44.1 (by norm_num)) (imul_nx (-4003913/2500000000) (4003913/2500000000) pt241.1 hd44.2 (by norm_num)) (by norm_num))
  have hr44 : (-275138937/10000000000) ≤ rr 44 σ t ∧ rr 44 σ t ≤ (-61432139/2500000000) := imul_px (-275138937/10000000000) (-61432139/2500000000) hp44 hc44 (by norm_num)
  have hi44 : (-288459087/2000000000) ≤ ii 44 σ t ∧ ii 44 σ t ≤ (-177056681/1250000000) := imul_px (-288459087/2000000000) (-177056681/1250000000) hp44 hs44 (by norm_num)
  have hS44 : (-23341801917/5000000000) ≤ SR 44 σ t ∧ SR 44 σ t ≤ (-22578973817/5000000000) := SR_step 43 hS43 hr44 (by norm_num)
  have hI44 : (-17115873/31250000) ≤ SI 44 σ t ∧ SI 44 σ t ≤ (-3949849721/10000000000) := SI_step 43 hI43 hi44 (by norm_num)
  have e1 := imul_nx (11024889559/5000000000) (22977086263/10000000000) hM hS44 (by norm_num)
  have e2 := imul_px (-51347619/78125000) (-590163093/1250000000) hT hI44 (by norm_num)
  have e3 := icmul (-3026528307/2500000000) (-675753529/625000000) (((44:ℕ)):ℝ) (by positivity) hr44 (by norm_num)
  have hPR : (1685585329/5000000000) ≤ PRe 44 σ t ∧ PRe 44 σ t ≤ (1488745011/2000000000) := iadd (1685585329/5000000000) (1488745011/2000000000) (iadd (7738641943/5000000000) (18255781519/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-56020324601/10000000000) (-53977859281/10000000000) hT hS44 (by norm_num)
  have f2 := imul_nx (1928637559/10000000000) (1347874999/5000000000) hM hI44 (by norm_num)
  have f3 := icmul (-3173049957/500000000) (-1947623491/312500000) (((44:ℕ)):ℝ) (by positivity) hi44 (by norm_num)
  have hPI : (3607877113/10000000000) ≤ PIm 44 σ t ∧ PIm 44 σ t ≤ (75545023/100000000) := isub (3607877113/10000000000) (75545023/100000000) (isub (-58716074599/10000000000) (-1397662421/250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1685585329/5000000000)^2 ≤ PRe 44 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3607877113/10000000000)^2 ≤ PIm 44 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 44 σ t (65/128) (131/256) (6/5) (1227791/8388608) (1685585329/5000000000) (3607877113/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp44.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx3 (σ t : ℝ) (h1 : (131/256) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (153/128) ≤ t) (h4 : t ≤ (6/5)) : ZC σ t := by
  refine ⟨39, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (153/128) ≤ t ∧ t ≤ (6/5) := ⟨h3, h4⟩
  have hM : (-125/256) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11767313/16777216) := rpow_mid 2 (by norm_num) rp123 rp124 h1 h2
  have hx2 : (868619/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (872181/1048576) := imul_nn (868619/1048576) (872181/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (425/512) (1781/1048576) (by norm_num) hx2
  have hc2 : (6735636721/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (845089461/1250000000) := cos_encl2 _ (425/512) (isub (6735636721/10000000000) (845089461/1250000000) (imul_nn (6748171337/10000000000) (421761317/625000000) pt197.1 hd2.1 (by norm_num)) (imul_px (-1566827/1250000000) (1566827/1250000000) pt197.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1473673709/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (7391302681/10000000000) := sin_encl2 _ (425/512) (iadd (1473673709/2000000000) (7391302681/10000000000) (imul_nn (737983029/1000000000) (922480117/1250000000) pt197.2 hd2.1 (by norm_num)) (imul_px (-2292349/2000000000) (2292349/2000000000) pt197.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2355754297/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4741874791/10000000000) := imul_nn (2355754297/5000000000) (4741874791/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (1288524499/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2592080001/5000000000) := imul_nn (1288524499/2500000000) (2592080001/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (7355754297/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14741874791/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1288524499/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2592080001/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9562427/16777216) := rpow_mid 3 (by norm_num) rp125 rp126 h1 h2
  have hx3 : (688487/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (691353/524288) := imul_nn (688487/524288) (691353/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2695/2048) (1433/524288) (by norm_num) hx3
  have hc3 : (2494818257/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (636931573/2500000000) := cos_encl2 _ (2695/2048) (isub (2494818257/10000000000) (636931573/2500000000) (imul_nn (504253513/2000000000) (315159623/1250000000) pt198.1 hd3.1 (by norm_num)) (imul_px (-6612327/2500000000) (6612327/2500000000) pt198.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4835006171/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4841915477/5000000000) := sin_encl2 _ (2695/2048) (iadd (4835006171/5000000000) (4841915477/5000000000) (imul_nn (4838451787/5000000000) (4838469861/5000000000) pt198.2 hd3.1 (by norm_num)) (imul_px (-215351/312500000) (215351/312500000) pt198.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (353967319/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1452114981/10000000000) := imul_nn (353967319/2500000000) (1452114981/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2743982119/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1103889067/2000000000) := imul_nn (2743982119/5000000000) (1103889067/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (1612737787/1000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (4048497443/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (5321031117/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10703605337/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8253433/16777216) := rpow_mid 4 (by norm_num) rp127 rp128 h1 h2
  have hx4 : (868619/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (872181/524288) := imul_nn (868619/524288) (872181/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (425/256) (1781/524288) (by norm_num) hx4
  have hc4 : (-231561197/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-429285477/5000000000) := cos_encl2 _ (425/256) (isub (-231561197/2500000000) (-429285477/5000000000) (imul_py (-446205223/5000000000) (-55775331/625000000) pt199.1 hd4.1 (by norm_num)) (imul_px (-16917171/5000000000) (16917171/5000000000) pt199.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (1991402321/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (996313209/1000000000) := sin_encl2 _ (425/256) (iadd (1991402321/2000000000) (996313209/1000000000) (imul_nn (9960043113/10000000000) (4980050291/5000000000) pt199.2 hd4.1 (by norm_num)) (imul_nx (-757877/2500000000) (757877/2500000000) pt199.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-455659587/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-8401733/200000000) := imul_px (-455659587/10000000000) (-8401733/200000000) hp4 hc4 (by norm_num)
  have hi4 : (4871825247/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2450646257/5000000000) := imul_nn (4871825247/10000000000) (2450646257/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (15671718283/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (7886951561/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (15513887481/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (15604897851/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7362817/16777216) := rpow_mid 5 (by norm_num) rp129 rp130 h1 h2
  have hx5 : (1008615/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1012761/524288) := imul_nn (1008615/524288) (1012761/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (987/512) (2073/524288) (by norm_num) hx5
  have hc5 : (-3531116371/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-27655957/80000000) := cos_encl2 _ (987/512) (isub (-3531116371/10000000000) (-27655957/80000000) (imul_py (-698813831/2000000000) (-3494041841/10000000000) pt200.1 hd5.1 (by norm_num)) (imul_px (-2315451/625000000) (2315451/625000000) pt200.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4677911127/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9383526133/10000000000) := sin_encl2 _ (987/512) (iadd (4677911127/5000000000) (9383526133/10000000000) (imul_nn (2342409393/2500000000) (1873942163/2000000000) pt200.2 hd5.1 (by norm_num)) (imul_nx (-6907659/5000000000) (6907659/5000000000) pt200.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-1549658993/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1507620927/10000000000) := imul_px (-1549658993/10000000000) (-1507620927/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (408014329/1000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2059018187/5000000000) := imul_nn (408014329/1000000000) (2059018187/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (1412205929/1000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (2853256439/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (19594030771/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (788917369/400000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1676739/4194304) := rpow_mid 6 (by norm_num) rp131 rp132 h1 h2
  have hx6 : (561437/262144) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (563683/262144) := imul_nn (561437/262144) (563683/262144) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4395/2048) (1123/262144) (by norm_num) hx6
  have hc6 : (-219038791/400000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2702014381/5000000000) := cos_encl2 _ (4395/2048) (isub (-219038791/400000000) (-2702014381/5000000000) (imul_py (-1360006057/2500000000) (-5439974309/10000000000) pt201.1 hd6.1 (by norm_num)) (imul_px (-35945547/10000000000) (35945547/10000000000) pt201.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (130741483/156250000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (8414141003/10000000000) := sin_encl2 _ (4395/2048) (iadd (130741483/156250000) (8414141003/10000000000) (imul_nn (419537973/500000000) (1678167291/2000000000) pt201.2 hd6.1 (by norm_num)) (imul_nx (-5826137/2500000000) (5826137/2500000000) pt201.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-437821011/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1072638227/5000000000) := imul_px (-437821011/2000000000) (-1072638227/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (664337841/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (168184261/500000000) := imul_nn (664337841/2000000000) (168184261/500000000) hp6 hs6 (by norm_num)
  have hS6 : (2386590847/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (12121005741/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (2864464997/1250000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (4617323889/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1549557/4194304) := rpow_mid 7 (by norm_num) rp133 rp134 h1 h2
  have hx7 : (2438957/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2448595/1048576) := imul_nn (2438957/1048576) (2448595/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4773/2048) (4819/1048576) (by norm_num) hx7
  have hc7 : (-69208667/100000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-6854156009/10000000000) := cos_encl2 _ (4773/2048) (isub (-69208667/100000000) (-6854156009/10000000000) (imul_py (-6887547723/10000000000) (-3443737493/5000000000) pt202.1 hd7.1 (by norm_num)) (imul_px (-33318977/10000000000) (33318977/10000000000) pt202.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (7218213831/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (7281597381/10000000000) := sin_encl2 _ (4773/2048) (iadd (7218213831/10000000000) (7281597381/10000000000) (imul_nn (1812466831/2500000000) (453121493/625000000) pt202.2 hd7.1 (by norm_num)) (imul_nx (-31653493/10000000000) (31653493/10000000000) pt202.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-255686699/1000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-2513044333/10000000000) := imul_px (-255686699/1000000000) (-2513044333/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (661631109/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2690136479/10000000000) := imul_nn (661631109/2500000000) (2690136479/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1875217449/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (150124397/156250000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (6390561103/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (6444188981/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2894423/8388608) := rpow_mid 8 (by norm_num) rp135 rp136 h1 h2
  have hx8 : (2605857/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2616543/1048576) := imul_nn (2605857/1048576) (2616543/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (1275/512) (5343/1048576) (by norm_num) hx8
  have hc8 : (-7983502761/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7921615053/10000000000) := cos_encl2 _ (1275/512) (isub (-7983502761/10000000000) (-7921615053/10000000000) (imul_py (-248519079/312500000) (-3976253643/5000000000) pt203.1 hd8.1 (by norm_num)) (imul_px (-30892233/10000000000) (30892233/10000000000) pt203.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3011035209/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (6103193891/10000000000) := sin_encl2 _ (1275/512) (iadd (3011035209/5000000000) (6103193891/10000000000) (imul_nn (6062592801/10000000000) (1515667877/2500000000) pt203.2 hd8.1 (by norm_num)) (imul_nx (-40522383/10000000000) (40522383/10000000000) pt203.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1377322317/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1355588223/5000000000) := imul_px (-1377322317/5000000000) (-1355588223/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (257632051/1250000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (421171779/2000000000) := imul_nn (257632051/1250000000) (421171779/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (6621442611/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (3448392481/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1381165041/500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (27882614819/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5450249/16777216) := rpow_mid 9 (by norm_num) rp137 rp138 h1 h2
  have hx9 : (2753587/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2764749/1048576) := imul_nn (2753587/1048576) (2764749/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5389/2048) (5581/1048576) (by norm_num) hx9
  have hc9 : (-1750448639/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8700130791/10000000000) := cos_encl2 _ (5389/2048) (isub (-1750448639/2000000000) (-8700130791/10000000000) (imul_py (-4363124397/5000000000) (-1090765649/1250000000) pt204.1 hd9.1 (by norm_num)) (imul_px (-25994401/10000000000) (25994401/10000000000) pt204.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (2418698133/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (4930355603/10000000000) := sin_encl2 _ (5389/2048) (iadd (2418698133/5000000000) (4930355603/10000000000) (imul_nn (976768269/2000000000) (1220977631/2500000000) pt204.2 hd9.1 (by norm_num)) (imul_nx (-46445079/10000000000) (46445079/10000000000) pt204.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2843255087/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2802168861/10000000000) := imul_px (-2843255087/10000000000) (-2802168861/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (779022839/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1601676089/10000000000) := imul_nn (779022839/5000000000) (1601676089/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (944546881/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (4094616101/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (14590673249/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (7371072727/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1291045/4194304) := rpow_mid 10 (by norm_num) rp139 rp140 h1 h2
  have hx10 : (721501/262144) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (724387/262144) := imul_nn (721501/262144) (724387/262144) hT hL10 (by norm_num)
  have hd10 := dtrig _ (353/128) (1443/262144) (by norm_num) hx10
  have hc10 : (-9293169487/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-9251807379/10000000000) := cos_encl2 _ (353/128) (isub (-9293169487/10000000000) (-9251807379/10000000000) (imul_py (-370902347/400000000) (-9272418191/10000000000) pt205.1 hd10.1 (by norm_num)) (imul_px (-5152703/2500000000) (5152703/2500000000) pt205.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (3693184527/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1897662431/5000000000) := sin_encl2 _ (353/128) (iadd (3693184527/10000000000) (1897662431/5000000000) (imul_nn (374422633/1000000000) (3744283059/10000000000) pt205.2 hd10.1 (by norm_num)) (imul_nx (-51041803/10000000000) (51041803/10000000000) pt205.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2860522271/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2822288247/10000000000) := imul_px (-2860522271/10000000000) (-2822288247/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (563307841/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (233647117/2000000000) := imul_nn (563307841/5000000000) (233647117/2000000000) hp10 hs10 (by norm_num)
  have hS10 : (917665253/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (636163927/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (1515398109/500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (30652526493/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (1229589/4194304) := rpow_mid 11 (by norm_num) rp141 rp142 h1 h2
  have hx11 : (375683/131072) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (377213/131072) := imul_nn (375683/131072) (377213/131072) hT hL11 (by norm_num)
  have hd11 := dtrig _ (2941/1024) (765/131072) (by norm_num) hx11
  have hc11 : (-4827261403/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-9623276881/10000000000) := cos_encl2 _ (2941/1024) (isub (-4827261403/5000000000) (-9623276881/10000000000) (imul_py (-9638981931/10000000000) (-2409704439/2500000000) pt206.1 hd11.1 (by norm_num)) (imul_px (-124327/80000000) (124327/80000000) pt206.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (2606407381/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2718968317/10000000000) := sin_encl2 _ (2941/1024) (iadd (2606407381/10000000000) (2718968317/10000000000) (imul_nn (665666293/2500000000) (1331355263/5000000000) pt206.2 hd11.1 (by norm_num)) (imul_nx (-56257791/10000000000) (56257791/10000000000) pt206.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2830289613/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2794825299/10000000000) := imul_px (-2830289613/10000000000) (-2794825299/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (756961831/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (797084221/10000000000) := imul_nn (756961831/10000000000) (797084221/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (-47815609/250000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (-304499489/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (31064924011/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (15724805357/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (588021/2097152) := rpow_mid 12 (by norm_num) rp143 rp144 h1 h2
  have hx12 : (1557261/524288) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1563379/524288) := imul_nn (1557261/524288) (1563379/524288) hT hL12 (by norm_num)
  have hd12 := dtrig _ (6095/2048) (3059/524288) (by norm_num) hx12
  have hc12 : (-9872943957/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-985354953/1000000000) := cos_encl2 _ (6095/2048) (isub (-9872943957/10000000000) (-985354953/1000000000) (imul_py (-9863330687/10000000000) (-24657907/25000000) pt207.1 hd12.1 (by norm_num)) (imul_px (-961327/1000000000) (961327/1000000000) pt207.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (1590060593/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1705185413/10000000000) := sin_encl2 _ (6095/2048) (iadd (1590060593/10000000000) (1705185413/10000000000) (imul_nn (82380449/500000000) (823818513/5000000000) pt207.2 hd12.1 (by norm_num)) (imul_nx (-57548387/10000000000) (57548387/10000000000) pt207.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2768277349/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2736148117/10000000000) := imul_px (-2768277349/10000000000) (-2736148117/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (220765181/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (239058693/5000000000) := imul_nn (220765181/5000000000) (239058693/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-4680901709/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-2129322781/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (31506454373/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (319277281/100000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4515381/16777216) := rpow_mid 13 (by norm_num) rp145 rp146 h1 h2
  have hx13 : (1607265/524288) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1613727/524288) := imul_nn (1607265/524288) (1613727/524288) hT hL13 (by norm_num)
  have hd13 := dtrig _ (6291/2048) (3231/524288) (by norm_num) hx13
  have hc13 : (-1995987597/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1994230121/2000000000) := cos_encl2 _ (6291/2048) (isub (-1995987597/2000000000) (-1994230121/2000000000) (imul_py (-997563901/1000000000) (-498772479/500000000) pt208.1 hd13.1 (by norm_num)) (imul_px (-171959/400000000) (171959/400000000) pt208.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (39756033/625000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (75906239/1000000000) := sin_encl2 _ (6291/2048) (iadd (39756033/625000000) (75906239/1000000000) (imul_nn (139514567/2000000000) (697586083/10000000000) pt208.2 hd13.1 (by norm_num)) (imul_nx (-61476307/10000000000) (61476307/10000000000) pt208.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-1342988681/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2656855749/10000000000) := imul_px (-1342988681/5000000000) (-2656855749/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (84745321/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (51073073/2500000000) := imul_nn (84745321/5000000000) (51073073/2500000000) hp13 hs13 (by norm_num)
  have hS13 : (-7366879071/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-6915501311/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (6335189003/2000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (4016502549/1250000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4347353/16777216) := rpow_mid 14 (by norm_num) rp147 rp148 h1 h2
  have hx14 : (3307649/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3320703/1048576) := imul_nn (3307649/1048576) (3320703/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (6473/2048) (6527/1048576) (by norm_num) hx14
  have hc14 : (-9999371023/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-199936113/200000000) := cos_encl2 _ (6473/2048) (isub (-9999371023/10000000000) (-199936113/200000000) (imul_py (-1999637037/2000000000) (-156218617/156250000) pt209.1 hd14.1 (by norm_num)) (imul_nx (-592919/5000000000) (592919/5000000000) pt209.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (-252742279/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-128268533/10000000000) := sin_encl2 _ (6473/2048) (iadd (-252742279/10000000000) (-128268533/10000000000) (imul_py (-47626813/2500000000) (-4762589/250000000) pt209.2 hd14.1 (by norm_num)) (imul_nx (-62235027/10000000000) (62235027/10000000000) pt209.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-2591061331/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-2563827363/10000000000) := imul_px (-2591061331/10000000000) (-2563827363/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-32745597/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-6579269/2000000000) := imul_px (-32745597/5000000000) (-6579269/2000000000) hp14 hs14 (by norm_num)
  have hS14 : (-4978970201/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-4739664337/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (31610453821/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (32099124047/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1049137/4194304) := rpow_mid 15 (by norm_num) rp149 rp150 h1 h2
  have hx15 : (848473/262144) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (851879/262144) := imul_nn (848473/262144) (851879/262144) hT hL15 (by norm_num)
  have hd15 := dtrig _ (3321/1024) (1703/262144) (by norm_num) hx15
  have hc15 : (-9955047753/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-9941663471/10000000000) := cos_encl2 _ (3321/1024) (isub (-9955047753/10000000000) (-9941663471/10000000000) (imul_py (-4974230289/5000000000) (-4974125323/5000000000) pt210.1 hd15.1 (by norm_num)) (imul_nx (-263487/400000000) (263487/400000000) pt210.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (-215719597/2000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-949317641/10000000000) := sin_encl2 _ (3321/1024) (iadd (-215719597/2000000000) (-949317641/10000000000) (imul_py (-7921629/78125000) (-506973557/5000000000) pt210.2 hd15.1 (by norm_num)) (imul_nx (-64629473/10000000000) (64629473/10000000000) pt210.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-1245046727/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-1230287977/5000000000) := imul_px (-1245046727/5000000000) (-1230287977/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (-134896881/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-58739369/2500000000) := imul_px (-134896881/5000000000) (-58739369/2500000000) hp15 hs15 (by norm_num)
  have hS15 : (-194500529/156250000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-2984976157/2500000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (31340660059/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (31864166571/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2030109/8388608) := rpow_mid 16 (by norm_num) rp151 rp152 h1 h2
  have hx16 : (434387/131072) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (436141/131072) := imul_nn (434387/131072) (436141/131072) hT hL16 (by norm_num)
  have hd16 := dtrig _ (6801/2048) (877/131072) (by norm_num) hx16
  have hc16 : (-9851778229/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-4913852283/5000000000) := cos_encl2 _ (6801/2048) (isub (-9851778229/10000000000) (-4913852283/5000000000) (imul_py (-9839851529/10000000000) (-4919815633/5000000000) pt211.1 hd16.1 (by norm_num)) (imul_nx (-119267/100000000) (119267/100000000) pt211.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-462085657/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-858313123/5000000000) := sin_encl2 _ (6801/2048) (iadd (-462085657/2500000000) (-858313123/5000000000) (imul_py (-445626097/2500000000) (-891232243/5000000000) pt211.2 hd16.1 (by norm_num)) (imul_nx (-411489/62500000) (411489/62500000) pt211.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-596051921/2500000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-2352759203/10000000000) := imul_px (-596051921/2500000000) (-2352759203/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (-447313429/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-205480749/5000000000) := imul_px (-447313429/10000000000) (-205480749/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (-741612077/500000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-14292663831/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (3089334663/1000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (31453205073/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3892865/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3936193/16777216) := rpow_mid 17 (by norm_num) rp153 rp154 h1 h2
  have hx17 : (221923/65536) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (222813/65536) := imul_nn (221923/65536) (222813/65536) hT hL17 (by norm_num)
  have hd17 := dtrig _ (6949/2048) (445/65536) (by norm_num) hx17
  have hc17 : (-9702363643/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-9668348223/10000000000) := cos_encl2 _ (6949/2048) (isub (-9702363643/10000000000) (-9668348223/10000000000) (imul_py (-4842733787/5000000000) (-2421311073/2500000000) pt212.1 hd17.1 (by norm_num)) (imul_nx (-16896069/10000000000) (16896069/10000000000) pt212.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-31926027/125000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-2422493023/10000000000) := sin_encl2 _ (6949/2048) (iadd (-31926027/125000000) (-2422493023/10000000000) (imul_py (-1244158137/5000000000) (-2488258909/10000000000) pt212.2 hd17.1 (by norm_num)) (imul_nx (-32882943/5000000000) (32882943/5000000000) pt212.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-2276323787/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-560843563/2500000000) := imul_px (-2276323787/10000000000) (-560843563/2500000000) hp17 hc17 (by norm_num)
  have hi17 : (-599226971/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-22483917/400000000) := imul_px (-599226971/10000000000) (-22483917/400000000) hp17 hs17 (by norm_num)
  have hS17 : (-17108565327/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-16536038083/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (30294119659/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (7722776787/2500000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (118119/524288) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3822731/16777216) := rpow_mid 18 (by norm_num) rp155 rp156 h1 h2
  have hx18 : (1811361/524288) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1818719/524288) := imul_nn (1811361/524288) (1818719/524288) hT hL18 (by norm_num)
  have hd18 := dtrig _ (3545/1024) (3679/524288) (by norm_num) hx18
  have hc18 : (-594589851/625000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9469013997/10000000000) := cos_encl2 _ (3545/1024) (isub (-594589851/625000000) (-9469013997/10000000000) (imul_py (-4745671323/5000000000) (-9491108967/10000000000) pt213.1 hd18.1 (by norm_num)) (imul_nx (-2209497/1000000000) (2209497/1000000000) pt213.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-321531841/1000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-3082036809/10000000000) := sin_encl2 _ (3545/1024) (iadd (-321531841/1000000000) (-3082036809/10000000000) (imul_py (-3148716371/10000000000) (-24598741/78125000) pt213.2 hd18.1 (by norm_num)) (imul_nx (-66602039/10000000000) (66602039/10000000000) pt213.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-2167660767/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-213331311/1000000000) := imul_px (-2167660767/10000000000) (-213331311/1000000000) hp18 hc18 (by norm_num)
  have hi18 : (-366309207/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-694364749/10000000000) := imul_px (-366309207/5000000000) (-694364749/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (-9638113047/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-18669351193/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (5912300249/2000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (30196742399/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (229743/1048576) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (232401/1048576) := rpow_mid 19 (by norm_num) rp157 rp158 h1 h2
  have hx19 : (1845183/524288) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (1852481/524288) := imul_nn (1845183/524288) (1852481/524288) hT hL19 (by norm_num)
  have hd19 := dtrig _ (3611/1024) (3649/524288) (by norm_num) hx19
  have hc19 : (-1161869363/1250000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9242482301/10000000000) := cos_encl2 _ (3611/1024) (isub (-1161869363/1250000000) (-9242482301/10000000000) (imul_py (-185376617/200000000) (-1853721271/2000000000) pt214.1 hd19.1 (by norm_num)) (imul_nx (-13062027/5000000000) (13062027/5000000000) pt214.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-3818011933/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-3688900467/10000000000) := sin_encl2 _ (3611/1024) (iadd (-3818011933/10000000000) (-3688900467/10000000000) (imul_py (-469187707/1250000000) (-469176343/1250000000) pt214.2 hd19.1 (by norm_num)) (imul_nx (-64510277/10000000000) (64510277/10000000000) pt214.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-1030043037/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1012513929/5000000000) := imul_px (-1030043037/5000000000) (-1012513929/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (-846204559/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-404119043/5000000000) := imul_px (-846204559/10000000000) (-404119043/5000000000) hp19 hs19 (by norm_num)
  have hS19 : (-2667039021/1250000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-20694379051/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (14357648343/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (29388504313/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (1789971/8388608) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1811043/8388608) := rpow_mid 20 (by norm_num) rp159 rp160 h1 h2
  have hx20 : (1877389/524288) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (1884787/524288) := imul_nn (1877389/524288) (1884787/524288) hT hL20 (by norm_num)
  have hd20 := dtrig _ (1837/512) (3699/524288) (by norm_num) hx20
  have hc20 : (-1810192897/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-561864667/625000000) := cos_encl2 _ (1837/512) (isub (-1810192897/2000000000) (-561864667/625000000) (imul_py (-9020511833/10000000000) (-2255071831/2500000000) pt215.1 hd20.1 (by norm_num)) (imul_nx (-7613163/2500000000) (7613163/2500000000) pt215.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-547491633/1250000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2126270557/5000000000) := sin_encl2 _ (1837/512) (iadd (-547491633/1250000000) (-2126270557/5000000000) (imul_py (-4316290803/10000000000) (-34529467/80000000) pt215.2 hd20.1 (by norm_num)) (imul_nx (-63642261/10000000000) (63642261/10000000000) pt215.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-488510307/2500000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1918261451/10000000000) := imul_px (-488510307/2500000000) (-1918261451/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-118199693/1250000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-907412203/10000000000) := imul_px (-118199693/1250000000) (-907412203/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-5822588349/2500000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-11306320251/5000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (13884849571/5000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (2848109211/1000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3491003/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1766387/8388608) := rpow_mid 21 (by norm_num) rp161 rp162 h1 h2
  have hx21 : (3815931/1048576) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (3831301/1048576) := imul_nn (3815931/1048576) (3831301/1048576) hT hL21 (by norm_num)
  have hd21 := dtrig _ (1867/512) (7685/1048576) (by norm_num) hx21
  have hc21 : (-8787719793/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-2179145563/2500000000) := cos_encl2 _ (1867/512) (isub (-8787719793/10000000000) (-2179145563/2500000000) (imul_py (-8752268553/10000000000) (-2188008373/2500000000) pt216.1 hd21.1 (by norm_num)) (imul_nx (-886281/250000000) (886281/250000000) pt216.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-4901272013/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4772851573/10000000000) := sin_encl2 _ (1867/512) (iadd (-4901272013/10000000000) (-4772851573/10000000000) (imul_py (-4837126749/10000000000) (-4836996837/10000000000) pt216.2 hd21.1 (by norm_num)) (imul_nx (-4009079/625000000) (4009079/625000000) pt216.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-1850427867/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-90687319/500000000) := imul_px (-1850427867/10000000000) (-90687319/500000000) hp21 hc21 (by norm_num)
  have hi21 : (-1032059571/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-39725397/400000000) := imul_px (-1032059571/10000000000) (-39725397/400000000) hp21 hs21 (by norm_num)
  have hS21 : (-25140781263/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-12213193441/5000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (26737639571/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (5497591437/2000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3408261/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (862417/4194304) := rpow_mid 22 (by norm_num) rp163 rp164 h1 h2
  have hx22 : (1937119/524288) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (1944865/524288) := imul_nn (1937119/524288) (1944865/524288) hT hL22 (by norm_num)
  have hd22 := dtrig _ (3791/1024) (3873/524288) (by norm_num) hx22
  have hc22 : (-2127217979/2500000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-8430092099/10000000000) := cos_encl2 _ (3791/1024) (isub (-2127217979/2500000000) (-8430092099/10000000000) (imul_py (-1693919511/2000000000) (-423468323/500000000) pt217.1 hd22.1 (by norm_num)) (imul_nx (-39274361/10000000000) (39274361/10000000000) pt217.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-107582727/200000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-5253858719/10000000000) := sin_encl2 _ (3791/1024) (iadd (-107582727/200000000) (-5253858719/10000000000) (imul_py (-5316570067/10000000000) (-2658212501/5000000000) pt217.2 hd22.1 (by norm_num)) (imul_nx (-62566283/10000000000) (62566283/10000000000) pt217.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-874781107/5000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-1712557919/10000000000) := imul_px (-874781107/5000000000) (-1712557919/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-138254721/1250000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1067311869/10000000000) := imul_px (-138254721/1250000000) (-1067311869/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-26890343477/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-26138944801/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (25631601803/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (6605161329/2500000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3331031/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (3372085/16777216) := rpow_mid 23 (by norm_num) rp165 rp166 h1 h2
  have hx23 : (3929953/1048576) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (3945631/1048576) := imul_nn (3929953/1048576) (3945631/1048576) hT hL23 (by norm_num)
  have hd23 := dtrig _ (7691/2048) (7839/1048576) (by norm_num) hx23
  have hc23 : (-8217834217/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-4065744939/5000000000) := cos_encl2 _ (7691/2048) (isub (-8217834217/10000000000) (-4065744939/5000000000) (imul_py (-8174776267/10000000000) (-2043636957/2500000000) pt218.1 hd23.1 (by norm_num)) (imul_nx (-861159/200000000) (861159/200000000) pt218.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-5820716971/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-569832917/1000000000) := sin_encl2 _ (7691/2048) (iadd (-5820716971/10000000000) (-569832917/1000000000) (imul_py (-1151920709/2000000000) (-1439860649/2500000000) pt218.2 hd23.1 (by norm_num)) (imul_nx (-30556713/5000000000) (30556713/5000000000) pt218.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-1651718349/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-1614466003/10000000000) := imul_px (-1651718349/10000000000) (-1614466003/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-116991713/1000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-565687153/5000000000) := imul_px (-116991713/1000000000) (-565687153/5000000000) hp23 hs23 (by norm_num)
  have hS23 : (-14271030913/5000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-6938352701/2500000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (24461684673/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (2528927101/1000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (407341/2097152) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (206215/1048576) := rpow_mid 24 (by norm_num) rp167 rp168 h1 h2
  have hx24 : (1991581/524288) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (1999459/524288) := imul_nn (1991581/524288) (1999459/524288) hT hL24 (by norm_num)
  have hd24 := dtrig _ (7795/2048) (3939/524288) (by norm_num) hx24
  have hc24 : (-7918217963/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (-782532799/1000000000) := cos_encl2 _ (7795/2048) (isub (-7918217963/10000000000) (-782532799/1000000000) (imul_py (-7871884061/10000000000) (-1967915473/2500000000) pt219.1 hd24.1 (by norm_num)) (imul_nx (-23166951/5000000000) (23166951/5000000000) pt219.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24 : (-778283461/1250000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (-1526952493/2500000000) := sin_encl2 _ (7795/2048) (iadd (-778283461/1250000000) (-1526952493/2500000000) (imul_py (-3083562929/5000000000) (-3083475901/5000000000) pt219.2 hd24.1 (by norm_num)) (imul_nx (-5914183/1000000000) (5914183/1000000000) pt219.1 hd24.2 (by norm_num)) (by norm_num))
  have hr24 : (-1557212179/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (-379988781/2500000000) := imul_px (-1557212179/10000000000) (-379988781/2500000000) hp24 hc24 (by norm_num)
  have hi24 : (-61223497/500000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (-593176227/5000000000) := imul_px (-61223497/500000000) (-593176227/5000000000) hp24 hs24 (by norm_num)
  have hS24 : (-6019854801/2000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (-3659170741/1250000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (23237214733/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (6025729639/2500000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (3190853/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (6311/32768) := rpow_mid 25 (by norm_num) rp169 rp170 h1 h2
  have hx25 : (1008549/262144) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (1012571/262144) := imul_nn (1008549/262144) (1012571/262144) hT hL25 (by norm_num)
  have hd25 := dtrig _ (7895/2048) (2011/262144) (by norm_num) hx25
  have hc25 : (-1522338731/2000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (-938883571/1250000000) := cos_encl2 _ (7895/2048) (isub (-1522338731/2000000000) (-938883571/1250000000) (imul_py (-189037309/250000000) (-7561269863/10000000000) pt220.1 hd25.1 (by norm_num)) (imul_nx (-10040259/2000000000) (10040259/2000000000) pt220.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25 : (-412624941/625000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (-3242896347/5000000000) := sin_encl2 _ (7895/2048) (iadd (-412624941/625000000) (-3242896347/5000000000) (imul_py (-3271996077/5000000000) (-1635949899/2500000000) pt220.2 hd25.1 (by norm_num)) (imul_nx (-29003451/5000000000) (29003451/5000000000) pt220.1 hd25.2 (by norm_num)) (by norm_num))
  have hr25 : (-1465985067/10000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (-714263787/5000000000) := imul_px (-1465985067/10000000000) (-714263787/5000000000) hp25 hc25 (by norm_num)
  have hi25 : (-635760743/5000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (-77095669/625000000) := imul_px (-635760743/5000000000) (-77095669/625000000) hp25 hs25 (by norm_num)
  have hS25 : (-493207173/156250000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (-15350946751/5000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (21965693247/10000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (5717346963/2500000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (3126971/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (791757/4194304) := rpow_mid 26 (by norm_num) rp171 rp172 h1 h2
  have hx26 : (4083149/1048576) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (4099635/1048576) := imul_nn (4083149/1048576) (4099635/1048576) hT hL26 (by norm_num)
  have hd26 := dtrig _ (7991/2048) (8243/1048576) (by norm_num) hx26
  have hc26 : (-7300721303/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-3596076661/5000000000) := cos_encl2 _ (7991/2048) (isub (-7300721303/10000000000) (-3596076661/5000000000) (imul_py (-1811637317/2500000000) (-7246325357/10000000000) pt221.1 hd26.1 (by norm_num)) (imul_nx (-10834407/2000000000) (10834407/2000000000) pt221.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26 : (-6948085313/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (-1366788029/2000000000) := sin_encl2 _ (7991/2048) (iadd (-6948085313/10000000000) (-1366788029/2000000000) (imul_py (-6891119193/10000000000) (-1378181253/2000000000) pt221.2 hd26.1 (by norm_num)) (imul_nx (-1424153/250000000) (1424153/250000000) pt221.1 hd26.2 (by norm_num)) (by norm_num))
  have hr26 : (-1378154087/10000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-1340487889/10000000000) := imul_px (-1378154087/10000000000) (-1340487889/10000000000) hp26 hc26 (by norm_num)
  have hi26 : (-1311587139/10000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (-636861701/5000000000) := imul_px (-1311587139/10000000000) (-636861701/5000000000) hp26 hs26 (by norm_num)
  have hS26 : (-32943413159/10000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (-32042381391/10000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (5163526527/2500000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (431913289/200000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (3066709/16777216) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (3106451/16777216) := rpow_mid 27 (by norm_num) rp173 rp174 h1 h2
  have hx27 : (4130893/1048576) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (4147123/1048576) := imul_nn (4130893/1048576) (4147123/1048576) hT hL27 (by norm_num)
  have hd27 := dtrig _ (2021/512) (8115/1048576) (by norm_num) hx27
  have hc27 : (-139641629/200000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-274809229/400000000) := cos_encl2 _ (2021/512) (isub (-139641629/200000000) (-274809229/400000000) (imul_py (-6926259797/10000000000) (-3463026189/5000000000) pt222.1 hd27.1 (by norm_num)) (imul_nx (-55821653/10000000000) (55821653/10000000000) pt222.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27 : (-1816643007/2500000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (-7159150443/10000000000) := sin_encl2 _ (2021/512) (iadd (-1816643007/2500000000) (-7159150443/10000000000) (imul_py (-3606484619/5000000000) (-7212753233/10000000000) pt222.2 hd27.1 (by norm_num)) (imul_nx (-5360279/1000000000) (5360279/1000000000) pt222.1 hd27.2 (by norm_num)) (by norm_num))
  have hr27 : (-64639729/500000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-251162033/2000000000) := imul_px (-64639729/500000000) (-251162033/2000000000) hp27 hc27 (by norm_num)
  have hi27 : (-269094109/2000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (-1308621829/10000000000) := imul_px (-269094109/2000000000) (-1308621829/10000000000) hp27 hs27 (by norm_num)
  have hS27 : (-34236207739/10000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (-8324547889/2500000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (19308635563/10000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (20287042621/10000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (1504869/8388608) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (3049175/16777216) := rpow_mid 28 (by norm_num) rp175 rp176 h1 h2
  have hx28 : (1044067/262144) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (1048221/262144) := imul_nn (1044067/262144) (1048221/262144) hT hL28 (by norm_num)
  have hd28 := dtrig _ (8173/2048) (2077/262144) (by norm_num) hx28
  have hc28 : (-6665844459/10000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-6546678339/10000000000) := cos_encl2 _ (8173/2048) (isub (-6665844459/10000000000) (-6546678339/10000000000) (imul_py (-165159127/250000000) (-3303078859/5000000000) pt223.1 hd28.1 (by norm_num)) (imul_nx (-59479379/10000000000) (59479379/10000000000) pt223.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28 : (-7559402439/10000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (-1863620169/2500000000) := sin_encl2 _ (8173/2048) (iadd (-7559402439/10000000000) (-1863620169/2500000000) (imul_py (-3753529687/5000000000) (-7506823741/10000000000) pt223.2 hd28.1 (by norm_num)) (imul_nx (-10468613/2000000000) (10468613/2000000000) pt223.1 hd28.2 (by norm_num)) (by norm_num))
  have hr28 : (-1211483853/10000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-1174437199/10000000000) := imul_px (-1211483853/10000000000) (-1174437199/10000000000) hp28 hc28 (by norm_num)
  have hi28 : (-686941771/5000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (-668645911/5000000000) := imul_px (-686941771/5000000000) (-668645911/5000000000) hp28 hs28 (by norm_num)
  have hS28 : (-4430961449/1250000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (-6894525751/2000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (17934752021/10000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (18949750799/10000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (2955769/16777216) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (1497455/8388608) := rpow_mid 29 (by norm_num) rp177 rp178 h1 h2
  have hx29 : (4220177/1048576) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (4237039/1048576) := imul_nn (4220177/1048576) (4237039/1048576) hT hL29 (by norm_num)
  have hd29 := dtrig _ (8259/2048) (8431/1048576) (by norm_num) hx29
  have hc29 : (-634793273/1000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-3111328131/5000000000) := cos_encl2 _ (8259/2048) (isub (-634793273/1000000000) (-3111328131/5000000000) (imul_py (-3142698041/5000000000) (-628519291/1000000000) pt224.1 hd29.1 (by norm_num)) (imul_nx (-7817081/1250000000) (7817081/1250000000) pt224.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29 : (-7828313057/10000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (-7726987093/10000000000) := sin_encl2 _ (8259/2048) (iadd (-7828313057/10000000000) (-7726987093/10000000000) (imul_py (-7777775781/10000000000) (-7777524369/10000000000) pt224.2 hd29.1 (by norm_num)) (imul_nx (-12634319/2500000000) (12634319/2500000000) pt224.1 hd29.2 (by norm_num)) (by norm_num))
  have hr29 : (-566586471/5000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-274073101/2500000000) := imul_px (-566586471/5000000000) (-274073101/2500000000) hp29 hc29 (by norm_num)
  have hi29 : (-349359111/2500000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (-680660871/5000000000) := imul_px (-349359111/2500000000) (-680660871/5000000000) hp29 hs29 (by norm_num)
  have hS29 : (-18290432267/5000000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (-35568921159/10000000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (16537315577/10000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (17588429057/10000000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (1452275/8388608) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (1471701/8388608) := rpow_mid 30 (by norm_num) rp179 rp180 h1 h2
  have hx30 : (4262511/1048576) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (4279697/1048576) := imul_nn (4262511/1048576) (4279697/1048576) hT hL30 (by norm_num)
  have hd30 := dtrig _ (4171/1024) (8593/1048576) (by norm_num) hx30
  have hc30 : (-188465049/312500000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-2949567769/5000000000) := cos_encl2 _ (4171/1024) (isub (-188465049/312500000) (-2949567769/5000000000) (imul_py (-5965108703/10000000000) (-5964908403/10000000000) pt225.1 hd30.1 (by norm_num)) (imul_nx (-13154573/2000000000) (13154573/2000000000) pt225.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30 : (-4037466791/5000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-7976896861/10000000000) := sin_encl2 _ (4171/1024) (iadd (-4037466791/5000000000) (-7976896861/10000000000) (imul_py (-8026049973/10000000000) (-802578047/1000000000) pt225.2 hd30.1 (by norm_num)) (imul_nx (-48883609/10000000000) (48883609/10000000000) pt225.1 hd30.2 (by norm_num)) (by norm_num))
  have hr30 : (-52903023/500000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-1021285899/10000000000) := imul_px (-52903023/500000000) (-1021285899/10000000000) hp30 hc30 (by norm_num)
  have hi30 : (-708334913/5000000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-345249411/2500000000) := imul_px (-708334913/5000000000) (-345249411/2500000000) hp30 hs30 (by norm_num)
  have hS30 : (-18819462497/5000000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-18295103529/5000000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (15120645751/10000000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (16207431413/10000000000) := SI_step 29 hI29 hi30 (by norm_num)
  have hL31 := logb31
  have hp31 : (2855855/16777216) ≤ (((31:ℕ)):ℝ)^(-σ) ∧ (((31:ℕ)):ℝ)^(-σ) ≤ (2894427/16777216) := rpow_mid 31 (by norm_num) rp181 rp182 h1 h2
  have hx31 : (4304077/1048576) ≤ t * Real.log (((31:ℕ)):ℝ) ∧ t * Real.log (((31:ℕ)):ℝ) ≤ (4321075/1048576) := imul_nn (4304077/1048576) (4321075/1048576) hT hL31 (by norm_num)
  have hd31 := dtrig _ (8423/2048) (8499/1048576) (by norm_num) hx31
  have hc31 : (-1427501061/2500000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ≤ (-278799521/500000000) := cos_encl2 _ (8423/2048) (isub (-1427501061/2500000000) (-278799521/500000000) (imul_py (-2821545007/5000000000) (-112858093/200000000) pt226.1 hd31.1 (by norm_num)) (imul_nx (-6691423/1000000000) (6691423/1000000000) pt226.2 hd31.2 (by norm_num)) (by norm_num))
  have hs31 : (-415068769/500000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ≤ (-8209626571/10000000000) := sin_encl2 _ (8423/2048) (iadd (-415068769/500000000) (-8209626571/10000000000) (imul_py (-4127818283/5000000000) (-1651073077/2000000000) pt226.2 hd31.1 (by norm_num)) (imul_nx (-22869407/5000000000) (22869407/5000000000) pt226.1 hd31.2 (by norm_num)) (by norm_num))
  have hr31 : (-985097317/10000000000) ≤ rr 31 σ t ∧ rr 31 σ t ≤ (-949157483/10000000000) := imul_px (-985097317/10000000000) (-949157483/10000000000) hp31 hc31 (by norm_num)
  have hi31 : (-89510251/625000000) ≤ ii 31 σ t ∧ ii 31 σ t ≤ (-1397460883/10000000000) := imul_px (-89510251/625000000) (-1397460883/10000000000) hp31 hs31 (by norm_num)
  have hS31 : (-38624022311/10000000000) ≤ SR 31 σ t ∧ SR 31 σ t ≤ (-37539364541/10000000000) := SR_step 30 hS30 hr31 (by norm_num)
  have hI31 : (2737696347/2000000000) ≤ SI 31 σ t ∧ SI 31 σ t ≤ (1480997053/1000000000) := SI_step 30 hI30 hi31 (by norm_num)
  have hL32 := logb32
  have hp32 : (702371/4194304) ≤ (((32:ℕ)):ℝ)^(-σ) ∧ (((32:ℕ)):ℝ)^(-σ) ≤ (1423891/8388608) := rpow_mid 32 (by norm_num) rp183 rp184 h1 h2
  have hx32 : (2171935/524288) ≤ t * Real.log (((32:ℕ)):ℝ) ∧ t * Real.log (((32:ℕ)):ℝ) ≤ (2180577/524288) := imul_nn (2171935/524288) (2180577/524288) hT hL32 (by norm_num)
  have hd32 := dtrig _ (8501/2048) (4321/524288) (by norm_num) hx32
  have hc32 : (-5394411741/10000000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ≤ (-5254707617/10000000000) := cos_encl2 _ (8501/2048) (isub (-5394411741/10000000000) (-5254707617/10000000000) (imul_py (-5324650099/10000000000) (-5324469259/10000000000) pt227.1 hd32.1 (by norm_num)) (imul_nx (-34880821/5000000000) (34880821/5000000000) pt227.2 hd32.2 (by norm_num)) (by norm_num))
  have hs32 : (-8508404069/10000000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ≤ (-6736279/8000000) := sin_encl2 _ (8501/2048) (iadd (-8508404069/10000000000) (-6736279/8000000) (imul_py (-2116130037/2500000000) (-8464232671/10000000000) pt227.2 hd32.1 (by norm_num)) (imul_nx (-43883921/10000000000) (43883921/10000000000) pt227.1 hd32.2 (by norm_num)) (by norm_num))
  have hr32 : (-91565303/1000000000) ≤ rr 32 σ t ∧ rr 32 σ t ≤ (-439972191/5000000000) := imul_px (-91565303/1000000000) (-439972191/5000000000) hp32 hc32 (by norm_num)
  have hi32 : (-1444225309/10000000000) ≤ ii 32 σ t ∧ ii 32 σ t ≤ (-1410057251/10000000000) := imul_px (-1444225309/10000000000) (-1410057251/10000000000) hp32 hs32 (by norm_num)
  have hS32 : (-39539675341/10000000000) ≤ SR 32 σ t ∧ SR 32 σ t ≤ (-38419308923/10000000000) := SR_step 31 hS31 hr32 (by norm_num)
  have hI32 : (6122128213/5000000000) ≤ SI 32 σ t ∧ SI 32 σ t ≤ (13399913279/10000000000) := SI_step 31 hI31 hi32 (by norm_num)
  have hL33 := logb33
  have hp33 : (2765259/16777216) ≤ (((33:ℕ)):ℝ)^(-σ) ∧ (((33:ℕ)):ℝ)^(-σ) ≤ (2803291/16777216) := rpow_mid 33 (by norm_num) rp185 rp186 h1 h2
  have hx33 : (4382199/1048576) ≤ t * Real.log (((33:ℕ)):ℝ) ∧ t * Real.log (((33:ℕ)):ℝ) ≤ (4399625/1048576) := imul_nn (4382199/1048576) (4399625/1048576) hT hL33 (by norm_num)
  have hd33 := dtrig _ (67/16) (8713/1048576) (by norm_num) hx33
  have hc33 : (-63538461/125000000) ≤ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ≤ (-4939088793/10000000000) := cos_encl2 _ (67/16) (isub (-63538461/125000000) (-4939088793/10000000000) (imul_py (-5011169337/10000000000) (-313187271/625000000) pt228.1 hd33.1 (by norm_num)) (imul_nx (-71907543/10000000000) (71907543/10000000000) pt228.2 hd33.2 (by norm_num)) (by norm_num))
  have hs33 : (-108692943/125000000) ≤ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ≤ (-4305928711/5000000000) := sin_encl2 _ (67/16) (iadd (-108692943/125000000) (-4305928711/5000000000) (imul_py (-270431119/312500000) (-4326748527/5000000000) pt228.2 hd33.1 (by norm_num)) (imul_nx (-2602477/625000000) (2602477/625000000) pt228.1 hd33.2 (by norm_num)) (by norm_num))
  have hr33 : (-212331767/2500000000) ≤ rr 33 σ t ∧ rr 33 σ t ≤ (-814071877/10000000000) := imul_px (-212331767/2500000000) (-814071877/10000000000) hp33 hc33 (by norm_num)
  have hi33 : (-1452913041/10000000000) ≤ ii 33 σ t ∧ ii 33 σ t ≤ (-709712989/5000000000) := imul_px (-1452913041/10000000000) (-709712989/5000000000) hp33 hs33 (by norm_num)
  have hS33 : (-40389002409/10000000000) ≤ SR 33 σ t ∧ SR 33 σ t ≤ (-24520863/6250000) := SR_step 32 hS32 hr33 (by norm_num)
  have hI33 : (2158268677/2000000000) ≤ SI 33 σ t ∧ SI 33 σ t ≤ (11980487301/10000000000) := SI_step 32 hI32 hi33 (by norm_num)
  have hL34 := logb34
  have hp34 : (2723019/16777216) ≤ (((34:ℕ)):ℝ)^(-σ) ∧ (((34:ℕ)):ℝ)^(-σ) ≤ (2760793/16777216) := rpow_mid 34 (by norm_num) rp187 rp188 h1 h2
  have hx34 : (4419387/1048576) ≤ t * Real.log (((34:ℕ)):ℝ) ∧ t * Real.log (((34:ℕ)):ℝ) ≤ (4437189/1048576) := imul_nn (4419387/1048576) (4437189/1048576) hT hL34 (by norm_num)
  have hd34 := dtrig _ (8649/2048) (8901/1048576) (by norm_num) hx34
  have hc34 : (-2387259711/5000000000) ≤ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ≤ (-4624493389/10000000000) := cos_encl2 _ (8649/2048) (isub (-2387259711/5000000000) (-4624493389/10000000000) (imul_py (-2349795533/5000000000) (-939884349/2000000000) pt229.1 hd34.1 (by norm_num)) (imul_nx (-18732089/2500000000) (18732089/2500000000) pt229.2 hd34.2 (by norm_num)) (by norm_num))
  have hs34 : (-4433387547/5000000000) ≤ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ≤ (-137291729/156250000) := sin_encl2 _ (8649/2048) (iadd (-4433387547/5000000000) (-137291729/156250000) (imul_py (-4413440943/5000000000) (-1103320483/1250000000) pt229.2 hd34.1 (by norm_num)) (imul_nx (-4986651/1250000000) (4986651/1250000000) pt229.1 hd34.2 (by norm_num)) (by norm_num))
  have hr34 : (-785676229/10000000000) ≤ rr 34 σ t ∧ rr 34 σ t ≤ (-375288229/5000000000) := imul_px (-785676229/10000000000) (-375288229/5000000000) hp34 hc34 (by norm_num)
  have hi34 : (-729540903/5000000000) ≤ ii 34 σ t ∧ ii 34 σ t ≤ (-356529223/2500000000) := imul_px (-729540903/5000000000) (-356529223/2500000000) hp34 hs34 (by norm_num)
  have hS34 : (-20587339319/5000000000) ≤ SR 34 σ t ∧ SR 34 σ t ≤ (-19991978629/5000000000) := SR_step 33 hS33 hr34 (by norm_num)
  have hI34 : (9332261579/10000000000) ≤ SI 34 σ t ∧ SI 34 σ t ≤ (10554370409/10000000000) := SI_step 33 hI33 hi34 (by norm_num)
  have hL35 := logb35
  have hp35 : (1341311/8388608) ≤ (((35:ℕ)):ℝ)^(-σ) ∧ (((35:ℕ)):ℝ)^(-σ) ≤ (2720143/16777216) := rpow_mid 35 (by norm_num) rp189 rp190 h1 h2
  have hx35 : (4456187/1048576) ≤ t * Real.log (((35:ℕ)):ℝ) ∧ t * Real.log (((35:ℕ)):ℝ) ≤ (4474117/1048576) := imul_nn (4456187/1048576) (4474117/1048576) hT hL35 (by norm_num)
  have hd35 := dtrig _ (8721/2048) (8965/1048576) (by norm_num) hx35
  have hc35 : (-1115815931/2500000000) ≤ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ≤ (-4309437879/10000000000) := cos_encl2 _ (8721/2048) (isub (-1115815931/2500000000) (-4309437879/10000000000) (imul_py (-4386430961/10000000000) (-2193135321/5000000000) pt230.1 hd35.1 (by norm_num)) (imul_nx (-76832763/10000000000) (76832763/10000000000) pt230.2 hd35.2 (by norm_num)) (by norm_num))
  have hs35 : (-2256029049/2500000000) ≤ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ≤ (-2237195623/2500000000) := sin_encl2 _ (8721/2048) (iadd (-2256029049/2500000000) (-2237195623/2500000000) (imul_py (-8986613569/10000000000) (-8986285119/10000000000) pt230.2 hd35.1 (by norm_num)) (imul_nx (-37502627/10000000000) (37502627/10000000000) pt230.1 hd35.2 (by norm_num)) (by norm_num))
  have hr35 : (-4522769/62500000) ≤ rr 35 σ t ∧ rr 35 σ t ≤ (-68906503/1000000000) := imul_px (-4522769/62500000) (-68906503/1000000000) hp35 hc35 (by norm_num)
  have hi35 : (-1463108451/10000000000) ≤ ii 35 σ t ∧ ii 35 σ t ≤ (-143088107/1000000000) := imul_px (-1463108451/10000000000) (-143088107/1000000000) hp35 hs35 (by norm_num)
  have hS35 : (-20949160839/5000000000) ≤ SR 35 σ t ∧ SR 35 σ t ≤ (-2542063893/625000000) := SR_step 34 hS34 hr35 (by norm_num)
  have hI35 : (983644141/1250000000) ≤ SI 35 σ t ∧ SI 35 σ t ≤ (9123489339/10000000000) := SI_step 34 hI34 hi35 (by norm_num)
  have hL36 := logb36
  have hp36 : (82623/524288) ≤ (((36:ℕ)):ℝ)^(-σ) ∧ (((36:ℕ)):ℝ)^(-σ) ≤ (670303/4194304) := rpow_mid 36 (by norm_num) rp191 rp192 h1 h2
  have hx36 : (561437/131072) ≤ t * Real.log (((36:ℕ)):ℝ) ∧ t * Real.log (((36:ℕ)):ℝ) ≤ (563683/131072) := imul_nn (561437/131072) (563683/131072) hT hL36 (by norm_num)
  have hd36 := dtrig _ (4395/1024) (1123/131072) (by norm_num) hx36
  have hc36 : (-207972257/500000000) ≤ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ≤ (-2001429813/5000000000) := cos_encl2 _ (4395/1024) (isub (-207972257/500000000) (-2001429813/5000000000) (imul_py (-2040613641/5000000000) (-1020269371/2500000000) pt231.1 hd36.1 (by norm_num)) (imul_nx (-39108929/5000000000) (39108929/5000000000) pt231.2 hd36.2 (by norm_num)) (by norm_num))
  have hs36 : (-9164237901/10000000000) ≤ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ≤ (-454698423/500000000) := sin_encl2 _ (4395/1024) (iadd (-9164237901/10000000000) (-454698423/500000000) (imul_py (-28528971/31250000) (-9128935641/10000000000) pt231.2 hd36.1 (by norm_num)) (imul_nx (-34967181/10000000000) (34967181/10000000000) pt231.1 hd36.2 (by norm_num)) (by norm_num))
  have hr36 : (-41545757/625000000) ≤ rr 36 σ t ∧ rr 36 σ t ≤ (-126162823/2000000000) := imul_px (-41545757/625000000) (-126162823/2000000000) hp36 hc36 (by norm_num)
  have hi36 : (-1464561501/10000000000) ≤ ii 36 σ t ∧ ii 36 σ t ≤ (-286625273/2000000000) := imul_px (-1464561501/10000000000) (-286625273/2000000000) hp36 hs36 (by norm_num)
  have hS36 : (-4256305379/1000000000) ≤ SR 36 σ t ∧ SR 36 σ t ≤ (-41303836403/10000000000) := SR_step 35 hS35 hr36 (by norm_num)
  have hI36 : (6404591627/10000000000) ≤ SI 36 σ t ∧ SI 36 σ t ≤ (3845181487/5000000000) := SI_step 35 hI35 hi36 (by norm_num)
  have hL37 := logb37
  have hp37 : (2606847/16777216) ≤ (((37:ℕ)):ℝ)^(-σ) ∧ (((37:ℕ)):ℝ)^(-σ) ≤ (1321941/8388608) := rpow_mid 37 (by norm_num) rp193 rp194 h1 h2
  have hx37 : (4525837/1048576) ≤ t * Real.log (((37:ℕ)):ℝ) ∧ t * Real.log (((37:ℕ)):ℝ) ≤ (4543731/1048576) := imul_nn (4525837/1048576) (4543731/1048576) hT hL37 (by norm_num)
  have hd37 := dtrig _ (8857/2048) (8947/1048576) (by norm_num) hx37
  have hc37 : (-120607099/312500000) ≤ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ≤ (-3701303403/10000000000) := cos_encl2 _ (8857/2048) (isub (-120607099/312500000) (-3701303403/10000000000) (imul_py (-1890217047/5000000000) (-3780296477/10000000000) pt232.1 hd37.1 (by norm_num)) (imul_nx (-39496537/5000000000) (39496537/5000000000) pt232.2 hd37.2 (by norm_num)) (by norm_num))
  have hs37 : (-9290135349/10000000000) ≤ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ≤ (-184505701/200000000) := sin_encl2 _ (8857/2048) (iadd (-9290135349/10000000000) (-184505701/200000000) (imul_py (-9257878703/10000000000) (-144649089/156250000) pt232.2 hd37.1 (by norm_num)) (imul_nx (-16128323/5000000000) (16128323/5000000000) pt232.1 hd37.2 (by norm_num)) (by norm_num))
  have hr37 : (-19006189/312500000) ≤ rr 37 σ t ∧ rr 37 σ t ≤ (-575109223/10000000000) := imul_px (-19006189/312500000) (-575109223/10000000000) hp37 hc37 (by norm_num)
  have hi37 : (-58560423/400000000) ≤ ii 37 σ t ∧ ii 37 σ t ≤ (-716713269/5000000000) := imul_px (-58560423/400000000) (-716713269/5000000000) hp37 hs37 (by norm_num)
  have hS37 : (-21585625919/5000000000) ≤ SR 37 σ t ∧ SR 37 σ t ≤ (-20939472813/5000000000) := SR_step 36 hS36 hr37 (by norm_num)
  have hI37 : (1235145263/2500000000) ≤ SI 37 σ t ∧ SI 37 σ t ≤ (1564234109/2500000000) := SI_step 36 hI36 hi37 (by norm_num)
  have hL38 := logb38
  have hp38 : (1285623/8388608) ≤ (((38:ℕ)):ℝ)^(-σ) ∧ (((38:ℕ)):ℝ)^(-σ) ≤ (2608047/16777216) := rpow_mid 38 (by norm_num) rp195 rp196 h1 h2
  have hx38 : (4558985/1048576) ≤ t * Real.log (((38:ℕ)):ℝ) ∧ t * Real.log (((38:ℕ)):ℝ) ≤ (4577143/1048576) := imul_nn (4558985/1048576) (4577143/1048576) hT hL38 (by norm_num)
  have hd38 := dtrig _ (4461/1024) (9079/1048576) (by norm_num) hx38
  have hc38 : (-1782953603/5000000000) ≤ Real.cos (t * Real.log (((38:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((38:ℕ)):ℝ)) ≤ (-850865729/2500000000) := cos_encl2 _ (4461/1024) (isub (-1782953603/5000000000) (-850865729/2500000000) (imul_py (-3484750373/10000000000) (-3484619749/10000000000) pt233.1 hd38.1 (by norm_num)) (imul_nx (-81156833/10000000000) (81156833/10000000000) pt233.2 hd38.2 (by norm_num)) (by norm_num))
  have hs38 : (-9403353011/10000000000) ≤ Real.sin (t * Real.log (((38:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((38:ℕ)):ℝ)) ≤ (-14948251/16000000) := sin_encl2 _ (4461/1024) (iadd (-9403353011/10000000000) (-14948251/16000000) (imul_py (-1171647577/1250000000) (-937282927/1000000000) pt233.2 hd38.1 (by norm_num)) (imul_nx (-6034479/2000000000) (6034479/2000000000) pt233.1 hd38.2 (by norm_num)) (by norm_num))
  have hr38 : (-554326391/10000000000) ≤ rr 38 σ t ∧ rr 38 σ t ≤ (-104321723/2000000000) := imul_px (-554326391/10000000000) (-104321723/2000000000) hp38 hc38 (by norm_num)
  have hi38 : (-1461767353/10000000000) ≤ ii 38 σ t ∧ ii 38 σ t ≤ (-1431838817/10000000000) := imul_px (-1461767353/10000000000) (-1431838817/10000000000) hp38 hs38 (by norm_num)
  have hS38 : (-43725578229/10000000000) ≤ SR 38 σ t ∧ SR 38 σ t ≤ (-42400554241/10000000000) := SR_step 37 hS37 hr38 (by norm_num)
  have hI38 : (3478813699/10000000000) ≤ SI 38 σ t ∧ SI 38 σ t ≤ (4825097619/10000000000) := SI_step 37 hI37 hi38 (by norm_num)
  have hL39 := logb39
  have hp39 : (2537037/16777216) ≤ (((39:ℕ)):ℝ)^(-σ) ∧ (((39:ℕ)):ℝ)^(-σ) ≤ (1286805/8388608) := rpow_mid 39 (by norm_num) rp244 rp245 h1 h2
  have hx39 : (1147955/262144) ≤ t * Real.log (((39:ℕ)):ℝ) ∧ t * Real.log (((39:ℕ)):ℝ) ≤ (1152461/262144) := imul_nn (1147955/262144) (1152461/262144) hT hL39 (by norm_num)
  have hd39 := dtrig _ (4493/1024) (2253/262144) (by norm_num) hx39
  have hc39 : (-3271639119/10000000000) ≤ Real.cos (t * Real.log (((39:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((39:ℕ)):ℝ)) ≤ (-3108612559/10000000000) := cos_encl2 _ (4493/1024) (isub (-3271639119/10000000000) (-3108612559/10000000000) (imul_py (-3190184751/10000000000) (-3190066927/10000000000) pt234.1 hd39.1 (by norm_num)) (imul_nx (-2545449/312500000) (2545449/312500000) pt234.2 hd39.2 (by norm_num)) (by norm_num))
  have hs39 : (-190098061/200000000) ≤ Real.sin (t * Real.log (((39:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((39:ℕ)):ℝ)) ≤ (-590607303/625000000) := sin_encl2 _ (4493/1024) (iadd (-190098061/200000000) (-590607303/625000000) (imul_py (-1895496993/2000000000) (-9477134933/10000000000) pt234.2 hd39.1 (by norm_num)) (imul_nx (-5483617/2000000000) (5483617/2000000000) pt234.1 hd39.2 (by norm_num)) (by norm_num))
  have hr39 : (-501866529/10000000000) ≤ rr 39 σ t ∧ rr 39 σ t ≤ (-47008187/1000000000) := imul_px (-501866529/10000000000) (-47008187/1000000000) hp39 hc39 (by norm_num)
  have hi39 : (-1458043667/10000000000) ≤ ii 39 σ t ∧ ii 39 σ t ≤ (-1428978519/10000000000) := imul_px (-1458043667/10000000000) (-1428978519/10000000000) hp39 hs39 (by norm_num)
  have hS39 : (-22113722379/5000000000) ≤ SR 39 σ t ∧ SR 39 σ t ≤ (-42870636111/10000000000) := SR_step 38 hS38 hr39 (by norm_num)
  have hI39 : (126298127/625000000) ≤ SI 39 σ t ∧ SI 39 σ t ≤ (33961191/100000000) := SI_step 38 hI38 hi39 (by norm_num)
  have e1 := imul_nx (10382732183/5000000000) (21595432011/10000000000) hM hS39 (by norm_num)
  have e2 := imul_nn (1207725839/5000000000) (101883573/250000000) hT hI39 (by norm_num)
  have e3 := icmul (-19572794631/10000000000) (-1833319293/1000000000) (((39:ℕ)):ℝ) (by positivity) hr39 (by norm_num)
  have hPR : (3608121413/10000000000) ≤ PRe 39 σ t ∧ PRe 39 σ t ≤ (7337582001/10000000000) := iadd (3608121413/10000000000) (7337582001/10000000000) (iadd (5795229011/2500000000) (25670774931/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-5307293371/1000000000) (-25621903613/5000000000) hT hS39 (by norm_num)
  have f2 := imul_py (-10364133/62500000) (-244702621/2500000000) hM hI39 (by norm_num)
  have f3 := icmul (-56863703013/10000000000) (-55730162241/10000000000) (((39:ℕ)):ℝ) (by positivity) hi39 (by norm_num)
  have hPI : (727207803/2000000000) ≤ PIm 39 σ t ∧ PIm 39 σ t ≤ (7278157067/10000000000) := isub (727207803/2000000000) (7278157067/10000000000) (isub (-26047061613/5000000000) (-24792772973/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3608121413/10000000000)^2 ≤ PRe 39 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (727207803/2000000000)^2 ≤ PIm 39 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 39 σ t (131/256) (33/64) (6/5) (1286805/8388608) (3608121413/10000000000) (727207803/2000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp39.2 hdR hdI (by norm_num)

theorem cover (σ t : ℝ) (h1 : (65/128) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (381/320) ≤ t) (h4 : t ≤ (6/5)) : ZC σ t := by
  rcases le_total t (153/128) with g1 | g1
  · 
    rcases le_total σ (131/256) with g2 | g2
    · 
      exact bx0 σ t h1 g2 h3 g1
    · 
      exact bx1 σ t g2 h2 h3 g1
  · 
    rcases le_total σ (131/256) with g3 | g3
    · 
      exact bx2 σ t h1 g3 g1 h4
    · 
      exact bx3 σ t g3 h2 g1 h4

theorem zeta_ne_zero_rect (s : ℂ) : (65/128) ≤ s.re → s.re ≤ (33/64) → (381/320) ≤ |s.im| → |s.im| ≤ (6/5) → riemannZeta s ≠ 0 := by
  intro h1 h2 h0 h3
  exact zeta_of_ZC s (by linarith) (by linarith) (cover s.re |s.im| h1 h2 h0 h3)

end RB_T120_c79
end EM

#print axioms EM.RB_T120_c79.zeta_ne_zero_rect
