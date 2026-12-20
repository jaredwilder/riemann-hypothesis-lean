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

namespace RB_T120_c81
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

theorem pt0 : ((677336567/1000000000) ≤ Real.cos (1693/2048) ∧ Real.cos (1693/2048) ≤ (6773365671/10000000000)) ∧ ((2298979/3125000) ≤ Real.sin (1693/2048) ∧ Real.sin (1693/2048) ≤ (7356732801/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (11703757/16777216) ≤ (((2:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (133/256) 133 256 (11703757/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (11735495/16777216) :=
  rpow_hi 2 (by norm_num) (33/64) 132 256 (11735495/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((643304029/2500000000) ≤ Real.cos (671/512) ∧ Real.cos (671/512) ≤ (2573216117/10000000000)) ∧ ((2415814547/2500000000) ≤ Real.sin (671/512) ∧ Real.sin (671/512) ≤ (9663258189/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (9480699/16777216) ≤ (((3:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (133/256) 133 256 (9480699/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4760739/8388608) :=
  rpow_hi 3 (by norm_num) (33/64) 132 256 (4760739/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((-414584799/5000000000) ≤ Real.cos (3387/2048) ∧ Real.cos (3387/2048) ≤ (-829169597/10000000000)) ∧ ((9965564599/10000000000) ≤ Real.sin (3387/2048) ∧ Real.sin (3387/2048) ≤ (49827823/50000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (4082261/8388608) ≤ (((4:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (133/256) 133 256 (4082261/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2052215/4194304) :=
  rpow_hi 4 (by norm_num) (33/64) 132 256 (2052215/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-855190601/2500000000) ≤ Real.cos (983/512) ∧ Real.cos (983/512) ≤ (-3420762403/10000000000)) ∧ ((2349180503/2500000000) ≤ Real.sin (983/512) ∧ Real.sin (983/512) ≤ (9396722013/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (7270813/16777216) ≤ (((5:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (133/256) 133 256 (7270813/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (7316673/16777216) :=
  rpow_hi 5 (by norm_num) (33/64) 132 256 (7316673/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((-2685093557/5000000000) ≤ Real.cos (2189/1024) ∧ Real.cos (2189/1024) ≤ (-5370187113/10000000000)) ∧ ((8435703311/10000000000) ≤ Real.sin (2189/1024) ∧ Real.sin (2189/1024) ≤ (527231457/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (6613721/16777216) ≤ (((6:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (133/256) 133 256 (6613721/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3330089/8388608) :=
  rpow_hi 6 (by norm_num) (33/64) 132 256 (3330089/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-1363998413/2000000000) ≤ Real.cos (2377/1024) ∧ Real.cos (2377/1024) ≤ (-13320297/19531250)) ∧ ((7313529123/10000000000) ≤ Real.sin (2377/1024) ∧ Real.sin (2377/1024) ≤ (1828382281/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (1526177/4194304) ≤ (((7:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (133/256) 133 256 (1526177/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (6151293/16777216) :=
  rpow_hi 7 (by norm_num) (33/64) 132 256 (6151293/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-1578605297/2000000000) ≤ Real.cos (635/256) ∧ Real.cos (635/256) ≤ (-1973256621/2500000000)) ∧ ((1535010849/2500000000) ≤ Real.sin (635/256) ∧ Real.sin (635/256) ≤ (6140043397/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (5695557/16777216) ≤ (((8:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (133/256) 133 256 (5695557/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (5742015/16777216) :=
  rpow_hi 8 (by norm_num) (33/64) 132 256 (5742015/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((-1735142353/2000000000) ≤ Real.cos (671/256) ∧ Real.cos (671/256) ≤ (-2168927941/2500000000)) ∧ ((248656517/500000000) ≤ Real.sin (671/256) ∧ Real.sin (671/256) ≤ (4973130341/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (1339371/4194304) ≤ (((9:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (133/256) 133 256 (1339371/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2701835/8388608) :=
  rpow_hi 9 (by norm_num) (33/64) 132 256 (2701835/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((-4615901331/5000000000) ≤ Real.cos (2813/1024) ∧ Real.cos (2813/1024) ≤ (-9231802661/10000000000)) ∧ ((3843672673/10000000000) ≤ Real.sin (2813/1024) ∧ Real.sin (2813/1024) ≤ (1921836337/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (5072107/16777216) ≤ (((10:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (133/256) 133 256 (5072107/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (5117939/16777216) :=
  rpow_hi 10 (by norm_num) (33/64) 132 256 (5117939/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-2402117807/2500000000) ≤ Real.cos (5859/2048) ∧ Real.cos (5859/2048) ≤ (-9608471227/10000000000)) ∧ ((2770790621/10000000000) ≤ Real.sin (5859/2048) ∧ Real.sin (5859/2048) ≤ (1385395311/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (2413535/8388608) ≤ (((11:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (133/256) 133 256 (2413535/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2436251/8388608) :=
  rpow_hi 11 (by norm_num) (33/64) 132 256 (2436251/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-9843345629/10000000000) ≤ Real.cos (6071/2048) ∧ Real.cos (6071/2048) ≤ (-2460836407/2500000000)) ∧ ((1763107153/10000000000) ≤ Real.sin (6071/2048) ∧ Real.sin (6071/2048) ≤ (881553577/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (576715/2097152) ≤ (((12:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (133/256) 133 256 (576715/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4658727/16777216) :=
  rpow_hi 12 (by norm_num) (33/64) 132 256 (4658727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-2491694849/2500000000) ≤ Real.cos (6267/2048) ∧ Real.cos (6267/2048) ≤ (-1993355879/2000000000)) ∧ ((101804691/1250000000) ≤ Real.sin (6267/2048) ∧ Real.sin (6267/2048) ≤ (814437529/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (4425795/16777216) ≤ (((13:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (133/256) 133 256 (4425795/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2235183/8388608) :=
  rpow_hi 13 (by norm_num) (33/64) 132 256 (2235183/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((-4999882871/5000000000) ≤ Real.cos (403/128) ∧ Real.cos (403/128) ≤ (-9999765741/10000000000)) ∧ ((-6844793/1000000000) ≤ Real.sin (403/128) ∧ Real.sin (403/128) ≤ (-68447929/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (2129317/8388608) ≤ (((14:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 14 (by norm_num) (133/256) 133 256 (2129317/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (268923/1048576) :=
  rpow_hi 14 (by norm_num) (33/64) 132 256 (268923/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((-2490132797/2500000000) ≤ Real.cos (827/256) ∧ Real.cos (827/256) ≤ (-9960531187/10000000000)) ∧ ((-887591379/10000000000) ≤ Real.sin (827/256) ∧ Real.sin (827/256) ≤ (-443795689/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (4108691/16777216) ≤ (((15:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 15 (by norm_num) (133/256) 133 256 (4108691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2076195/8388608) :=
  rpow_hi 15 (by norm_num) (33/64) 132 256 (2076195/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((-2465623889/2500000000) ≤ Real.cos (3387/1024) ∧ Real.cos (3387/1024) ≤ (-1972499111/2000000000)) ∧ ((-1652628637/10000000000) ≤ Real.sin (3387/1024) ∧ Real.sin (3387/1024) ≤ (-413157159/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (3973211/16777216) ≤ (((16:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 16 (by norm_num) (133/256) 133 256 (3973211/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((16:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2008241/8388608) :=
  rpow_hi 16 (by norm_num) (33/64) 132 256 (2008241/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((-1943485977/2000000000) ≤ Real.cos (3461/1024) ∧ Real.cos (3461/1024) ≤ (-2429357471/2500000000)) ∧ ((-1180207231/5000000000) ≤ Real.sin (3461/1024) ∧ Real.sin (3461/1024) ≤ (-2360414461/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (962505/4194304) ≤ (((17:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 17 (by norm_num) (133/256) 133 256 (962505/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((17:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (1946435/8388608) :=
  rpow_hi 17 (by norm_num) (33/64) 132 256 (1946435/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((-4766751557/5000000000) ≤ Real.cos (3531/1024) ∧ Real.cos (3531/1024) ≤ (-9533503113/10000000000)) ∧ ((-3018661689/10000000000) ≤ Real.sin (3531/1024) ∧ Real.sin (3531/1024) ≤ (-377332711/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (934343/4194304) ≤ (((18:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 18 (by norm_num) (133/256) 133 256 (934343/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((18:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3779813/16777216) :=
  rpow_hi 18 (by norm_num) (33/64) 132 256 (3779813/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((-1863856081/2000000000) ≤ Real.cos (3597/1024) ∧ Real.cos (3597/1024) ≤ (-2329820101/2500000000)) ∧ ((-362643251/1000000000) ≤ Real.sin (3597/1024) ∧ Real.sin (3597/1024) ≤ (-3626432509/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (3633851/16777216) ≤ (((19:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 19 (by norm_num) (133/256) 133 256 (3633851/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((19:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3675893/16777216) :=
  rpow_hi 19 (by norm_num) (33/64) 132 256 (3675893/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((-4540362403/5000000000) ≤ Real.cos (7319/2048) ∧ Real.cos (7319/2048) ≤ (-1816144961/2000000000)) ∧ ((-1047032623/2500000000) ≤ Real.sin (7319/2048) ∧ Real.sin (7319/2048) ≤ (-4188130491/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (3538293/16777216) ≤ (((20:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 20 (by norm_num) (133/256) 133 256 (3538293/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((20:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3579947/16777216) :=
  rpow_hi 20 (by norm_num) (33/64) 132 256 (3579947/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((-1102772921/1250000000) ≤ Real.cos (3719/1024) ∧ Real.cos (3719/1024) ≤ (-8822183367/10000000000)) ∧ ((-4708405317/10000000000) ≤ Real.sin (3719/1024) ∧ Real.sin (3719/1024) ≤ (-1177101329/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp58 : (862433/4194304) ≤ (((21:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 21 (by norm_num) (133/256) 133 256 (862433/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((21:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (54547/262144) :=
  rpow_hi 21 (by norm_num) (33/64) 132 256 (54547/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt60 : ((-8546565541/10000000000) ≤ Real.cos (59/16) ∧ Real.cos (59/16) ≤ (-427328277/500000000)) ∧ ((-5191937737/10000000000) ≤ Real.sin (59/16) ∧ Real.sin (59/16) ≤ (-648992217/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp61 : (841839/4194304) ≤ (((22:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 22 (by norm_num) (133/256) 133 256 (841839/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((22:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (1704133/8388608) :=
  rpow_hi 22 (by norm_num) (33/64) 132 256 (1704133/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt63 : ((-41291327/50000000) ≤ Real.cos (7661/2048) ∧ Real.cos (7661/2048) ≤ (-8258265399/10000000000)) ∧ ((-5639242201/10000000000) ≤ Real.sin (7661/2048) ∧ Real.sin (7661/2048) ≤ (-28196211/50000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp64 : (3290481/16777216) ≤ (((23:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 23 (by norm_num) (133/256) 133 256 (3290481/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((23:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (832759/4194304) :=
  rpow_hi 23 (by norm_num) (33/64) 132 256 (832759/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt66 : ((-7961375041/10000000000) ≤ Real.cos (7765/2048) ∧ Real.cos (7765/2048) ≤ (-24879297/31250000)) ∧ ((-6051157531/10000000000) ≤ Real.sin (7765/2048) ∧ Real.sin (7765/2048) ≤ (-605115753/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp67 : (804631/4194304) ≤ (((24:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 24 (by norm_num) (133/256) 133 256 (804631/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((24:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3258733/16777216) :=
  rpow_hi 24 (by norm_num) (33/64) 132 256 (3258733/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt69 : ((-7659676917/10000000000) ≤ Real.cos (983/256) ∧ Real.cos (983/256) ≤ (-1914919229/2500000000)) ∧ ((-257151627/400000000) ≤ Real.sin (983/256) ∧ Real.sin (983/256) ≤ (-3214395337/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp70 : (3150983/16777216) ≤ (((25:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 25 (by norm_num) (133/256) 133 256 (3150983/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (((25:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (1595429/8388608) :=
  rpow_hi 25 (by norm_num) (33/64) 132 256 (1595429/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt72 : ((-1837506017/2500000000) ≤ Real.cos (995/256) ∧ Real.cos (995/256) ≤ (-7350024067/10000000000)) ∧ ((-6780644971/10000000000) ≤ Real.sin (995/256) ∧ Real.sin (995/256) ≤ (-678064497/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp73 : (3087427/16777216) ≤ (((26:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 26 (by norm_num) (133/256) 133 256 (3087427/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((26:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (48859/262144) :=
  rpow_hi 26 (by norm_num) (33/64) 132 256 (48859/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt75 : ((-3519056191/5000000000) ≤ Real.cos (2013/512) ∧ Real.cos (2013/512) ≤ (-7038112381/10000000000)) ∧ ((-7103870361/10000000000) ≤ Real.sin (2013/512) ∧ Real.sin (2013/512) ≤ (-177596759/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp76 : (378435/2097152) ≤ (((27:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 27 (by norm_num) (133/256) 133 256 (378435/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (((27:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (1533357/8388608) :=
  rpow_hi 27 (by norm_num) (33/64) 132 256 (1533357/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt78 : ((-3361425843/5000000000) ≤ Real.cos (8141/2048) ∧ Real.cos (8141/2048) ≤ (-1344570337/2000000000)) ∧ ((-7402922749/10000000000) ≤ Real.sin (8141/2048) ∧ Real.sin (8141/2048) ≤ (-1850730687/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp79 : (46419/262144) ≤ (((28:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 28 (by norm_num) (133/256) 133 256 (46419/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (((28:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3009743/16777216) :=
  rpow_hi 28 (by norm_num) (33/64) 132 256 (3009743/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt81 : ((-6406151639/10000000000) ≤ Real.cos (8227/2048) ∧ Real.cos (8227/2048) ≤ (-3203075819/5000000000)) ∧ ((-7678621047/10000000000) ≤ Real.sin (8227/2048) ∧ Real.sin (8227/2048) ≤ (-3839310523/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp82 : (2917145/16777216) ≤ (((29:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 29 (by norm_num) (133/256) 133 256 (2917145/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (((29:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (1477887/8388608) :=
  rpow_hi 29 (by norm_num) (33/64) 132 256 (1477887/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt84 : ((-6089782483/10000000000) ≤ Real.cos (4155/1024) ∧ Real.cos (4155/1024) ≤ (-3044891241/5000000000)) ∧ ((-396593461/500000000) ≤ Real.sin (4155/1024) ∧ Real.sin (4155/1024) ≤ (-7931869219/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp85 : (358277/2097152) ≤ (((30:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 30 (by norm_num) (133/256) 133 256 (358277/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (((30:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2904555/16777216) :=
  rpow_hi 30 (by norm_num) (33/64) 132 256 (2904555/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt87 : ((-5775377087/10000000000) ≤ Real.cos (4195/1024) ∧ Real.cos (4195/1024) ≤ (-2887688543/5000000000)) ∧ ((-816364009/1000000000) ≤ Real.sin (4195/1024) ∧ Real.sin (4195/1024) ≤ (-8163640089/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp88 : (1408901/8388608) ≤ (((31:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 31 (by norm_num) (133/256) 133 256 (1408901/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (((31:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (713965/4194304) :=
  rpow_hi 31 (by norm_num) (33/64) 132 256 (713965/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt90 : ((-5464434153/10000000000) ≤ Real.cos (8467/2048) ∧ Real.cos (8467/2048) ≤ (-683054269/1250000000)) ∧ ((-8374960263/10000000000) ≤ Real.sin (8467/2048) ∧ Real.sin (8467/2048) ≤ (-4187480131/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp91 : (2771705/16777216) ≤ (((32:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 32 (by norm_num) (133/256) 133 256 (2771705/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (((32:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2809489/16777216) :=
  rpow_hi 32 (by norm_num) (33/64) 132 256 (2809489/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt93 : ((-2574976909/5000000000) ≤ Real.cos (8543/2048) ∧ Real.cos (8543/2048) ≤ (-5149953817/10000000000)) ∧ ((-8571929519/10000000000) ≤ Real.sin (8543/2048) ∧ Real.sin (8543/2048) ≤ (-4285964759/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp94 : (2727747/16777216) ≤ (((33:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 33 (by norm_num) (133/256) 133 256 (2727747/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (((33:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (172829/1048576) :=
  rpow_hi 33 (by norm_num) (33/64) 132 256 (172829/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt96 : ((-4841204859/10000000000) ≤ Real.cos (1077/256) ∧ Real.cos (1077/256) ≤ (-2420602429/5000000000)) ∧ ((-8750013459/10000000000) ≤ Real.sin (1077/256) ∧ Real.sin (1077/256) ≤ (-4375006729/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp97 : (2685767/16777216) ≤ (((34:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 34 (by norm_num) (133/256) 133 256 (2685767/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (((34:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (170189/1048576) :=
  rpow_hi 34 (by norm_num) (33/64) 132 256 (170189/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp99 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (67/128) 134 256 (11672111/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp100 : (((2:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (5851881/8388608) :=
  rpow_hi 2 (by norm_num) (133/256) 133 256 (5851881/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (67/128) 134 256 (9440101/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp102 : (((3:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (18517/32768) :=
  rpow_hi 3 (by norm_num) (133/256) 133 256 (18517/32768) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp103 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (67/128) 134 256 (8120429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (((4:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (8164527/16777216) :=
  rpow_hi 4 (by norm_num) (133/256) 133 256 (8164527/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp105 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (67/128) 134 256 (3612623/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp106 : (((5:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (3635409/8388608) :=
  rpow_hi 5 (by norm_num) (133/256) 133 256 (3635409/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp107 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (67/128) 134 256 (820949/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp108 : (((6:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (3306863/8388608) :=
  rpow_hi 6 (by norm_num) (133/256) 133 256 (3306863/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp109 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (67/128) 134 256 (378655/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (((7:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (6104713/16777216) :=
  rpow_hi 7 (by norm_num) (133/256) 133 256 (6104713/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp111 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (67/128) 134 256 (5649481/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp112 : (((8:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (2847781/8388608) :=
  rpow_hi 8 (by norm_num) (133/256) 133 256 (2847781/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (67/128) 134 256 (2655849/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp114 : (((9:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (5357489/16777216) :=
  rpow_hi 9 (by norm_num) (133/256) 133 256 (5357489/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp115 : (5026691/16777216) ≤ (((10:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (67/128) 134 256 (5026691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp116 : (((10:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (317007/1048576) :=
  rpow_hi 10 (by norm_num) (133/256) 133 256 (317007/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp117 : (4782067/16777216) ≤ (((11:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (67/128) 134 256 (4782067/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp118 : (((11:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (4827075/16777216) :=
  rpow_hi 11 (by norm_num) (133/256) 133 256 (4827075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp119 : (4569153/16777216) ≤ (((12:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (67/128) 134 256 (4569153/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp120 : (((12:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (4613725/16777216) :=
  rpow_hi 12 (by norm_num) (133/256) 133 256 (4613725/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp121 : (4381673/16777216) ≤ (((13:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (67/128) 134 256 (4381673/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp122 : (((13:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (553225/2097152) :=
  rpow_hi 13 (by norm_num) (133/256) 133 256 (553225/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp123 : (2107479/8388608) ≤ (((14:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (67/128) 134 256 (2107479/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp124 : (((14:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (4258639/16777216) :=
  rpow_hi 14 (by norm_num) (133/256) 133 256 (4258639/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp125 : (4065457/16777216) ≤ (((15:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (67/128) 134 256 (4065457/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp126 : (((15:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (513587/2097152) :=
  rpow_hi 15 (by norm_num) (133/256) 133 256 (513587/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp127 : (982603/4194304) ≤ (((16:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (67/128) 134 256 (982603/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp128 : (((16:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (124163/524288) :=
  rpow_hi 16 (by norm_num) (133/256) 133 256 (124163/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp129 : (3807645/16777216) ≤ (((17:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (67/128) 134 256 (3807645/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp130 : (((17:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (3850025/16777216) :=
  rpow_hi 17 (by norm_num) (133/256) 133 256 (3850025/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp131 : (923853/4194304) ≤ (((18:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 18 (by norm_num) (67/128) 134 256 (923853/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp132 : (((18:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (3737377/16777216) :=
  rpow_hi 18 (by norm_num) (133/256) 133 256 (3737377/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp133 : (3592295/16777216) ≤ (((19:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 19 (by norm_num) (67/128) 134 256 (3592295/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp134 : (((19:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (56779/262144) :=
  rpow_hi 19 (by norm_num) (133/256) 133 256 (56779/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp135 : (3497129/16777216) ≤ (((20:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 20 (by norm_num) (67/128) 134 256 (3497129/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp136 : (((20:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (1769149/8388608) :=
  rpow_hi 20 (by norm_num) (133/256) 133 256 (1769149/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp137 : (852237/4194304) ≤ (((21:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 21 (by norm_num) (67/128) 134 256 (852237/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp138 : (((21:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (3449737/16777216) :=
  rpow_hi 21 (by norm_num) (133/256) 133 256 (3449737/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp139 : (1663471/8388608) ≤ (((22:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 22 (by norm_num) (67/128) 134 256 (1663471/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp140 : (((22:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (3367361/16777216) :=
  rpow_hi 22 (by norm_num) (133/256) 133 256 (3367361/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp141 : (3250425/16777216) ≤ (((23:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 23 (by norm_num) (67/128) 134 256 (3250425/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp142 : (((23:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (1645243/8388608) :=
  rpow_hi 23 (by norm_num) (133/256) 133 256 (1645243/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp143 : (3178815/16777216) ≤ (((24:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 24 (by norm_num) (67/128) 134 256 (3178815/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp144 : (((24:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (3218529/16777216) :=
  rpow_hi 24 (by norm_num) (133/256) 133 256 (3218529/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp145 : (3111611/16777216) ≤ (((25:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 25 (by norm_num) (67/128) 134 256 (3111611/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp146 : (((25:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (787747/4194304) :=
  rpow_hi 25 (by norm_num) (133/256) 133 256 (787747/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp147 : (1524191/8388608) ≤ (((26:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 26 (by norm_num) (67/128) 134 256 (1524191/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp148 : (((26:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (385929/2097152) :=
  rpow_hi 26 (by norm_num) (133/256) 133 256 (385929/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp149 : (2988753/16777216) ≤ (((27:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 27 (by norm_num) (67/128) 134 256 (2988753/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp150 : (((27:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (3027485/16777216) :=
  rpow_hi 27 (by norm_num) (133/256) 133 256 (3027485/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp151 : (2932397/16777216) ≤ (((28:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 28 (by norm_num) (67/128) 134 256 (2932397/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp152 : (((28:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (2970821/16777216) :=
  rpow_hi 28 (by norm_num) (133/256) 133 256 (2970821/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp153 : (1439513/8388608) ≤ (((29:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 29 (by norm_num) (67/128) 134 256 (1439513/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp154 : (((29:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (1458575/8388608) :=
  rpow_hi 29 (by norm_num) (133/256) 133 256 (1458575/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp155 : (2828387/16777216) ≤ (((30:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 30 (by norm_num) (67/128) 134 256 (2828387/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp156 : (((30:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (2866221/16777216) :=
  rpow_hi 30 (by norm_num) (133/256) 133 256 (2866221/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt157 : ((6748181071/10000000000) ≤ Real.cos (425/512) ∧ Real.cos (425/512) ≤ (421761317/625000000)) ∧ ((1475968187/2000000000) ≤ Real.sin (425/512) ∧ Real.sin (425/512) ≤ (922480117/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt158 : ((2521276983/10000000000) ≤ Real.cos (2695/2048) ∧ Real.cos (2695/2048) ≤ (315159623/1250000000)) ∧ ((9676939721/10000000000) ≤ Real.sin (2695/2048) ∧ Real.sin (2695/2048) ≤ (4838469861/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt159 : ((-446205223/5000000000) ≤ Real.cos (425/256) ∧ Real.cos (425/256) ≤ (-178482089/2000000000)) ∧ ((9960100581/10000000000) ≤ Real.sin (425/256) ∧ Real.sin (425/256) ≤ (4980050291/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt160 : ((-698813831/2000000000) ≤ Real.cos (987/512) ∧ Real.cos (987/512) ≤ (-1747034577/5000000000)) ∧ ((4684855407/5000000000) ≤ Real.sin (987/512) ∧ Real.sin (987/512) ≤ (1873942163/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt161 : ((-1360006057/2500000000) ≤ Real.cos (4395/2048) ∧ Real.cos (4395/2048) ≤ (-5440024227/10000000000)) ∧ ((4195418227/5000000000) ≤ Real.sin (4395/2048) ∧ Real.sin (4395/2048) ≤ (1678167291/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt162 : ((-6887547723/10000000000) ≤ Real.cos (4773/2048) ∧ Real.cos (4773/2048) ≤ (-3443773861/5000000000)) ∧ ((7249943887/10000000000) ≤ Real.sin (4773/2048) ∧ Real.sin (4773/2048) ≤ (453121493/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt163 : ((-248519079/312500000) ≤ Real.cos (1275/512) ∧ Real.cos (1275/512) ≤ (-7952610527/10000000000)) ∧ ((6062671507/10000000000) ≤ Real.sin (1275/512) ∧ Real.sin (1275/512) ≤ (1515667877/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt164 : ((-4363124397/5000000000) ≤ Real.cos (5389/2048) ∧ Real.cos (5389/2048) ≤ (-8726248793/10000000000)) ∧ ((4883910523/10000000000) ≤ Real.sin (5389/2048) ∧ Real.sin (5389/2048) ≤ (1220977631/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt165 : ((-370902347/400000000) ≤ Real.cos (353/128) ∧ Real.cos (353/128) ≤ (-4636279337/5000000000)) ∧ ((1872141529/5000000000) ≤ Real.sin (353/128) ∧ Real.sin (353/128) ≤ (3744283059/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt166 : ((-9638981931/10000000000) ≤ Real.cos (2941/1024) ∧ Real.cos (2941/1024) ≤ (-963898193/1000000000)) ∧ ((106508421/400000000) ≤ Real.sin (2941/1024) ∧ Real.sin (2941/1024) ≤ (1331355263/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt167 : ((-9863330687/10000000000) ≤ Real.cos (6095/2048) ∧ Real.cos (6095/2048) ≤ (-4931665343/5000000000)) ∧ ((65905481/400000000) ≤ Real.sin (6095/2048) ∧ Real.sin (6095/2048) ≤ (823818513/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt168 : ((-997563901/1000000000) ≤ Real.cos (6291/2048) ∧ Real.cos (6291/2048) ≤ (-9975639009/10000000000)) ∧ ((348793041/5000000000) ≤ Real.sin (6291/2048) ∧ Real.sin (6291/2048) ≤ (697586083/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt169 : ((-1999637037/2000000000) ≤ Real.cos (6473/2048) ∧ Real.cos (6473/2048) ≤ (-312443287/312500000)) ∧ ((-47626813/2500000000) ≤ Real.sin (6473/2048) ∧ Real.sin (6473/2048) ≤ (-190507251/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt170 : ((-4974230289/5000000000) ≤ Real.cos (3321/1024) ∧ Real.cos (3321/1024) ≤ (-9948460577/10000000000)) ∧ ((-7921629/78125000) ≤ Real.sin (3321/1024) ∧ Real.sin (3321/1024) ≤ (-1013968511/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt171 : ((-9839851529/10000000000) ≤ Real.cos (6801/2048) ∧ Real.cos (6801/2048) ≤ (-1229981441/1250000000)) ∧ ((-445626097/2500000000) ≤ Real.sin (6801/2048) ∧ Real.sin (6801/2048) ≤ (-1782504387/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt172 : ((-4842733787/5000000000) ≤ Real.cos (6949/2048) ∧ Real.cos (6949/2048) ≤ (-9685467573/10000000000)) ∧ ((-1244158137/5000000000) ≤ Real.sin (6949/2048) ∧ Real.sin (6949/2048) ≤ (-2488316273/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt173 : ((-4745671323/5000000000) ≤ Real.cos (3545/1024) ∧ Real.cos (3545/1024) ≤ (-1898268529/2000000000)) ∧ ((-3148716371/10000000000) ≤ Real.sin (3545/1024) ∧ Real.sin (3545/1024) ≤ (-314871637/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt174 : ((-185376617/200000000) ≤ Real.cos (3611/1024) ∧ Real.cos (3611/1024) ≤ (-9268830849/10000000000)) ∧ ((-469187707/1250000000) ≤ Real.sin (3611/1024) ∧ Real.sin (3611/1024) ≤ (-750700331/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt175 : ((-9020511833/10000000000) ≤ Real.cos (1837/512) ∧ Real.cos (1837/512) ≤ (-1127563979/1250000000)) ∧ ((-4316290803/10000000000) ≤ Real.sin (1837/512) ∧ Real.sin (1837/512) ≤ (-2158145401/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt176 : ((-8752268553/10000000000) ≤ Real.cos (1867/512) ∧ Real.cos (1867/512) ≤ (-1094033569/1250000000)) ∧ ((-4837126749/10000000000) ≤ Real.sin (1867/512) ∧ Real.sin (1867/512) ≤ (-1209281687/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt177 : ((-1693919511/2000000000) ≤ Real.cos (3791/1024) ∧ Real.cos (3791/1024) ≤ (-4234798777/5000000000)) ∧ ((-5316570067/10000000000) ≤ Real.sin (3791/1024) ∧ Real.sin (3791/1024) ≤ (-2658285033/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt178 : ((-8174776267/10000000000) ≤ Real.cos (7691/2048) ∧ Real.cos (7691/2048) ≤ (-4087388133/5000000000)) ∧ ((-1151920709/2000000000) ≤ Real.sin (7691/2048) ∧ Real.sin (7691/2048) ≤ (-719950443/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt179 : ((-7871884061/10000000000) ≤ Real.cos (7795/2048) ∧ Real.cos (7795/2048) ≤ (-393594203/500000000)) ∧ ((-3083562929/5000000000) ≤ Real.sin (7795/2048) ∧ Real.sin (7795/2048) ≤ (-6167125857/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt180 : ((-189037309/250000000) ≤ Real.cos (7895/2048) ∧ Real.cos (7895/2048) ≤ (-7561492359/10000000000)) ∧ ((-3271996077/5000000000) ≤ Real.sin (7895/2048) ∧ Real.sin (7895/2048) ≤ (-6543992153/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt181 : ((-1811637317/2500000000) ≤ Real.cos (7991/2048) ∧ Real.cos (7991/2048) ≤ (-7246549267/10000000000)) ∧ ((-6891119193/10000000000) ≤ Real.sin (7991/2048) ∧ Real.sin (7991/2048) ≤ (-861389899/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt182 : ((-6926259797/10000000000) ≤ Real.cos (2021/512) ∧ Real.cos (2021/512) ≤ (-1731564949/2500000000)) ∧ ((-3606484619/5000000000) ≤ Real.sin (2021/512) ∧ Real.sin (2021/512) ≤ (-7212969237/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt183 : ((-165159127/250000000) ≤ Real.cos (8173/2048) ∧ Real.cos (8173/2048) ≤ (-6606365079/10000000000)) ∧ ((-3753529687/5000000000) ≤ Real.sin (8173/2048) ∧ Real.sin (8173/2048) ≤ (-7507059373/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt184 : ((-3142698041/5000000000) ≤ Real.cos (8259/2048) ∧ Real.cos (8259/2048) ≤ (-6285396081/10000000000)) ∧ ((-7777775781/10000000000) ≤ Real.sin (8259/2048) ∧ Real.sin (8259/2048) ≤ (-388888789/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt185 : ((-5965108703/10000000000) ≤ Real.cos (4171/1024) ∧ Real.cos (4171/1024) ≤ (-2982554351/5000000000)) ∧ ((-8026049973/10000000000) ≤ Real.sin (4171/1024) ∧ Real.sin (4171/1024) ≤ (-2006512493/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt186 : ((-2821545007/5000000000) ≤ Real.cos (8423/2048) ∧ Real.cos (8423/2048) ≤ (-5643090013/10000000000)) ∧ ((-4127818283/5000000000) ≤ Real.sin (8423/2048) ∧ Real.sin (8423/2048) ≤ (-1651127313/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt187 : ((-5324650099/10000000000) ≤ Real.cos (8501/2048) ∧ Real.cos (8501/2048) ≤ (-2662325049/5000000000)) ∧ ((-2116130037/2500000000) ≤ Real.sin (8501/2048) ∧ Real.sin (8501/2048) ≤ (-8464520147/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt188 : ((-5011169337/10000000000) ≤ Real.cos (67/16) ∧ Real.cos (67/16) ≤ (-626396167/1250000000)) ∧ ((-270431119/312500000) ≤ Real.sin (67/16) ∧ Real.sin (67/16) ≤ (-8653795807/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt189 : ((-2349795533/5000000000) ≤ Real.cos (8649/2048) ∧ Real.cos (8649/2048) ≤ (-939918213/2000000000)) ∧ ((-4413440943/5000000000) ≤ Real.sin (8649/2048) ∧ Real.sin (8649/2048) ≤ (-1765376377/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt190 : ((-4386430961/10000000000) ≤ Real.cos (8721/2048) ∧ Real.cos (8721/2048) ≤ (-54830387/125000000)) ∧ ((-8986613569/10000000000) ≤ Real.sin (8721/2048) ∧ Real.sin (8721/2048) ≤ (-140415837/156250000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp191 : (2645623/16777216) ≤ (((35:ℕ)):ℝ)^(-((133/256):ℝ)) :=
  rpow_lo 35 (by norm_num) (133/256) 133 256 (2645623/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp192 : (((35:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2682627/16777216) :=
  rpow_hi 35 (by norm_num) (33/64) 132 256 (2682627/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp193 : (2780257/16777216) ≤ (((31:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 31 (by norm_num) (67/128) 134 256 (2780257/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp194 : (((31:ℕ)):ℝ)^(-((133/256):ℝ)) ≤ (2817807/16777216) :=
  rpow_hi 31 (by norm_num) (133/256) 133 256 (2817807/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp195 : (5820275/8388608) ≤ (((2:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (135/256) 135 256 (5820275/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp196 : (((2:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2918029/4194304) :=
  rpow_hi 2 (by norm_num) (67/128) 134 256 (2918029/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp197 : (2349919/4194304) ≤ (((3:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (135/256) 135 256 (2349919/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp198 : (((3:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (4720053/8388608) :=
  rpow_hi 3 (by norm_num) (67/128) 134 256 (4720053/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp199 : (4038287/8388608) ≤ (((4:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (135/256) 135 256 (4038287/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp200 : (((4:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (4060217/8388608) :=
  rpow_hi 4 (by norm_num) (67/128) 134 256 (4060217/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp201 : (1794991/4194304) ≤ (((5:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (135/256) 135 256 (1794991/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp202 : (((5:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (7225251/16777216) :=
  rpow_hi 5 (by norm_num) (67/128) 134 256 (7225251/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp203 : (3260893/8388608) ≤ (((6:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (135/256) 135 256 (3260893/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp204 : (((6:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (6567597/16777216) :=
  rpow_hi 6 (by norm_num) (67/128) 134 256 (6567597/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp205 : (6012603/16777216) ≤ (((7:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (135/256) 135 256 (6012603/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp206 : (((7:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (6058485/16777216) :=
  rpow_hi 7 (by norm_num) (67/128) 134 256 (6058485/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp207 : (5603777/16777216) ≤ (((8:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (135/256) 135 256 (5603777/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp208 : (((8:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2824743/8388608) :=
  rpow_hi 8 (by norm_num) (67/128) 134 256 (2824743/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp209 : (5266303/16777216) ≤ (((9:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (135/256) 135 256 (5266303/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp210 : (((9:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (5311703/16777216) :=
  rpow_hi 9 (by norm_num) (67/128) 134 256 (5311703/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp211 : (4981681/16777216) ≤ (((10:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (135/256) 135 256 (4981681/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp212 : (((10:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (628337/2097152) :=
  rpow_hi 10 (by norm_num) (67/128) 134 256 (628337/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp213 : (1184371/4194304) ≤ (((11:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (135/256) 135 256 (1184371/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp214 : (((11:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (597759/2097152) :=
  rpow_hi 11 (by norm_num) (67/128) 134 256 (597759/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp215 : (4525017/16777216) ≤ (((12:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (135/256) 135 256 (4525017/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp216 : (((12:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2284579/8388608) :=
  rpow_hi 12 (by norm_num) (67/128) 134 256 (2284579/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp217 : (2168995/8388608) ≤ (((13:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (135/256) 135 256 (2168995/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp218 : (((13:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2190839/8388608) :=
  rpow_hi 13 (by norm_num) (67/128) 134 256 (2190839/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp219 : (2085865/8388608) ≤ (((14:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 14 (by norm_num) (135/256) 135 256 (2085865/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp220 : (((14:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (4214963/16777216) :=
  rpow_hi 14 (by norm_num) (67/128) 134 256 (4214963/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp221 : (2011339/8388608) ≤ (((15:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 15 (by norm_num) (135/256) 135 256 (2011339/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp222 : (((15:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2032731/8388608) :=
  rpow_hi 15 (by norm_num) (67/128) 134 256 (2032731/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp223 : (1944037/8388608) ≤ (((16:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 16 (by norm_num) (135/256) 135 256 (1944037/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp224 : (((16:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (3930417/16777216) :=
  rpow_hi 16 (by norm_num) (67/128) 134 256 (3930417/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp225 : (1882869/8388608) ≤ (((17:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 17 (by norm_num) (135/256) 135 256 (1882869/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp226 : (((17:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (1903825/8388608) :=
  rpow_hi 17 (by norm_num) (67/128) 134 256 (1903825/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp227 : (913481/4194304) ≤ (((18:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 18 (by norm_num) (135/256) 135 256 (913481/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp228 : (((18:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (3695417/16777216) :=
  rpow_hi 18 (by norm_num) (67/128) 134 256 (3695417/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp229 : (1775607/8388608) ≤ (((19:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 19 (by norm_num) (135/256) 135 256 (1775607/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp230 : (((19:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (898075/4194304) :=
  rpow_hi 19 (by norm_num) (67/128) 134 256 (898075/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp231 : (864111/4194304) ≤ (((20:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 20 (by norm_num) (135/256) 135 256 (864111/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp232 : (((20:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (1748567/8388608) :=
  rpow_hi 20 (by norm_num) (67/128) 134 256 (1748567/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp233 : (3368647/16777216) ≤ (((21:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 21 (by norm_num) (135/256) 135 256 (3368647/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp234 : (((21:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (3408953/16777216) :=
  rpow_hi 21 (by norm_num) (67/128) 134 256 (3408953/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp235 : (821753/4194304) ≤ (((22:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 22 (by norm_num) (135/256) 135 256 (821753/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp236 : (((22:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (3326947/16777216) :=
  rpow_hi 22 (by norm_num) (67/128) 134 256 (3326947/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp237 : (401357/2097152) ≤ (((23:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 23 (by norm_num) (135/256) 135 256 (401357/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp238 : (((23:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (1625215/8388608) :=
  rpow_hi 23 (by norm_num) (67/128) 134 256 (1625215/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp239 : (784899/4194304) ≤ (((24:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 24 (by norm_num) (135/256) 135 256 (784899/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp240 : (((24:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (794705/4194304) :=
  rpow_hi 24 (by norm_num) (67/128) 134 256 (794705/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp241 : (768183/4194304) ≤ (((25:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 25 (by norm_num) (135/256) 135 256 (768183/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp242 : (((25:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (48619/262144) :=
  rpow_hi 25 (by norm_num) (67/128) 134 256 (48619/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp243 : (376229/2097152) ≤ (((26:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 26 (by norm_num) (135/256) 135 256 (376229/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp244 : (((26:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (3048387/16777216) :=
  rpow_hi 26 (by norm_num) (67/128) 134 256 (3048387/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp245 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (17/32) 136 256 (11609075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp246 : (((2:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (11640555/16777216) :=
  rpow_hi 2 (by norm_num) (135/256) 135 256 (11640555/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp247 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (17/32) 136 256 (146241/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp248 : (((3:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (9399681/16777216) :=
  rpow_hi 3 (by norm_num) (135/256) 135 256 (9399681/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp249 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (17/32) 136 256 (2008239/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp250 : (((4:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (8076579/16777216) :=
  rpow_hi 4 (by norm_num) (135/256) 135 256 (8076579/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp251 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (17/32) 136 256 (3567483/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp252 : (((5:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (7179969/16777216) :=
  rpow_hi 5 (by norm_num) (135/256) 135 256 (7179969/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp253 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (17/32) 136 256 (6476299/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp254 : (((6:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (6521791/16777216) :=
  rpow_hi 6 (by norm_num) (135/256) 135 256 (6521791/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp255 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (17/32) 136 256 (5967073/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp256 : (((7:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (93947/262144) :=
  rpow_hi 7 (by norm_num) (135/256) 135 256 (93947/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp257 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (17/32) 136 256 (5558443/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp258 : (((8:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (2801891/8388608) :=
  rpow_hi 8 (by norm_num) (135/256) 135 256 (2801891/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp259 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (17/32) 136 256 (326331/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp260 : (((9:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (1316577/4194304) :=
  rpow_hi 9 (by norm_num) (135/256) 135 256 (1316577/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp261 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (17/32) 136 256 (2468537/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp262 : (((10:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (2490843/8388608) :=
  rpow_hi 10 (by norm_num) (135/256) 135 256 (2490843/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp263 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (17/32) 136 256 (1173329/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp264 : (((11:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (4737489/16777216) :=
  rpow_hi 11 (by norm_num) (135/256) 135 256 (4737489/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp265 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 12 (by norm_num) (17/32) 136 256 (2240653/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp266 : (((12:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (2262511/8388608) :=
  rpow_hi 12 (by norm_num) (135/256) 135 256 (2262511/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp267 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 13 (by norm_num) (17/32) 136 256 (536843/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp268 : (((13:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (4337995/16777216) :=
  rpow_hi 13 (by norm_num) (135/256) 135 256 (4337995/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp269 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 14 (by norm_num) (17/32) 136 256 (4128945/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp270 : (((14:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (4171735/16777216) :=
  rpow_hi 14 (by norm_num) (135/256) 135 256 (4171735/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp271 : (3980349/16777216) ≤ (((15:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 15 (by norm_num) (17/32) 136 256 (3980349/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp272 : (((15:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (4022683/16777216) :=
  rpow_hi 15 (by norm_num) (135/256) 135 256 (4022683/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp273 : (3846191/16777216) ≤ (((16:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 16 (by norm_num) (17/32) 136 256 (3846191/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp274 : (((16:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (3888079/16777216) :=
  rpow_hi 16 (by norm_num) (135/256) 135 256 (3888079/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp275 : (3724291/16777216) ≤ (((17:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 17 (by norm_num) (17/32) 136 256 (3724291/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp276 : (((17:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (3765743/16777216) :=
  rpow_hi 17 (by norm_num) (135/256) 135 256 (3765743/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp277 : (3612901/16777216) ≤ (((18:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 18 (by norm_num) (17/32) 136 256 (3612901/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp278 : (((18:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (3653929/16777216) :=
  rpow_hi 18 (by norm_num) (135/256) 135 256 (3653929/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp279 : (3510603/16777216) ≤ (((19:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 19 (by norm_num) (17/32) 136 256 (3510603/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp280 : (((19:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (3551219/16777216) :=
  rpow_hi 19 (by norm_num) (135/256) 135 256 (3551219/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp281 : (427029/2097152) ≤ (((20:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 20 (by norm_num) (17/32) 136 256 (427029/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp282 : (((20:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (3456449/16777216) :=
  rpow_hi 20 (by norm_num) (135/256) 135 256 (3456449/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp283 : (1664411/8388608) ≤ (((21:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 21 (by norm_num) (17/32) 136 256 (1664411/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp284 : (((21:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (842163/4194304) :=
  rpow_hi 21 (by norm_num) (135/256) 135 256 (842163/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp285 : (1623781/8388608) ≤ (((22:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 22 (by norm_num) (17/32) 136 256 (1623781/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp286 : (((22:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (3287017/16777216) :=
  rpow_hi 22 (by norm_num) (135/256) 135 256 (3287017/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp287 : (1585885/8388608) ≤ (((23:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 23 (by norm_num) (17/32) 136 256 (1585885/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp288 : (((23:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (3210861/16777216) :=
  rpow_hi 23 (by norm_num) (135/256) 135 256 (3210861/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp289 : (1475261/8388608) ≤ (((27:ℕ)):ℝ)^(-((135/256):ℝ)) :=
  rpow_lo 27 (by norm_num) (135/256) 135 256 (1475261/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp290 : (((27:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (1494379/8388608) :=
  rpow_hi 27 (by norm_num) (67/128) 134 256 (1494379/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp291 : (3100861/16777216) ≤ (((24:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 24 (by norm_num) (17/32) 136 256 (3100861/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp292 : (((24:ℕ)):ℝ)^(-((135/256):ℝ)) ≤ (3139601/16777216) :=
  rpow_hi 24 (by norm_num) (135/256) 135 256 (3139601/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (133/256)) (h3 : (381/320) ≤ t) (h4 : t ≤ (153/128)) : ZC σ t := by
  refine ⟨34, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (381/320) ≤ t ∧ t ≤ (153/128) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-123/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11703757/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (864857/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (868775/1048576) := imul_nn (864857/1048576) (868775/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1693/2048) (1959/1048576) (by norm_num) hx2
  have hc2 : (6759609647/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (6787109873/10000000000) := cos_encl2 _ (1693/2048) (isub (6759609647/10000000000) (6787109873/10000000000) (imul_nn (6773353849/10000000000) (6773365671/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-6872101/5000000000) (6872101/5000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3672032817/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (921173391/1250000000) := sin_encl2 _ (1693/2048) (iadd (3672032817/5000000000) (921173391/1250000000) (imul_nn (7356719961/10000000000) (7356732801/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-12654327/10000000000) (12654327/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4715492053/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2373757779/5000000000) := imul_nn (4715492053/10000000000) (2373757779/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (5123207543/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2577406341/5000000000) := imul_nn (5123207543/10000000000) (2577406341/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (14715492053/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7373757779/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (5123207543/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2577406341/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9480699/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1371441/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1376975/1048576) := imul_nn (1371441/1048576) (1376975/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (671/512) (2767/1048576) (by norm_num) hx3
  have hc3 : (2547707587/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1299357843/5000000000) := cos_encl2 _ (671/512) (isub (2547707587/10000000000) (1299357843/5000000000) (imul_nn (643301789/2500000000) (2573216117/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-25499569/10000000000) (25499569/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1207054287/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2417512109/2500000000) := sin_encl2 _ (671/512) (iadd (1207054287/1250000000) (2417512109/2500000000) (imul_nn (9663224543/10000000000) (9663258189/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-6790247/10000000000) (6790247/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (179961687/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1474834337/10000000000) := imul_nn (179961687/1250000000) (1474834337/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (5456790147/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1097597521/2000000000) := imul_nn (5456790147/10000000000) (1097597521/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (16155185549/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (3244469979/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1057999769/1000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10642800287/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (4082261/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (865367/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (868777/524288) := imul_nn (865367/524288) (868777/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3387/2048) (1705/524288) (by norm_num) hx4
  have hc4 : (-215394477/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-398378451/5000000000) := cos_encl2 _ (3387/2048) (isub (-215394477/2500000000) (-398378451/5000000000) (imul_py (-414584799/5000000000) (-207291303/2500000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-3240831/1000000000) (3240831/1000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4981407709/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2492065271/2500000000) := sin_encl2 _ (3387/2048) (iadd (4981407709/5000000000) (2492065271/2500000000) (imul_nn (4982755951/5000000000) (49827823/50000000) pt6.2 hd4.1 (by norm_num)) (imul_nx (-674121/2500000000) (674121/2500000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-52694771/1250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-193868257/5000000000) := imul_px (-52694771/1250000000) (-193868257/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (4848338703/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4877332431/10000000000) := imul_nn (4848338703/10000000000) (4877332431/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (15733627381/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (15834613381/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (15428336393/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7760066359/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7270813/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (2009137/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2017231/1048576) := imul_nn (2009137/1048576) (2017231/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (983/512) (4047/1048576) (by norm_num) hx5
  have hc5 : (-3457029241/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-423058761/1250000000) := cos_encl2 _ (983/512) (isub (-3457029241/10000000000) (-423058761/1250000000) (imul_py (-855190601/2500000000) (-136829477/400000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-36266837/10000000000) (36266837/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2345862381/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4704962257/5000000000) := sin_encl2 _ (983/512) (iadd (2345862381/2500000000) (4704962257/5000000000) (imul_nn (375866081/400000000) (9396722013/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-13202501/10000000000) (13202501/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-301527411/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-293348421/2000000000) := imul_px (-301527411/2000000000) (-293348421/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (162661807/400000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4103740491/10000000000) := imul_nn (162661807/400000000) (4103740491/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (7112995163/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (3591967819/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (609215049/312500000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19623873209/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6613721/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (2236941/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2246131/1048576) := imul_nn (2236941/1048576) (2246131/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (2189/1024) (4595/1048576) (by norm_num) hx6
  have hc6 : (-1351788373/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1333292293/2500000000) := cos_encl2 _ (2189/1024) (isub (-1351788373/2500000000) (-1333292293/2500000000) (imul_py (-2685093557/5000000000) (-107402711/200000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-18483189/5000000000) (18483189/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4206044719/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (8459236189/10000000000) := sin_encl2 _ (2189/1024) (iadd (4206044719/5000000000) (8459236189/10000000000) (imul_nn (1687124463/2000000000) (527231457/625000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-23532877/10000000000) (23532877/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-2146518513/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-210238057/1000000000) := imul_px (-2146518513/10000000000) (-210238057/1000000000) hp6 hc6 (by norm_num)
  have hi6 : (1658058541/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (671625361/2000000000) := imul_nn (1658058541/5000000000) (671625361/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (12079471813/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (6132745353/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (456219973/200000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (11491000007/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1526177/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (1214569/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1219479/524288) := imul_nn (1214569/524288) (1219479/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2377/1024) (2455/524288) (by norm_num) hx7
  have hc7 : (-1370847593/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1357134279/2000000000) := cos_encl2 _ (2377/1024) (isub (-1370847593/2000000000) (-1357134279/2000000000) (imul_py (-1363998413/2000000000) (-1363983459/2000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-342459/100000000) (342459/100000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (1820378513/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (459091501/625000000) := sin_encl2 _ (2377/1024) (iadd (1820378513/2500000000) (459091501/625000000) (imul_nn (457090559/625000000) (1828382281/2500000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-7983723/2500000000) (7983723/2500000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1256538213/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-2469095137/10000000000) := imul_px (-1256538213/5000000000) (-2469095137/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (529903377/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2693182313/10000000000) := imul_nn (529903377/2000000000) (2693182313/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (9566395387/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (9796395569/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (5092103107/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (25675182327/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5695557/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5742015/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (2595597/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2606323/1048576) := imul_nn (2595597/1048576) (2606323/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (635/256) (5363/1048576) (by norm_num) hx8
  have hc8 : (-7924430077/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-982689957/1250000000) := cos_encl2 _ (635/256) (isub (-7924430077/10000000000) (-982689957/1250000000) (imul_py (-1578605297/2000000000) (-493307703/625000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-3925449/1250000000) (3925449/1250000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (6099593767/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (3090206359/5000000000) := sin_encl2 _ (635/256) (iadd (6099593767/10000000000) (3090206359/5000000000) (imul_nn (383747693/625000000) (6140043397/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-40369321/10000000000) (40369321/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-678035563/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1334420839/5000000000) := imul_px (-678035563/2500000000) (-1334420839/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (2070700167/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2115250977/10000000000) := imul_nn (2070700167/10000000000) (2115250977/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (1370850627/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (7127553891/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (13765607851/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (3473804163/1250000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1339371/4194304) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2701835/8388608) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (2742883/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2753949/1048576) := imul_nn (2742883/1048576) (2753949/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (671/256) (5533/1048576) (by norm_num) hx9
  have hc9 : (-8701953383/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1729869873/2000000000) := cos_encl2 _ (671/256) (isub (-8701953383/10000000000) (-1729869873/2000000000) (imul_py (-1735142353/2000000000) (-8675590983/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-13120809/5000000000) (13120809/5000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (98545643/200000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (313681831/625000000) := sin_encl2 _ (671/256) (iadd (98545643/200000000) (313681831/625000000) (imul_nn (994612221/2000000000) (4973130341/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-9155791/2000000000) (9155791/2000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-1401379241/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1381002391/5000000000) := imul_px (-1401379241/5000000000) (-1381002391/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (786716797/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1616509533/10000000000) := imul_nn (786716797/5000000000) (1616509533/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (4051494653/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (4365549109/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (1819040581/625000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (29406942837/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5072107/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5117939/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (2874687/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2886337/1048576) := imul_nn (2874687/1048576) (2886337/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (2813/1024) (5825/1048576) (by norm_num) hx10
  have hc10 : (-2313288713/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-368412321/400000000) := cos_encl2 _ (2813/1024) (isub (-2313288713/2500000000) (-368412321/400000000) (imul_py (-4615901331/5000000000) (-1846332043/2000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-2135219/1000000000) (2135219/1000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (3792329289/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (15579827/40000000) := sin_encl2 _ (2813/1024) (iadd (3792329289/10000000000) (15579827/40000000) (imul_nn (768722673/2000000000) (1921836337/5000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-12821019/2500000000) (12821019/2500000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-352837757/1250000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-556894157/2000000000) := imul_px (-352837757/1250000000) (-556894157/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (573250649/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1188167993/10000000000) := imul_nn (573250649/5000000000) (1188167993/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (1228792597/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (395269581/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (15125575297/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (3059511083/1000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2413535/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2436251/8388608) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (1496839/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1502969/524288) := imul_nn (1496839/524288) (1502969/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5859/2048) (3065/524288) (by norm_num) hx11
  have hc11 : (-1203083667/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-9592108929/10000000000) := cos_encl2 _ (5859/2048) (isub (-1203083667/1250000000) (-9592108929/10000000000) (imul_py (-2402117807/2500000000) (-9608307037/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-4049527/2500000000) (4049527/2500000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (2714571923/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (706740493/2500000000) := sin_encl2 _ (5859/2048) (iadd (2714571923/10000000000) (706740493/2500000000) (imul_nn (2770743273/10000000000) (1385395311/5000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-1123427/200000000) (1123427/200000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-279523257/1000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2759801223/10000000000) := imul_px (-279523257/1000000000) (-2759801223/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (195256303/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (8210169/100000000) := imul_nn (195256303/2500000000) (8210169/100000000) hp11 hs11 (by norm_num)
  have hS11 : (-1566439973/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (-1178722899/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (15516087903/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3141612773/1000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (576715/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4658727/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (3102181/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (3114523/1048576) := imul_nn (3102181/1048576) (3114523/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (6071/2048) (6171/1048576) (by norm_num) hx12
  have hc12 : (-4926860867/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4916399531/5000000000) := cos_encl2 _ (6071/2048) (isub (-4926860867/5000000000) (-4916399531/5000000000) (imul_py (-9843345629/10000000000) (-9843175167/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-2075221/2000000000) (2075221/2000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (426286827/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (910518233/5000000000) := sin_encl2 _ (6071/2048) (iadd (426286827/2500000000) (910518233/5000000000) (imul_nn (88153831/500000000) (881553577/5000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-1810291/312500000) (1810291/312500000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-342024859/1250000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1352005651/5000000000) := imul_px (-342024859/1250000000) (-1352005651/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (234457023/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (252834313/5000000000) := imul_nn (234457023/5000000000) (252834313/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-860527769/2000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-3882734201/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (7875272463/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (7980449089/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4425795/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2235183/8388608) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (1601119/524288) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1607585/524288) := imul_nn (1601119/524288) (1607585/524288) hT hL13 (by norm_num)
  have hd13 := dtrig _ (6267/2048) (3233/524288) (by norm_num) hx13
  have hc13 : (-9971801591/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1992313541/2000000000) := cos_encl2 _ (6267/2048) (isub (-9971801591/10000000000) (-1992313541/2000000000) (imul_py (-2491694849/2500000000) (-99665899/100000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-1004439/2000000000) (1004439/2000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (150592463/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (875897257/10000000000) := sin_encl2 _ (6267/2048) (iadd (150592463/2000000000) (875897257/10000000000) (imul_nn (814422043/10000000000) (814437529/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-3841233/625000000) (3841233/625000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-132851609/500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-656960257/2500000000) := imul_px (-132851609/500000000) (-656960257/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (99314953/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (116693417/5000000000) := imul_nn (99314953/5000000000) (116693417/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-278386841/400000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-6510575229/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (15849859879/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (3215518319/1000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2129317/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (268923/1048576) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14 : (3294759/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3307993/1048576) := imul_nn (3294759/1048576) (3307993/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (403/128) (6617/1048576) (by norm_num) hx14
  have hc14 : (-10000197681/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1249891837/1250000000) := cos_encl2 _ (403/128) (isub (-10000197681/10000000000) (-1249891837/1250000000) (imul_py (-4999882871/5000000000) (-1999913327/2000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-431939/10000000000) (431939/10000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (-65775541/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-2671707/5000000000) := sin_encl2 _ (403/128) (iadd (-65775541/5000000000) (-2671707/5000000000) (imul_py (-6844793/1000000000) (-34223283/5000000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-3943947/625000000) (3943947/625000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-2564700281/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-317265503/1250000000) := imul_px (-2564700281/10000000000) (-317265503/1250000000) hp14 hc14 (by norm_num)
  have hi14 : (-33738243/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-678171/5000000000) := imul_px (-33738243/10000000000) (-678171/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-4762185653/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-9048699253/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (6333196303/2000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (1004807089/312500000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4108691/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2076195/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15 : (1690289/524288) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1697103/524288) := imul_nn (1690289/524288) (1697103/524288) hT hL15 (by norm_num)
  have hd15 := dtrig _ (827/256) (3407/524288) (by norm_num) hx15
  have hc15 : (-622893691/625000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-995455301/1000000000) := cos_encl2 _ (827/256) (isub (-622893691/625000000) (-995455301/1000000000) (imul_py (-2490132797/2500000000) (-4980160439/5000000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-1441967/2500000000) (1441967/2500000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (-476159133/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-3291383/40000000) := sin_encl2 _ (827/256) (iadd (-476159133/5000000000) (-3291383/40000000) (imul_py (-887591379/10000000000) (-887572637/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_nx (-64726887/10000000000) (64726887/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-616669067/2500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-60946021/250000000) := imul_px (-616669067/2500000000) (-60946021/250000000) hp15 hc15 (by norm_num)
  have hi15 : (-11785021/500000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-201512511/10000000000) := imul_px (-11785021/500000000) (-201512511/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (-5995523787/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-11486540093/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (6286056219/2000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (31952314337/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3973211/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16 : (865367/262144) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (868777/262144) := imul_nn (865367/262144) (868777/262144) hT hL16 (by norm_num)
  have hd16 := dtrig _ (3387/1024) (1705/262144) (by norm_num) hx16
  have hc16 : (-197464887/200000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-1970307631/2000000000) := cos_encl2 _ (3387/1024) (isub (-197464887/200000000) (-1970307631/2000000000) (imul_py (-2465623889/2500000000) (-9862286949/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_nx (-5374397/5000000000) (5374397/5000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-1716774889/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-397111857/2500000000) := sin_encl2 _ (3387/1024) (iadd (-1716774889/10000000000) (-397111857/2500000000) (imul_py (-1652628637/10000000000) (-20657421/125000000) pt42.2 hd16.1 (by norm_num)) (imul_nx (-16036563/2500000000) (16036563/2500000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-1181832201/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-72908103/312500000) := imul_px (-1181832201/5000000000) (-72908103/312500000) hp16 hc16 (by norm_num)
  have hi16 : (-102749399/2500000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-376179027/10000000000) := imul_px (-102749399/2500000000) (-376179027/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (-1794338997/1250000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-13819599389/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (31019283499/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (3157613531/1000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (962505/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1946435/8388608) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17 : (1768523/524288) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (1775541/524288) := imul_nn (1768523/524288) (1775541/524288) hT hL17 (by norm_num)
  have hd17 := dtrig _ (3461/1024) (3509/524288) (by norm_num) hx17
  have hc17 : (-9733227871/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-9701414253/10000000000) := cos_encl2 _ (3461/1024) (isub (-9733227871/10000000000) (-9701414253/10000000000) (imul_py (-1943485977/2000000000) (-9717212239/10000000000) pt45.1 hd17.1 (by norm_num)) (imul_nx (-7898993/5000000000) (7898993/5000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-606363029/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-2295323939/10000000000) := sin_encl2 _ (3461/1024) (iadd (-606363029/2500000000) (-2295323939/10000000000) (imul_py (-1180207231/5000000000) (-2360361593/10000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-32518827/5000000000) (32518827/5000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-2258431363/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-2226271563/10000000000) := imul_px (-2258431363/10000000000) (-2226271563/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (-112557051/2000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-526728813/10000000000) := imul_px (-112557051/2000000000) (-526728813/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (-16613143339/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-2005733869/1250000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (7614124561/2500000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (31049406497/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (934343/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3779813/16777216) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18 : (3608515/1048576) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (3622973/1048576) := imul_nn (3608515/1048576) (3622973/1048576) hT hL18 (by norm_num)
  have hd18 := dtrig _ (3531/1024) (7229/1048576) (by norm_num) hx18
  have hc18 : (-1910862821/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-2378116391/2500000000) := cos_encl2 _ (3531/1024) (isub (-1910862821/2000000000) (-2378116391/2500000000) (imul_py (-4766751557/5000000000) (-1906655311/2000000000) pt48.1 hd18.1 (by norm_num)) (imul_nx (-20810991/10000000000) (20810991/10000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-771096681/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-738216229/2500000000) := sin_encl2 _ (3531/1024) (iadd (-771096681/2500000000) (-738216229/2500000000) (imul_py (-3018661689/10000000000) (-3018589951/10000000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-13145007/2000000000) (13145007/2000000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-2152533571/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-2119041827/10000000000) := imul_px (-2152533571/10000000000) (-2119041827/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (-694895091/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-657794157/10000000000) := imul_px (-694895091/10000000000) (-657794157/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (-1876567691/1000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-18164912779/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (29761603153/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (1519580617/500000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3633851/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3675893/16777216) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19 : (229751/65536) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (230665/65536) := imul_nn (229751/65536) (230665/65536) hT hL19 (by norm_num)
  have hd19 := dtrig _ (3597/1024) (457/65536) (by norm_num) hx19
  have hc19 : (-4672284243/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9293765741/10000000000) := cos_encl2 _ (3597/1024) (isub (-4672284243/5000000000) (-9293765741/10000000000) (imul_py (-1863856081/2000000000) (-4659526911/5000000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-25288081/10000000000) (25288081/10000000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-3691418337/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-3561358511/10000000000) := sin_encl2 _ (3597/1024) (iadd (-3691418337/10000000000) (-3561358511/10000000000) (imul_py (-362643251/1000000000) (-1813172169/5000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-64985827/10000000000) (64985827/10000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-1023698863/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-503244399/2500000000) := imul_px (-1023698863/5000000000) (-503244399/2500000000) hp19 hc19 (by norm_num)
  have hi19 : (-808790853/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-385685151/5000000000) := imul_px (-808790853/10000000000) (-385685151/5000000000) hp19 hs19 (by norm_num)
  have hS19 : (-5203268659/2500000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-161423123/80000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (289528123/100000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (14810121019/5000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3538293/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3579947/16777216) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20 : (3739877/1048576) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (3754779/1048576) := imul_nn (3739877/1048576) (3754779/1048576) hT hL20 (by norm_num)
  have hd20 := dtrig _ (7319/2048) (7451/1048576) (by norm_num) hx20
  have hc20 : (-9110484939/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-1131341927/1250000000) := cos_encl2 _ (7319/2048) (isub (-9110484939/10000000000) (-1131341927/1250000000) (imul_py (-4540362403/5000000000) (-9080495549/10000000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-29760133/10000000000) (29760133/10000000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-850531311/2000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-1030874673/2500000000) := sin_encl2 _ (7319/2048) (iadd (-850531311/2000000000) (-1030874673/2500000000) (imul_py (-1047032623/2500000000) (-837604951/2000000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-64526063/10000000000) (64526063/10000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-972004331/5000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1908788309/10000000000) := imul_px (-972004331/5000000000) (-1908788309/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-113429763/1250000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-434820251/5000000000) := imul_px (-113429763/1250000000) (-434820251/5000000000) hp20 hs20 (by norm_num)
  have hS20 : (-11378541649/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-5521669671/2500000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (7011343549/2500000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (449228149/156250000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (862433/4194304) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (54547/262144) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21 : (950145/262144) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (953983/262144) := imul_nn (950145/262144) (953983/262144) hT hL21 (by norm_num)
  have hd21 := dtrig _ (3719/1024) (1919/262144) (by norm_num) hx21
  have hc21 : (-4428325399/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4393739777/5000000000) := cos_encl2 _ (3719/1024) (isub (-4428325399/5000000000) (-4393739777/5000000000) (imul_py (-1102772921/1250000000) (-1102743373/1250000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-3446743/1000000000) (3446743/1000000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-37288963/78125000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4643697211/10000000000) := sin_encl2 _ (3719/1024) (iadd (-37288963/78125000) (-4643697211/10000000000) (imul_py (-4708405317/10000000000) (-2354139579/5000000000) pt57.2 hd21.1 (by norm_num)) (imul_nx (-64581947/10000000000) (64581947/10000000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-921447241/5000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-1806881989/10000000000) := imul_px (-921447241/5000000000) (-1806881989/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-993164583/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-477418627/5000000000) := imul_px (-993164583/10000000000) (-477418627/5000000000) hp21 hs21 (by norm_num)
  have hS21 : (-1229998889/500000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-23893560673/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (27052209613/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (13897882141/5000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (841839/4194304) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (1704133/8388608) := rpow_mid 22 (by norm_num) rp61 rp62 h1 h2
  have hx22 : (3859009/1048576) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (3874239/1048576) := imul_nn (3859009/1048576) (3874239/1048576) hT hL22 (by norm_num)
  have hd22 := dtrig _ (59/16) (7615/1048576) (by norm_num) hx22
  have hc22 : (-8584270587/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-8508635121/10000000000) := cos_encl2 _ (59/16) (isub (-8584270587/10000000000) (-8508635121/10000000000) (imul_py (-8546565541/10000000000) (-8546340167/10000000000) pt60.1 hd22.1 (by norm_num)) (imul_nx (-18852523/5000000000) (18852523/5000000000) pt60.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-5254004861/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-51297337/100000000) := sin_encl2 _ (59/16) (iadd (-5254004861/10000000000) (-51297337/100000000) (imul_py (-5191937737/10000000000) (-648975103/1250000000) pt60.2 hd22.1 (by norm_num)) (imul_nx (-15516781/2500000000) (15516781/2500000000) pt60.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-871940779/5000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-34155373/200000000) := imul_px (-871940779/5000000000) (-34155373/200000000) hp22 hc22 (by norm_num)
  have hi22 : (-266835781/2500000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1029589149/10000000000) := imul_px (-266835781/2500000000) (-1029589149/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-13171929669/5000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-25601329323/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (25984866489/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (26766175133/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3290481/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (832759/4194304) := rpow_mid 23 (by norm_num) rp64 rp65 h1 h2
  have hx23 : (3914541/1048576) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (3930323/1048576) := imul_nn (3914541/1048576) (3930323/1048576) hT hL23 (by norm_num)
  have hd23 := dtrig _ (7661/2048) (7891/1048576) (by norm_num) hx23
  have hc23 : (-4150351601/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-4107796877/5000000000) := cos_encl2 _ (7661/2048) (isub (-4150351601/5000000000) (-4107796877/5000000000) (imul_py (-41291327/50000000) (-2064507889/2500000000) pt63.1 hd23.1 (by norm_num)) (imul_nx (-21218901/5000000000) (21218901/5000000000) pt63.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-1425347329/2500000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-5576935403/10000000000) := sin_encl2 _ (7661/2048) (iadd (-1425347329/2500000000) (-5576935403/10000000000) (imul_py (-5639242201/10000000000) (-2819541259/5000000000) pt63.2 hd23.1 (by norm_num)) (imul_nx (-12429423/2000000000) (12429423/2000000000) pt63.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-1648064923/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-161130757/1000000000) := imul_px (-1648064923/10000000000) (-161130757/1000000000) hp23 hc23 (by norm_num)
  have hi23 : (-565991791/5000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-546896457/5000000000) := imul_px (-565991791/5000000000) (-546896457/5000000000) hp23 hs23 (by norm_num)
  have hS23 : (-27991924261/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-27212636893/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (24852882907/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (25672382219/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (804631/4194304) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (3258733/16777216) := rpow_mid 24 (by norm_num) rp67 rp68 h1 h2
  have hx24 : (3967675/1048576) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (3983685/1048576) := imul_nn (3967675/1048576) (3983685/1048576) hT hL24 (by norm_num)
  have hd24 := dtrig _ (7765/2048) (8005/1048576) (by norm_num) hx24
  have hc24 : (-2001892641/2500000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (-24734211/31250000) := cos_encl2 _ (7765/2048) (isub (-2001892641/2500000000) (-24734211/31250000) (imul_py (-7961375041/10000000000) (-7961143043/10000000000) pt66.1 hd24.1 (by norm_num)) (imul_nx (-46195523/10000000000) (46195523/10000000000) pt66.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24 : (-1222387193/2000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (-5990202763/10000000000) := sin_encl2 _ (7765/2048) (iadd (-1222387193/2000000000) (-5990202763/10000000000) (imul_py (-6051157531/10000000000) (-6050981197/10000000000) pt66.2 hd24.1 (by norm_num)) (imul_nx (-30389217/5000000000) (30389217/5000000000) pt66.1 hd24.2 (by norm_num)) (by norm_num))
  have hr24 : (-1555355457/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (-23724929/156250000) := imul_px (-1555355457/10000000000) (-23724929/156250000) hp24 hc24 (by norm_num)
  have hi24 : (-118715569/1000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (-574577193/5000000000) := imul_px (-118715569/1000000000) (-574577193/5000000000) hp24 hs24 (by norm_num)
  have hS24 : (-14773639859/5000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (-28731032349/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (23665727217/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (24523227833/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (3150983/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (1595429/8388608) := rpow_mid 25 (by norm_num) rp70 rp71 h1 h2
  have hx25 : (2009137/524288) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (2017231/524288) := imul_nn (2009137/524288) (2017231/524288) hT hL25 (by norm_num)
  have hd25 := dtrig _ (983/256) (4047/524288) (by norm_num) hx25
  have hc25 : (-7709301009/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (-1902456157/2500000000) := cos_encl2 _ (983/256) (isub (-7709301009/10000000000) (-1902456157/2500000000) (imul_py (-7659676917/10000000000) (-95743109/125000000) pt69.1 hd25.1 (by norm_num)) (imul_nx (-12406023/2500000000) (12406023/2500000000) pt69.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25 : (-6487916027/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (-1592368449/2500000000) := sin_encl2 _ (983/256) (iadd (-6487916027/10000000000) (-1592368449/2500000000) (imul_py (-257151627/400000000) (-1607149787/2500000000) pt69.2 hd25.1 (by norm_num)) (imul_nx (-7390669/1250000000) (7390669/1250000000) pt69.1 hd25.2 (by norm_num)) (by norm_num))
  have hr25 : (-1466231633/10000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (-285845137/2000000000) := imul_px (-1466231633/10000000000) (-285845137/2000000000) hp25 hc25 (by norm_num)
  have hi25 : (-49357459/400000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (-598135699/5000000000) := imul_px (-49357459/400000000) (-598135699/5000000000) hp25 hs25 (by norm_num)
  have hS25 : (-31013511351/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (-15080129017/5000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (11215895371/5000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (4665391287/2000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (3087427/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (48859/262144) := rpow_mid 26 (by norm_num) rp73 rp74 h1 h2
  have hx26 : (4067419/1048576) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (4083621/1048576) := imul_nn (4067419/1048576) (4083621/1048576) hT hL26 (by norm_num)
  have hd26 := dtrig _ (995/256) (8101/1048576) (by norm_num) hx26
  have hc26 : (-7402409403/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-3648709691/5000000000) := cos_encl2 _ (995/256) (isub (-7402409403/10000000000) (-3648709691/5000000000) (imul_py (-1837506017/2500000000) (-7349804717/10000000000) pt72.1 hd26.1 (by norm_num)) (imul_nx (-10477067/2000000000) (10477067/2000000000) pt72.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26 : (-6837429167/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (-420228651/625000000) := sin_encl2 _ (995/256) (iadd (-6837429167/10000000000) (-420228651/625000000) (imul_py (-6780644971/10000000000) (-1695110653/2500000000) pt72.2 hd26.1 (by norm_num)) (imul_nx (-14196049/2500000000) (14196049/2500000000) pt72.1 hd26.2 (by norm_num)) (by norm_num))
  have hr26 : (-344919511/2500000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-53716301/400000000) := imul_px (-344919511/2500000000) (-53716301/400000000) hp26 hc26 (by norm_num)
  have hi26 : (-318593933/2500000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (-123732117/1000000000) := imul_px (-318593933/2500000000) (-123732117/1000000000) hp26 hs26 (by norm_num)
  have hS26 : (-6478637879/2000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (-31503165559/10000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (2115741501/1000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (4417927053/2000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (378435/2097152) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (1533357/8388608) := rpow_mid 27 (by norm_num) rp76 rp77 h1 h2
  have hx27 : (4114325/1048576) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (4130923/1048576) := imul_nn (4114325/1048576) (4130923/1048576) hT hL27 (by norm_num)
  have hd27 := dtrig _ (2013/512) (8299/1048576) (by norm_num) hx27
  have hc27 : (-7094336271/10000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-3490834029/5000000000) := cos_encl2 _ (2013/512) (isub (-7094336271/10000000000) (-3490834029/5000000000) (imul_py (-3519056191/5000000000) (-7037891947/10000000000) pt75.1 hd27.1 (by norm_num)) (imul_nx (-56223889/10000000000) (56223889/10000000000) pt75.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27 : (-3579786903/5000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (-7047944421/10000000000) := sin_encl2 _ (2013/512) (iadd (-3579786903/5000000000) (-7047944421/10000000000) (imul_py (-7103870361/10000000000) (-3551823933/5000000000) pt75.2 hd27.1 (by norm_num)) (imul_nx (-11140689/2000000000) (11140689/2000000000) pt75.1 hd27.2 (by norm_num)) (by norm_num))
  have hr27 : (-259355311/2000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-78740941/625000000) := imul_px (-259355311/2000000000) (-78740941/625000000) hp27 hc27 (by norm_num)
  have hi27 : (-26174027/200000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (-5087259/40000000) := imul_px (-26174027/200000000) (-5087259/40000000) hp27 hs27 (by norm_num)
  have hS27 : (-673799319/200000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (-6552604123/2000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (992435683/500000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (4163564103/2000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (46419/262144) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (3009743/16777216) := rpow_mid 28 (by norm_num) rp79 rp80 h1 h2
  have hx28 : (2079939/524288) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (2088253/524288) := imul_nn (2079939/524288) (2088253/524288) hT hL28 (by norm_num)
  have hd28 := dtrig _ (8141/2048) (4157/524288) (by norm_num) hx28
  have hc28 : (-3390774169/5000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-6663943711/10000000000) := cos_encl2 _ (8141/2048) (isub (-3390774169/5000000000) (-6663943711/10000000000) (imul_py (-3361425843/5000000000) (-6722640363/10000000000) pt78.1 hd28.1 (by norm_num)) (imul_nx (-14674163/2500000000) (14674163/2500000000) pt78.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28 : (-372811361/500000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (-3674692789/5000000000) := sin_encl2 _ (8141/2048) (iadd (-372811361/500000000) (-3674692789/5000000000) (imul_py (-7402922749/10000000000) (-7402690049/10000000000) pt78.2 hd28.1 (by norm_num)) (imul_nx (-53304471/10000000000) (53304471/10000000000) pt78.1 hd28.2 (by norm_num)) (by norm_num))
  have hr28 : (-48662943/400000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-1180014049/10000000000) := imul_px (-48662943/400000000) (-1180014049/10000000000) hp28 hc28 (by norm_num)
  have hi28 : (-267521473/2000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (-1301388279/10000000000) := imul_px (-267521473/2000000000) (-1301388279/10000000000) hp28 hs28 (by norm_num)
  have hS28 : (-1396261581/400000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (-4242879333/1250000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (3702221259/2000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (4879108059/2500000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (2917145/16777216) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (1477887/8388608) := rpow_mid 29 (by norm_num) rp82 rp83 h1 h2
  have hx29 : (131373/32768) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (131891/32768) := imul_nn (131373/32768) (131891/32768) hT hL29 (by norm_num)
  have hd29 := dtrig _ (8227/2048) (259/32768) (by norm_num) hx29
  have hc29 : (-1293368773/2000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-3172629651/5000000000) := cos_encl2 _ (8227/2048) (isub (-1293368773/2000000000) (-3172629651/5000000000) (imul_py (-6406151639/10000000000) (-800743941/1250000000) pt81.1 hd29.1 (by norm_num)) (imul_nx (-30346113/5000000000) (30346113/5000000000) pt81.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29 : (-966156951/1250000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (-7627746627/10000000000) := sin_encl2 _ (8227/2048) (iadd (-966156951/1250000000) (-7627746627/10000000000) (imul_py (-7678621047/10000000000) (-1919595297/2500000000) pt81.2 hd29.1 (by norm_num)) (imul_nx (-50634561/10000000000) (50634561/10000000000) pt81.1 hd29.2 (by norm_num)) (by norm_num))
  have hr29 : (-1139314709/10000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-220656889/2000000000) := imul_px (-1139314709/10000000000) (-220656889/2000000000) hp29 hc29 (by norm_num)
  have hi29 : (-340430927/2500000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (-132627743/1000000000) := imul_px (-340430927/2500000000) (-132627743/1000000000) hp29 hs29 (by norm_num)
  have hS29 : (-18022927117/5000000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (-35046319109/10000000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (17149382587/10000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (9095077403/5000000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (358277/2097152) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (2904555/16777216) := rpow_mid 30 (by norm_num) rp85 rp86 h1 h2
  have hx30 : (4246261/1048576) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (4263179/1048576) := imul_nn (4246261/1048576) (4263179/1048576) hT hL30 (by norm_num)
  have hd30 := dtrig _ (4155/1024) (8459/1048576) (by norm_num) hx30
  have hc30 : (-769221239/1250000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-1205119379/2000000000) := cos_encl2 _ (4155/1024) (isub (-769221239/1250000000) (-1205119379/2000000000) (imul_py (-6089782483/10000000000) (-1522396081/2500000000) pt84.1 hd30.1 (by norm_num)) (imul_nx (-63987429/10000000000) (63987429/10000000000) pt84.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30 : (-3990498147/5000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-7882484047/10000000000) := sin_encl2 _ (4155/1024) (iadd (-3990498147/5000000000) (-7882484047/10000000000) (imul_py (-396593461/500000000) (-7931611121/10000000000) pt84.2 hd30.1 (by norm_num)) (imul_nx (-24563537/5000000000) (24563537/5000000000) pt84.1 hd30.2 (by norm_num)) (by norm_num))
  have hr30 : (-532685613/5000000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-1029411687/10000000000) := imul_px (-532685613/5000000000) (-1029411687/10000000000) hp30 hc30 (by norm_num)
  have hi30 : (-1381709737/10000000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-1346641891/10000000000) := imul_px (-1381709737/10000000000) (-1346641891/10000000000) hp30 hs30 (by norm_num)
  have hS30 : (-1855561273/500000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-9018932699/2500000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (315353457/200000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (3368702583/2000000000) := SI_step 29 hI29 hi30 (by norm_num)
  have hL31 := logb31
  have hp31 : (1408901/8388608) ≤ (((31:ℕ)):ℝ)^(-σ) ∧ (((31:ℕ)):ℝ)^(-σ) ≤ (713965/4194304) := rpow_mid 31 (by norm_num) rp88 rp89 h1 h2
  have hx31 : (2143599/524288) ≤ t * Real.log (((31:ℕ)):ℝ) ∧ t * Real.log (((31:ℕ)):ℝ) ≤ (2152081/524288) := imul_nn (2143599/524288) (2152081/524288) hT hL31 (by norm_num)
  have hd31 := dtrig _ (4195/1024) (4241/524288) (by norm_num) hx31
  have hc31 : (-5841413307/10000000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ≤ (-1141830383/2000000000) := cos_encl2 _ (4195/1024) (isub (-5841413307/10000000000) (-1141830383/2000000000) (imul_py (-5775377087/10000000000) (-1155037627/2000000000) pt87.1 hd31.1 (by norm_num)) (imul_nx (-3301811/500000000) (3301811/500000000) pt87.2 hd31.2 (by norm_num)) (by norm_num))
  have hs31 : (-4105178747/5000000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ≤ (-8116655599/10000000000) := sin_encl2 _ (4195/1024) (iadd (-4105178747/5000000000) (-8116655599/10000000000) (imul_py (-816364009/1000000000) (-8163373003/10000000000) pt87.2 hd31.1 (by norm_num)) (imul_nx (-11679351/2500000000) (11679351/2500000000) pt87.1 hd31.2 (by norm_num)) (by norm_num))
  have hr31 : (-994340099/10000000000) ≤ rr 31 σ t ∧ rr 31 σ t ≤ (-479437699/5000000000) := imul_px (-994340099/10000000000) (-479437699/5000000000) hp31 hc31 (by norm_num)
  have hi31 : (-5590351/40000000) ≤ ii 31 σ t ∧ ii 31 σ t ≤ (-681612741/5000000000) := imul_px (-5590351/40000000) (-681612741/5000000000) hp31 hs31 (by norm_num)
  have hS31 : (-38105565559/10000000000) ≤ SR 31 σ t ∧ SR 31 σ t ≤ (-18517303097/5000000000) := SR_step 30 hS30 hr31 (by norm_num)
  have hI31 : (143700851/100000000) ≤ SI 31 σ t ∧ SI 31 σ t ≤ (15480287433/10000000000) := SI_step 30 hI30 hi31 (by norm_num)
  have hL32 := logb32
  have hp32 : (2771705/16777216) ≤ (((32:ℕ)):ℝ)^(-σ) ∧ (((32:ℕ)):ℝ)^(-σ) ≤ (2809489/16777216) := rpow_mid 32 (by norm_num) rp91 rp92 h1 h2
  have hx32 : (4326337/1048576) ≤ t * Real.log (((32:ℕ)):ℝ) ∧ t * Real.log (((32:ℕ)):ℝ) ≤ (4343871/1048576) := imul_nn (4326337/1048576) (4343871/1048576) hT hL32 (by norm_num)
  have hd32 := dtrig _ (8467/2048) (8767/1048576) (by norm_num) hx32
  have hc32 : (-5534456047/10000000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ≤ (-1078844253/2000000000) := cos_encl2 _ (8467/2048) (isub (-5534456047/10000000000) (-1078844253/2000000000) (imul_py (-5464434153/10000000000) (-5464243159/10000000000) pt90.1 hd32.1 (by norm_num)) (imul_nx (-35010947/5000000000) (35010947/5000000000) pt90.2 hd32.2 (by norm_num)) (by norm_num))
  have hs32 : (-8420647647/10000000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ≤ (-2082245039/2500000000) := sin_encl2 _ (8467/2048) (iadd (-8420647647/10000000000) (-2082245039/2500000000) (imul_py (-8374960263/10000000000) (-418733377/500000000) pt90.2 hd32.1 (by norm_num)) (imul_nx (-5710923/1250000000) (5710923/1250000000) pt90.1 hd32.2 (by norm_num)) (by norm_num))
  have hr32 : (-231698057/2500000000) ≤ rr 32 σ t ∧ rr 32 σ t ≤ (-891160371/10000000000) := imul_px (-231698057/2500000000) (-891160371/10000000000) hp32 hc32 (by norm_num)
  have hi32 : (-282021963/2000000000) ≤ ii 32 σ t ∧ ii 32 σ t ≤ (-1376001593/10000000000) := imul_px (-282021963/2000000000) (-1376001593/10000000000) hp32 hs32 (by norm_num)
  have hS32 : (-39032357787/10000000000) ≤ SR 32 σ t ∧ SR 32 σ t ≤ (-7585153313/2000000000) := SR_step 31 hS31 hr32 (by norm_num)
  have hI32 : (2591995057/2000000000) ≤ SI 32 σ t ∧ SI 32 σ t ≤ (176303573/125000000) := SI_step 31 hI31 hi32 (by norm_num)
  have hL33 := logb33
  have hp33 : (2727747/16777216) ≤ (((33:ℕ)):ℝ)^(-σ) ∧ (((33:ℕ)):ℝ)^(-σ) ≤ (172829/1048576) := rpow_mid 33 (by norm_num) rp94 rp95 h1 h2
  have hx33 : (1091313/262144) ≤ t * Real.log (((33:ℕ)):ℝ) ∧ t * Real.log (((33:ℕ)):ℝ) ≤ (1095695/262144) := imul_nn (1091313/262144) (1095695/262144) hT hL33 (by norm_num)
  have hd33 := dtrig _ (8543/2048) (2191/262144) (by norm_num) hx33
  have hc33 : (-261079901/500000000) ≤ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ≤ (-634766217/1250000000) := cos_encl2 _ (8543/2048) (isub (-261079901/500000000) (-634766217/1250000000) (imul_py (-2574976909/5000000000) (-2574886969/5000000000) pt93.1 hd33.1 (by norm_num)) (imul_nx (-35822101/5000000000) (35822101/5000000000) pt93.2 hd33.2 (by norm_num)) (by norm_num))
  have hs33 : (-4307486421/5000000000) ≤ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ≤ (-8528586793/10000000000) := sin_encl2 _ (8543/2048) (iadd (-4307486421/5000000000) (-8528586793/10000000000) (imul_py (-8571929519/10000000000) (-2142907529/2500000000) pt93.2 hd33.1 (by norm_num)) (imul_nx (-43043323/10000000000) (43043323/10000000000) pt93.1 hd33.2 (by norm_num)) (by norm_num))
  have hr33 : (-3442549/40000000) ≤ rr 33 σ t ∧ rr 33 σ t ≤ (-412817393/5000000000) := imul_px (-3442549/40000000) (-412817393/5000000000) hp33 hc33 (by norm_num)
  have hi33 : (-1419942037/10000000000) ≤ ii 33 σ t ∧ ii 33 σ t ≤ (-693316073/5000000000) := imul_px (-1419942037/10000000000) (-693316073/5000000000) hp33 hs33 (by norm_num)
  have hS33 : (-39892995037/10000000000) ≤ SR 33 σ t ∧ SR 33 σ t ≤ (-38751401351/10000000000) := SR_step 32 hS32 hr33 (by norm_num)
  have hI33 : (360626039/312500000) ≤ SI 33 σ t ∧ SI 33 σ t ≤ (6358826847/5000000000) := SI_step 32 hI32 hi33 (by norm_num)
  have hL34 := logb34
  have hp34 : (2685767/16777216) ≤ (((34:ℕ)):ℝ)^(-σ) ∧ (((34:ℕ)):ℝ)^(-σ) ≤ (170189/1048576) := rpow_mid 34 (by norm_num) rp97 rp98 h1 h2
  have hx34 : (2201261/524288) ≤ t * Real.log (((34:ℕ)):ℝ) ∧ t * Real.log (((34:ℕ)):ℝ) ≤ (2210131/524288) := imul_nn (2201261/524288) (2210131/524288) hT hL34 (by norm_num)
  have hd34 := dtrig _ (1077/256) (4435/524288) (by norm_num) hx34
  have hc34 : (-4915222021/10000000000) ≤ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ≤ (-2383507243/5000000000) := cos_encl2 _ (1077/256) (isub (-4915222021/10000000000) (-2383507243/5000000000) (imul_py (-4841204859/10000000000) (-151282239/312500000) pt96.1 hd34.1 (by norm_num)) (imul_nx (-37008581/5000000000) (37008581/5000000000) pt96.2 hd34.2 (by norm_num)) (by norm_num))
  have hs34 : (-8790965653/10000000000) ≤ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ≤ (-1741749641/2000000000) := sin_encl2 _ (1077/256) (iadd (-8790965653/10000000000) (-1741749641/2000000000) (imul_py (-8750013459/10000000000) (-8749700399/10000000000) pt96.2 hd34.1 (by norm_num)) (imul_nx (-20476097/5000000000) (20476097/5000000000) pt96.1 hd34.2 (by norm_num)) (by norm_num))
  have hr34 : (-24930141/312500000) ≤ rr 34 σ t ∧ rr 34 σ t ≤ (-763123643/10000000000) := imul_px (-24930141/312500000) (-763123643/10000000000) hp34 hc34 (by norm_num)
  have hi34 : (-142681661/1000000000) ≤ ii 34 σ t ∧ ii 34 σ t ≤ (-348533221/2500000000) := imul_px (-142681661/1000000000) (-348533221/2500000000) hp34 hs34 (by norm_num)
  have hS34 : (-40690759549/10000000000) ≤ SR 34 σ t ∧ SR 34 σ t ≤ (-19757262497/5000000000) := SR_step 33 hS33 hr34 (by norm_num)
  have hI34 : (5056608319/5000000000) ≤ SI 34 σ t ∧ SI 34 σ t ≤ (1132352081/1000000000) := SI_step 33 hI33 hi34 (by norm_num)
  have e1 := imul_nx (1898549443/1000000000) (19709586657/10000000000) hM hS34 (by norm_num)
  have e2 := imul_nn (12041048559/10000000000) (13535145969/10000000000) hT hI34 (by norm_num)
  have e3 := icmul (-423812397/156250000) (-12973101931/5000000000) (((34:ℕ)):ℝ) (by positivity) hr34 (by norm_num)
  have hPR : (3902549581/10000000000) ≤ PRe 34 σ t ∧ PRe 34 σ t ≤ (1824632191/2500000000) := iadd (3902549581/10000000000) (1824632191/2500000000) (iadd (31026542989/10000000000) (16622366313/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-12159543381/2500000000) (-1176174533/250000000) hT hS34 (by norm_num)
  have f2 := imul_py (-5484830393/10000000000) (-1214771139/2500000000) hM hI34 (by norm_num)
  have f3 := icmul (-2425588237/500000000) (-5925064757/1250000000) (((34:ℕ)):ℝ) (by positivity) hi34 (by norm_num)
  have hPI : (113169659/312500000) ≤ PIm 34 σ t ∧ PIm 34 σ t ≤ (6949613813/10000000000) := isub (113169659/312500000) (6949613813/10000000000) (isub (-5472386121/1250000000) (-41562150927/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3902549581/10000000000)^2 ≤ PRe 34 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (113169659/312500000)^2 ≤ PIm 34 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 34 σ t (33/64) (133/256) (153/128) (170189/1048576) (3902549581/10000000000) (113169659/312500000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp34.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx1 (σ t : ℝ) (h1 : (133/256) ≤ σ) (h2 : σ ≤ (67/128)) (h3 : (381/320) ≤ t) (h4 : t ≤ (153/128)) : ZC σ t := by
  refine ⟨30, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (381/320) ≤ t ∧ t ≤ (153/128) := ⟨h3, h4⟩
  have hM : (-123/256) ≤ σ - 1 ∧ σ - 1 ≤ (-61/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5851881/8388608) := rpow_mid 2 (by norm_num) rp99 rp100 h1 h2
  have hx2 : (864857/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (868775/1048576) := imul_nn (864857/1048576) (868775/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1693/2048) (1959/1048576) (by norm_num) hx2
  have hc2 : (6759609647/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (6787109873/10000000000) := cos_encl2 _ (1693/2048) (isub (6759609647/10000000000) (6787109873/10000000000) (imul_nn (6773353849/10000000000) (6773365671/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-6872101/5000000000) (6872101/5000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3672032817/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (921173391/1250000000) := sin_encl2 _ (1693/2048) (iadd (3672032817/5000000000) (921173391/1250000000) (imul_nn (7356719961/10000000000) (7356732801/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-12654327/10000000000) (12654327/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4702741749/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4734678187/10000000000) := imul_nn (4702741749/10000000000) (4734678187/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (510935481/1000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (5140873971/10000000000) := imul_nn (510935481/1000000000) (5140873971/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (14702741749/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14734678187/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (510935481/1000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (5140873971/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (18517/32768) := rpow_mid 3 (by norm_num) rp101 rp102 h1 h2
  have hx3 : (1371441/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1376975/1048576) := imul_nn (1371441/1048576) (1376975/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (671/512) (2767/1048576) (by norm_num) hx3
  have hc3 : (2547707587/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1299357843/5000000000) := cos_encl2 _ (671/512) (isub (2547707587/10000000000) (1299357843/5000000000) (imul_nn (643301789/2500000000) (2573216117/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-25499569/10000000000) (25499569/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1207054287/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2417512109/2500000000) := sin_encl2 _ (671/512) (iadd (1207054287/1250000000) (2417512109/2500000000) (imul_nn (9663224543/10000000000) (9663258189/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-6790247/10000000000) (6790247/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1433528479/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1468518627/10000000000) := imul_nn (1433528479/10000000000) (1468518627/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (679177903/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1092897259/2000000000) := imul_nn (679177903/1250000000) (1092897259/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (4034067557/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8101598407/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (5271389017/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (5302680133/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8164527/16777216) := rpow_mid 4 (by norm_num) rp103 rp104 h1 h2
  have hx4 : (865367/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (868777/524288) := imul_nn (865367/524288) (868777/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3387/2048) (1705/524288) (by norm_num) hx4
  have hc4 : (-215394477/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-398378451/5000000000) := cos_encl2 _ (3387/2048) (isub (-215394477/2500000000) (-398378451/5000000000) (imul_py (-414584799/5000000000) (-207291303/2500000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-3240831/1000000000) (3240831/1000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4981407709/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2492065271/2500000000) := sin_encl2 _ (3387/2048) (iadd (4981407709/5000000000) (2492065271/2500000000) (imul_nn (4982755951/5000000000) (49827823/50000000) pt6.2 hd4.1 (by norm_num)) (imul_nx (-674121/2500000000) (674121/2500000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-419281489/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-385642519/10000000000) := imul_px (-419281489/10000000000) (-385642519/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4822154953/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1212747943/2500000000) := imul_nn (4822154953/10000000000) (1212747943/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (15716988739/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3163510859/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (15364932987/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7728176019/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3635409/8388608) := rpow_mid 5 (by norm_num) rp105 rp106 h1 h2
  have hx5 : (2009137/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2017231/1048576) := imul_nn (2009137/1048576) (2017231/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (983/512) (4047/1048576) (by norm_num) hx5
  have hc5 : (-3457029241/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-423058761/1250000000) := cos_encl2 _ (983/512) (isub (-3457029241/10000000000) (-423058761/1250000000) (imul_py (-855190601/2500000000) (-136829477/400000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-36266837/10000000000) (36266837/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2345862381/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4704962257/5000000000) := sin_encl2 _ (983/512) (iadd (2345862381/2500000000) (4704962257/5000000000) (imul_nn (375866081/400000000) (9396722013/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-13202501/10000000000) (13202501/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-1498188403/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1457549867/10000000000) := imul_px (-1498188403/10000000000) (-1457549867/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (4041059681/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4078021559/10000000000) := imul_nn (4041059681/10000000000) (4078021559/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (888675021/625000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (3590001107/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (4851498167/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19534373597/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3306863/8388608) := rpow_mid 6 (by norm_num) rp107 rp108 h1 h2
  have hx6 : (2236941/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2246131/1048576) := imul_nn (2236941/1048576) (2246131/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (2189/1024) (4595/1048576) (by norm_num) hx6
  have hc6 : (-1351788373/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1333292293/2500000000) := cos_encl2 _ (2189/1024) (isub (-1351788373/2500000000) (-1333292293/2500000000) (imul_py (-2685093557/5000000000) (-107402711/200000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-18483189/5000000000) (18483189/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4206044719/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (8459236189/10000000000) := sin_encl2 _ (2189/1024) (iadd (4206044719/5000000000) (8459236189/10000000000) (imul_nn (1687124463/2000000000) (527231457/625000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-23532877/10000000000) (23532877/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-213154743/1000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-2087717007/10000000000) := imul_px (-213154743/1000000000) (-2087717007/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (3292988019/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3334705253/10000000000) := imul_nn (3292988019/10000000000) (3334705253/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (6043626453/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (12272287421/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (22698980687/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (457381577/200000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6104713/16777216) := rpow_mid 7 (by norm_num) rp109 rp110 h1 h2
  have hx7 : (1214569/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1219479/524288) := imul_nn (1214569/524288) (1219479/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2377/1024) (2455/524288) (by norm_num) hx7
  have hc7 : (-1370847593/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1357134279/2000000000) := cos_encl2 _ (2377/1024) (isub (-1370847593/2000000000) (-1357134279/2000000000) (imul_py (-1363998413/2000000000) (-1363983459/2000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-342459/100000000) (342459/100000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (1820378513/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (459091501/625000000) := sin_encl2 _ (2377/1024) (iadd (1820378513/2500000000) (459091501/625000000) (imul_nn (457090559/625000000) (1828382281/2500000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-7983723/2500000000) (7983723/2500000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-2494046427/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1225198937/5000000000) := imul_px (-2494046427/10000000000) (-1225198937/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (41085209/156250000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1336394241/5000000000) := imul_nn (41085209/156250000) (1336394241/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (9593206479/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (9821889547/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (25328434063/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (6385466833/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2847781/8388608) := rpow_mid 8 (by norm_num) rp111 rp112 h1 h2
  have hx8 : (2595597/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2606323/1048576) := imul_nn (2595597/1048576) (2606323/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (635/256) (5363/1048576) (by norm_num) hx8
  have hc8 : (-7924430077/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-982689957/1250000000) := cos_encl2 _ (635/256) (isub (-7924430077/10000000000) (-982689957/1250000000) (imul_py (-1578605297/2000000000) (-493307703/625000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-3925449/1250000000) (3925449/1250000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (6099593767/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (3090206359/5000000000) := sin_encl2 _ (635/256) (iadd (6099593767/10000000000) (3090206359/5000000000) (imul_nn (383747693/625000000) (6140043397/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-40369321/10000000000) (40369321/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1345100487/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-661812811/2500000000) := imul_px (-1345100487/5000000000) (-661812811/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (1026974293/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2098138561/10000000000) := imul_nn (1026974293/5000000000) (2098138561/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (1380601101/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (7174638303/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (27382382649/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (27640005893/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5357489/16777216) := rpow_mid 9 (by norm_num) rp113 rp114 h1 h2
  have hx9 : (2742883/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2753949/1048576) := imul_nn (2742883/1048576) (2753949/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (671/256) (5533/1048576) (by norm_num) hx9
  have hc9 : (-8701953383/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1729869873/2000000000) := cos_encl2 _ (671/256) (isub (-8701953383/10000000000) (-1729869873/2000000000) (imul_py (-1735142353/2000000000) (-8675590983/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-13120809/5000000000) (13120809/5000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (98545643/200000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (313681831/625000000) := sin_encl2 _ (671/256) (iadd (98545643/200000000) (313681831/625000000) (imul_nn (994612221/2000000000) (4973130341/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-9155791/2000000000) (9155791/2000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2778805467/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-684600051/2500000000) := imul_px (-2778805467/10000000000) (-684600051/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (779993377/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1602694473/10000000000) := imul_nn (779993377/5000000000) (1602694473/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (2062100019/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (4436238099/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (28942369403/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (14621350183/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5026691/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (317007/1048576) := rpow_mid 10 (by norm_num) rp115 rp116 h1 h2
  have hx10 : (2874687/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2886337/1048576) := imul_nn (2874687/1048576) (2886337/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (2813/1024) (5825/1048576) (by norm_num) hx10
  have hc10 : (-2313288713/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-368412321/400000000) := cos_encl2 _ (2813/1024) (isub (-2313288713/2500000000) (-368412321/400000000) (imul_py (-4615901331/5000000000) (-1846332043/2000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-2135219/1000000000) (2135219/1000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (3792329289/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (15579827/40000000) := sin_encl2 _ (2813/1024) (iadd (3792329289/10000000000) (15579827/40000000) (imul_nn (768722673/2000000000) (1921836337/5000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-12821019/2500000000) (12821019/2500000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-559485409/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2759538439/10000000000) := imul_px (-559485409/2000000000) (-2759538439/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (568117723/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1177528911/10000000000) := imul_nn (568117723/5000000000) (1177528911/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (1326772993/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (83834983/500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (30078604849/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (30420229277/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4782067/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4827075/16777216) := rpow_mid 11 (by norm_num) rp117 rp118 h1 h2
  have hx11 : (1496839/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1502969/524288) := imul_nn (1496839/524288) (1502969/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5859/2048) (3065/524288) (by norm_num) hx11
  have hc11 : (-1203083667/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-9592108929/10000000000) := cos_encl2 _ (5859/2048) (isub (-1203083667/1250000000) (-9592108929/10000000000) (imul_py (-2402117807/2500000000) (-9608307037/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-4049527/2500000000) (4049527/2500000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (2714571923/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (706740493/2500000000) := sin_encl2 _ (5859/2048) (iadd (2714571923/10000000000) (706740493/2500000000) (imul_nn (2770743273/10000000000) (1385395311/5000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-1123427/200000000) (1123427/200000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-692293059/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2734071467/10000000000) := imul_px (-692293059/2500000000) (-2734071467/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (773743677/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (50835153/625000000) := imul_nn (773743677/10000000000) (50835153/625000000) hp11 hs11 (by norm_num)
  have hS11 : (-1442399243/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (-1057371807/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (15426174263/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1249343669/400000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4569153/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4613725/16777216) := rpow_mid 12 (by norm_num) rp119 rp120 h1 h2
  have hx12 : (3102181/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (3114523/1048576) := imul_nn (3102181/1048576) (3114523/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (6071/2048) (6171/1048576) (by norm_num) hx12
  have hc12 : (-4926860867/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4916399531/5000000000) := cos_encl2 _ (6071/2048) (isub (-4926860867/5000000000) (-4916399531/5000000000) (imul_py (-9843345629/10000000000) (-9843175167/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-2075221/2000000000) (2075221/2000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (426286827/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (910518233/5000000000) := sin_encl2 _ (6071/2048) (iadd (426286827/2500000000) (910518233/5000000000) (imul_nn (88153831/500000000) (881553577/5000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-1810291/312500000) (1810291/312500000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-677441989/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2677891453/10000000000) := imul_px (-677441989/2500000000) (-2677891453/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (116096123/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (62598001/1250000000) := imul_nn (116096123/2500000000) (62598001/1250000000) hp12 hs12 (by norm_num)
  have hS12 : (-4152167199/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-186763163/500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (15658366509/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (31734375733/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4381673/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (553225/2097152) := rpow_mid 13 (by norm_num) rp121 rp122 h1 h2
  have hx13 : (1601119/524288) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1607585/524288) := imul_nn (1601119/524288) (1607585/524288) hT hL13 (by norm_num)
  have hd13 := dtrig _ (6267/2048) (3233/524288) (by norm_num) hx13
  have hc13 : (-9971801591/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1992313541/2000000000) := cos_encl2 _ (6267/2048) (isub (-9971801591/10000000000) (-1992313541/2000000000) (imul_py (-2491694849/2500000000) (-99665899/100000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-1004439/2000000000) (1004439/2000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (150592463/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (875897257/10000000000) := sin_encl2 _ (6267/2048) (iadd (150592463/2000000000) (875897257/10000000000) (imul_nn (814422043/10000000000) (814437529/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-3841233/625000000) (3841233/625000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-1315271839/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1300821669/5000000000) := imul_px (-1315271839/5000000000) (-1300821669/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (196649709/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (231060153/10000000000) := imul_nn (196649709/10000000000) (231060153/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-6782710877/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-3168453299/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (31513382727/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (15982717943/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2107479/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4258639/16777216) := rpow_mid 14 (by norm_num) rp123 rp124 h1 h2
  have hx14 : (3294759/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3307993/1048576) := imul_nn (3294759/1048576) (3307993/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (403/128) (6617/1048576) (by norm_num) hx14
  have hc14 : (-10000197681/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1249891837/1250000000) := cos_encl2 _ (403/128) (isub (-10000197681/10000000000) (-1249891837/1250000000) (imul_py (-4999882871/5000000000) (-1999913327/2000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-431939/10000000000) (431939/10000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (-65775541/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-2671707/5000000000) := sin_encl2 _ (403/128) (iadd (-65775541/5000000000) (-2671707/5000000000) (imul_py (-6844793/1000000000) (-34223283/5000000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-3943947/625000000) (3943947/625000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-2538396827/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-314011669/1250000000) := imul_px (-2538396827/10000000000) (-314011669/1250000000) hp14 hc14 (by norm_num)
  have hi14 : (-1335689/400000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1342431/10000000000) := imul_px (-1335689/400000000) (-1342431/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-1165138463/1250000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-176979999/200000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (15739995251/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (6392818691/2000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4065457/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (513587/2097152) := rpow_mid 15 (by norm_num) rp125 rp126 h1 h2
  have hx15 : (1690289/524288) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1697103/524288) := imul_nn (1690289/524288) (1697103/524288) hT hL15 (by norm_num)
  have hd15 := dtrig _ (827/256) (3407/524288) (by norm_num) hx15
  have hc15 : (-622893691/625000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-995455301/1000000000) := cos_encl2 _ (827/256) (isub (-622893691/625000000) (-995455301/1000000000) (imul_py (-2490132797/2500000000) (-4980160439/5000000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-1441967/2500000000) (1441967/2500000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (-476159133/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-3291383/40000000) := sin_encl2 _ (827/256) (iadd (-476159133/5000000000) (-3291383/40000000) (imul_py (-887591379/10000000000) (-887572637/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_nx (-64726887/10000000000) (64726887/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-2383516/9765625) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-2412188483/10000000000) := imul_px (-2383516/9765625) (-2412188483/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-46644047/2000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-199392081/10000000000) := imul_px (-46644047/2000000000) (-199392081/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (-1470228511/1250000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-11261188433/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (31246770267/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (15882350687/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (982603/4194304) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (124163/524288) := rpow_mid 16 (by norm_num) rp127 rp128 h1 h2
  have hx16 : (865367/262144) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (868777/262144) := imul_nn (865367/262144) (868777/262144) hT hL16 (by norm_num)
  have hd16 := dtrig _ (3387/1024) (1705/262144) (by norm_num) hx16
  have hc16 : (-197464887/200000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-1970307631/2000000000) := cos_encl2 _ (3387/1024) (isub (-197464887/200000000) (-1970307631/2000000000) (imul_py (-2465623889/2500000000) (-9862286949/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_nx (-5374397/5000000000) (5374397/5000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-1716774889/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-397111857/2500000000) := sin_encl2 _ (3387/1024) (iadd (-1716774889/10000000000) (-397111857/2500000000) (imul_py (-1652628637/10000000000) (-20657421/125000000) pt42.2 hd16.1 (by norm_num)) (imul_nx (-16036563/2500000000) (16036563/2500000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-2338202741/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-2307927833/10000000000) := imul_px (-2338202741/10000000000) (-2307927833/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (-101642571/2500000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-372126867/10000000000) := imul_px (-101642571/2500000000) (-372126867/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (-14100030829/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-6784558133/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (30840199983/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (31392574507/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3807645/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3850025/16777216) := rpow_mid 17 (by norm_num) rp129 rp130 h1 h2
  have hx17 : (1768523/524288) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (1775541/524288) := imul_nn (1768523/524288) (1775541/524288) hT hL17 (by norm_num)
  have hd17 := dtrig _ (3461/1024) (3509/524288) (by norm_num) hx17
  have hc17 : (-9733227871/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-9701414253/10000000000) := cos_encl2 _ (3461/1024) (isub (-9733227871/10000000000) (-9701414253/10000000000) (imul_py (-1943485977/2000000000) (-9717212239/10000000000) pt45.1 hd17.1 (by norm_num)) (imul_nx (-7898993/5000000000) (7898993/5000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-606363029/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-2295323939/10000000000) := sin_encl2 _ (3461/1024) (iadd (-606363029/2500000000) (-2295323939/10000000000) (imul_py (-1180207231/5000000000) (-2360361593/10000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-32518827/5000000000) (32518827/5000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-89343001/400000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-2201768247/10000000000) := imul_px (-89343001/400000000) (-2201768247/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (-55659123/1000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-260465703/5000000000) := imul_px (-55659123/1000000000) (-260465703/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (-8166802927/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-15770884513/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (30283608753/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (30871643101/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (923853/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3737377/16777216) := rpow_mid 18 (by norm_num) rp131 rp132 h1 h2
  have hx18 : (3608515/1048576) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (3622973/1048576) := imul_nn (3608515/1048576) (3622973/1048576) hT hL18 (by norm_num)
  have hd18 := dtrig _ (3531/1024) (7229/1048576) (by norm_num) hx18
  have hc18 : (-1910862821/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-2378116391/2500000000) := cos_encl2 _ (3531/1024) (isub (-1910862821/2000000000) (-2378116391/2500000000) (imul_py (-4766751557/5000000000) (-1906655311/2000000000) pt48.1 hd18.1 (by norm_num)) (imul_nx (-20810991/10000000000) (20810991/10000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-771096681/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-738216229/2500000000) := sin_encl2 _ (3531/1024) (iadd (-771096681/2500000000) (-738216229/2500000000) (imul_py (-3018661689/10000000000) (-3018589951/10000000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-13145007/2000000000) (13145007/2000000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-1064183527/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-2095251047/10000000000) := imul_px (-1064183527/5000000000) (-2095251047/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (-687093497/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-650409009/10000000000) := imul_px (-687093497/10000000000) (-650409009/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (-4615493227/2500000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-446653389/250000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3699564407/1250000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (7555308523/2500000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3592295/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (56779/262144) := rpow_mid 19 (by norm_num) rp133 rp134 h1 h2
  have hx19 : (229751/65536) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (230665/65536) := imul_nn (229751/65536) (230665/65536) hT hL19 (by norm_num)
  have hd19 := dtrig _ (3597/1024) (457/65536) (by norm_num) hx19
  have hc19 : (-4672284243/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9293765741/10000000000) := cos_encl2 _ (3597/1024) (isub (-4672284243/5000000000) (-9293765741/10000000000) (imul_py (-1863856081/2000000000) (-4659526911/5000000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-25288081/10000000000) (25288081/10000000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-3691418337/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-3561358511/10000000000) := sin_encl2 _ (3597/1024) (iadd (-3691418337/10000000000) (-3561358511/10000000000) (imul_py (-362643251/1000000000) (-1813172169/5000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-64985827/10000000000) (64985827/10000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-2023983971/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1989957583/10000000000) := imul_px (-2023983971/10000000000) (-1989957583/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-799541633/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-95318633/1250000000) := imul_px (-799541633/10000000000) (-95318633/1250000000) hp19 hs19 (by norm_num)
  have hS19 : (-20485956879/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-19856093143/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (28796973623/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (7364671257/2500000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3497129/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1769149/8388608) := rpow_mid 20 (by norm_num) rp135 rp136 h1 h2
  have hx20 : (3739877/1048576) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (3754779/1048576) := imul_nn (3739877/1048576) (3754779/1048576) hT hL20 (by norm_num)
  have hd20 := dtrig _ (7319/2048) (7451/1048576) (by norm_num) hx20
  have hc20 : (-9110484939/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-1131341927/1250000000) := cos_encl2 _ (7319/2048) (isub (-9110484939/10000000000) (-1131341927/1250000000) (imul_py (-4540362403/5000000000) (-9080495549/10000000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-29760133/10000000000) (29760133/10000000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-850531311/2000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-1030874673/2500000000) := sin_encl2 _ (7319/2048) (iadd (-850531311/2000000000) (-1030874673/2500000000) (imul_py (-1047032623/2500000000) (-837604951/2000000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-64526063/10000000000) (64526063/10000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-960696061/5000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-235822717/1250000000) := imul_px (-960696061/5000000000) (-235822717/1250000000) hp20 hc20 (by norm_num)
  have hi20 : (-224220249/2500000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-214880807/2500000000) := imul_px (-224220249/2500000000) (-214880807/2500000000) hp20 hs20 (by norm_num)
  have hS20 : (-22407349001/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-21742674879/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (27900092627/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (142995809/50000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (852237/4194304) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3449737/16777216) := rpow_mid 21 (by norm_num) rp137 rp138 h1 h2
  have hx21 : (950145/262144) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (953983/262144) := imul_nn (950145/262144) (953983/262144) hT hL21 (by norm_num)
  have hd21 := dtrig _ (3719/1024) (1919/262144) (by norm_num) hx21
  have hc21 : (-4428325399/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4393739777/5000000000) := cos_encl2 _ (3719/1024) (isub (-4428325399/5000000000) (-4393739777/5000000000) (imul_py (-1102772921/1250000000) (-1102743373/1250000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-3446743/1000000000) (3446743/1000000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-37288963/78125000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4643697211/10000000000) := sin_encl2 _ (3719/1024) (iadd (-37288963/78125000) (-4643697211/10000000000) (imul_py (-4708405317/10000000000) (-2354139579/5000000000) pt57.2 hd21.1 (by norm_num)) (imul_nx (-64581947/10000000000) (64581947/10000000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-227638453/1250000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-357104073/2000000000) := imul_px (-227638453/1250000000) (-357104073/2000000000) hp21 hc21 (by norm_num)
  have hi21 : (-196284661/2000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-943548817/10000000000) := imul_px (-196284661/2000000000) (-943548817/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-193827653/80000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-5882048811/2500000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (13459334661/5000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (27655612983/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (1663471/8388608) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3367361/16777216) := rpow_mid 22 (by norm_num) rp139 rp140 h1 h2
  have hx22 : (3859009/1048576) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (3874239/1048576) := imul_nn (3859009/1048576) (3874239/1048576) hT hL22 (by norm_num)
  have hd22 := dtrig _ (59/16) (7615/1048576) (by norm_num) hx22
  have hc22 : (-8584270587/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-8508635121/10000000000) := cos_encl2 _ (59/16) (isub (-8584270587/10000000000) (-8508635121/10000000000) (imul_py (-8546565541/10000000000) (-8546340167/10000000000) pt60.1 hd22.1 (by norm_num)) (imul_nx (-18852523/5000000000) (18852523/5000000000) pt60.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-5254004861/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-51297337/100000000) := sin_encl2 _ (59/16) (iadd (-5254004861/10000000000) (-51297337/100000000) (imul_py (-5191937737/10000000000) (-648975103/1250000000) pt60.2 hd22.1 (by norm_num)) (imul_nx (-15516781/2500000000) (15516781/2500000000) pt60.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-215369001/1250000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-1687272521/10000000000) := imul_px (-215369001/1250000000) (-1687272521/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-263633297/2500000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-127154041/1250000000) := imul_px (-263633297/2500000000) (-127154041/1250000000) hp22 hs22 (by norm_num)
  have hS22 : (-25951408633/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-5043093553/2000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (12932068067/5000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (5327676131/2000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3250425/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1645243/8388608) := rpow_mid 23 (by norm_num) rp141 rp142 h1 h2
  have hx23 : (3914541/1048576) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (3930323/1048576) := imul_nn (3914541/1048576) (3930323/1048576) hT hL23 (by norm_num)
  have hd23 := dtrig _ (7661/2048) (7891/1048576) (by norm_num) hx23
  have hc23 : (-4150351601/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-4107796877/5000000000) := cos_encl2 _ (7661/2048) (isub (-4150351601/5000000000) (-4107796877/5000000000) (imul_py (-41291327/50000000) (-2064507889/2500000000) pt63.1 hd23.1 (by norm_num)) (imul_nx (-21218901/5000000000) (21218901/5000000000) pt63.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-1425347329/2500000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-5576935403/10000000000) := sin_encl2 _ (7661/2048) (iadd (-1425347329/2500000000) (-5576935403/10000000000) (imul_py (-5639242201/10000000000) (-2819541259/5000000000) pt63.2 hd23.1 (by norm_num)) (imul_nx (-12429423/2000000000) (12429423/2000000000) pt63.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-814001193/5000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-795846323/5000000000) := imul_px (-814001193/5000000000) (-795846323/5000000000) hp23 hc23 (by norm_num)
  have hi23 : (-223640701/2000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-1080477849/10000000000) := imul_px (-223640701/2000000000) (-1080477849/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (-27579411019/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-26807160411/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (24745932629/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (12778951403/5000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3178815/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (3218529/16777216) := rpow_mid 24 (by norm_num) rp143 rp144 h1 h2
  have hx24 : (3967675/1048576) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (3983685/1048576) := imul_nn (3967675/1048576) (3983685/1048576) hT hL24 (by norm_num)
  have hd24 := dtrig _ (7765/2048) (8005/1048576) (by norm_num) hx24
  have hc24 : (-2001892641/2500000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (-24734211/31250000) := cos_encl2 _ (7765/2048) (isub (-2001892641/2500000000) (-24734211/31250000) (imul_py (-7961375041/10000000000) (-7961143043/10000000000) pt66.1 hd24.1 (by norm_num)) (imul_nx (-46195523/10000000000) (46195523/10000000000) pt66.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24 : (-1222387193/2000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (-5990202763/10000000000) := sin_encl2 _ (7765/2048) (iadd (-1222387193/2000000000) (-5990202763/10000000000) (imul_py (-6051157531/10000000000) (-6050981197/10000000000) pt66.2 hd24.1 (by norm_num)) (imul_nx (-30389217/5000000000) (30389217/5000000000) pt66.1 hd24.2 (by norm_num)) (by norm_num))
  have hr24 : (-768083277/5000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (-299932407/2000000000) := imul_px (-768083277/5000000000) (-299932407/2000000000) hp24 hc24 (by norm_num)
  have hi24 : (-586254691/5000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (-1134976529/10000000000) := imul_px (-586254691/5000000000) (-1134976529/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (-29115577573/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (-14153411223/5000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (23573423247/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (24422926277/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (3111611/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (787747/4194304) := rpow_mid 25 (by norm_num) rp145 rp146 h1 h2
  have hx25 : (2009137/524288) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (2017231/524288) := imul_nn (2009137/524288) (2017231/524288) hT hL25 (by norm_num)
  have hd25 := dtrig _ (983/256) (4047/524288) (by norm_num) hx25
  have hc25 : (-7709301009/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (-1902456157/2500000000) := cos_encl2 _ (983/256) (isub (-7709301009/10000000000) (-1902456157/2500000000) (imul_py (-7659676917/10000000000) (-95743109/125000000) pt69.1 hd25.1 (by norm_num)) (imul_nx (-12406023/2500000000) (12406023/2500000000) pt69.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25 : (-6487916027/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (-1592368449/2500000000) := sin_encl2 _ (983/256) (iadd (-6487916027/10000000000) (-1592368449/2500000000) (imul_py (-257151627/400000000) (-1607149787/2500000000) pt69.2 hd25.1 (by norm_num)) (imul_nx (-7390669/1250000000) (7390669/1250000000) pt69.1 hd25.2 (by norm_num)) (by norm_num))
  have hr25 : (-1447910963/10000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (-705683649/5000000000) := imul_px (-1447910963/10000000000) (-705683649/5000000000) hp25 hc25 (by norm_num)
  have hi25 : (-24370367/200000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (-118132381/1000000000) := imul_px (-24370367/200000000) (-118132381/1000000000) hp25 hs25 (by norm_num)
  have hS25 : (-3820436067/1250000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (-1857386859/625000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (22354904897/10000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (23241602467/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (1524191/8388608) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (385929/2097152) := rpow_mid 26 (by norm_num) rp147 rp148 h1 h2
  have hx26 : (4067419/1048576) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (4083621/1048576) := imul_nn (4067419/1048576) (4083621/1048576) hT hL26 (by norm_num)
  have hd26 := dtrig _ (995/256) (8101/1048576) (by norm_num) hx26
  have hc26 : (-7402409403/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-3648709691/5000000000) := cos_encl2 _ (995/256) (isub (-7402409403/10000000000) (-3648709691/5000000000) (imul_py (-1837506017/2500000000) (-7349804717/10000000000) pt72.1 hd26.1 (by norm_num)) (imul_nx (-10477067/2000000000) (10477067/2000000000) pt72.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26 : (-6837429167/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (-420228651/625000000) := sin_encl2 _ (995/256) (iadd (-6837429167/10000000000) (-420228651/625000000) (imul_py (-6780644971/10000000000) (-1695110653/2500000000) pt72.2 hd26.1 (by norm_num)) (imul_nx (-14196049/2500000000) (14196049/2500000000) pt72.1 hd26.2 (by norm_num)) (by norm_num))
  have hr26 : (-34055763/250000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-1325924509/10000000000) := imul_px (-34055763/250000000) (-1325924509/10000000000) hp26 hc26 (by norm_num)
  have hi26 : (-125825987/1000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (-610836723/5000000000) := imul_px (-125825987/1000000000) (-610836723/5000000000) hp26 hs26 (by norm_num)
  have hS26 : (-1995357441/625000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (-31044114253/10000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (21096645027/10000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (22019929021/10000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (2988753/16777216) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (3027485/16777216) := rpow_mid 27 (by norm_num) rp149 rp150 h1 h2
  have hx27 : (4114325/1048576) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (4130923/1048576) := imul_nn (4114325/1048576) (4130923/1048576) hT hL27 (by norm_num)
  have hd27 := dtrig _ (2013/512) (8299/1048576) (by norm_num) hx27
  have hc27 : (-7094336271/10000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-3490834029/5000000000) := cos_encl2 _ (2013/512) (isub (-7094336271/10000000000) (-3490834029/5000000000) (imul_py (-3519056191/5000000000) (-7037891947/10000000000) pt75.1 hd27.1 (by norm_num)) (imul_nx (-56223889/10000000000) (56223889/10000000000) pt75.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27 : (-3579786903/5000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (-7047944421/10000000000) := sin_encl2 _ (2013/512) (iadd (-3579786903/5000000000) (-7047944421/10000000000) (imul_py (-7103870361/10000000000) (-3551823933/5000000000) pt75.2 hd27.1 (by norm_num)) (imul_nx (-11140689/2000000000) (11140689/2000000000) pt75.1 hd27.2 (by norm_num)) (by norm_num))
  have hr27 : (-1280188361/10000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-155467401/1250000000) := imul_px (-1280188361/10000000000) (-155467401/1250000000) hp27 hc27 (by norm_num)
  have hi27 : (-161495077/1250000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (-313886479/2500000000) := imul_px (-161495077/1250000000) (-313886479/2500000000) hp27 hs27 (by norm_num)
  have hS27 : (-33205907417/10000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (-32287853461/10000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (19804684411/10000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (4152876621/2000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (2932397/16777216) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (2970821/16777216) := rpow_mid 28 (by norm_num) rp151 rp152 h1 h2
  have hx28 : (2079939/524288) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (2088253/524288) := imul_nn (2079939/524288) (2088253/524288) hT hL28 (by norm_num)
  have hd28 := dtrig _ (8141/2048) (4157/524288) (by norm_num) hx28
  have hc28 : (-3390774169/5000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-6663943711/10000000000) := cos_encl2 _ (8141/2048) (isub (-3390774169/5000000000) (-6663943711/10000000000) (imul_py (-3361425843/5000000000) (-6722640363/10000000000) pt78.1 hd28.1 (by norm_num)) (imul_nx (-14674163/2500000000) (14674163/2500000000) pt78.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28 : (-372811361/500000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (-3674692789/5000000000) := sin_encl2 _ (8141/2048) (iadd (-372811361/500000000) (-3674692789/5000000000) (imul_py (-7402922749/10000000000) (-7402690049/10000000000) pt78.2 hd28.1 (by norm_num)) (imul_nx (-53304471/10000000000) (53304471/10000000000) pt78.1 hd28.2 (by norm_num)) (by norm_num))
  have hr28 : (-300210211/2500000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-582376973/5000000000) := imul_px (-300210211/2500000000) (-582376973/5000000000) hp28 hc28 (by norm_num)
  have hi28 : (-52812377/400000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (-1284558547/10000000000) := imul_px (-52812377/400000000) (-1284558547/10000000000) hp28 hs28 (by norm_num)
  have hS28 : (-34406748261/10000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (-33452607407/10000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (9242187493/5000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (9739912279/5000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (1439513/8388608) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (1458575/8388608) := rpow_mid 29 (by norm_num) rp153 rp154 h1 h2
  have hx29 : (131373/32768) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (131891/32768) := imul_nn (131373/32768) (131891/32768) hT hL29 (by norm_num)
  have hd29 := dtrig _ (8227/2048) (259/32768) (by norm_num) hx29
  have hc29 : (-1293368773/2000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-3172629651/5000000000) := cos_encl2 _ (8227/2048) (isub (-1293368773/2000000000) (-3172629651/5000000000) (imul_py (-6406151639/10000000000) (-800743941/1250000000) pt81.1 hd29.1 (by norm_num)) (imul_nx (-30346113/5000000000) (30346113/5000000000) pt81.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29 : (-966156951/1250000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (-7627746627/10000000000) := sin_encl2 _ (8227/2048) (iadd (-966156951/1250000000) (-7627746627/10000000000) (imul_py (-7678621047/10000000000) (-1919595297/2500000000) pt81.2 hd29.1 (by norm_num)) (imul_nx (-50634561/10000000000) (50634561/10000000000) pt81.1 hd29.2 (by norm_num)) (by norm_num))
  have hr29 : (-140553367/1250000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-43554703/400000000) := imul_px (-140553367/1250000000) (-43554703/400000000) hp29 hc29 (by norm_num)
  have hi29 : (-1343929649/10000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (-65447333/500000000) := imul_px (-1343929649/10000000000) (-65447333/500000000) hp29 hs29 (by norm_num)
  have hS29 : (-35531175197/10000000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (-17270737491/5000000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (17140445337/10000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (9085438949/5000000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (2828387/16777216) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (2866221/16777216) := rpow_mid 30 (by norm_num) rp155 rp156 h1 h2
  have hx30 : (4246261/1048576) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (4263179/1048576) := imul_nn (4246261/1048576) (4263179/1048576) hT hL30 (by norm_num)
  have hd30 := dtrig _ (4155/1024) (8459/1048576) (by norm_num) hx30
  have hc30 : (-769221239/1250000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-1205119379/2000000000) := cos_encl2 _ (4155/1024) (isub (-769221239/1250000000) (-1205119379/2000000000) (imul_py (-6089782483/10000000000) (-1522396081/2500000000) pt84.1 hd30.1 (by norm_num)) (imul_nx (-63987429/10000000000) (63987429/10000000000) pt84.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30 : (-3990498147/5000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-7882484047/10000000000) := sin_encl2 _ (4155/1024) (iadd (-3990498147/5000000000) (-7882484047/10000000000) (imul_py (-396593461/500000000) (-7931611121/10000000000) pt84.2 hd30.1 (by norm_num)) (imul_nx (-24563537/5000000000) (24563537/5000000000) pt84.1 hd30.2 (by norm_num)) (by norm_num))
  have hr30 : (-1051310573/10000000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-1015825267/10000000000) := imul_px (-1051310573/10000000000) (-1015825267/10000000000) hp30 hc30 (by norm_num)
  have hi30 : (-681737041/5000000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-83054287/625000000) := imul_px (-681737041/5000000000) (-83054287/625000000) hp30 hs30 (by norm_num)
  have hS30 : (-3658248577/1000000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-35557300249/10000000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (3155394251/2000000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (8421004653/5000000000) := SI_step 29 hI29 hi30 (by norm_num)
  have e1 := imul_nx (16945275899/10000000000) (1757674121/1000000000) hM hS30 (by norm_num)
  have e2 := imul_nn (46961141/25000000) (20131464249/10000000000) hT hI30 (by norm_num)
  have e3 := icmul (-3153931719/1000000000) (-3047475801/1000000000) (((30:ℕ)):ℝ) (by positivity) hr30 (by norm_num)
  have hPR : (4190415109/10000000000) ≤ PRe 30 σ t ∧ PRe 30 σ t ≤ (7233447449/10000000000) := iadd (4190415109/10000000000) (7233447449/10000000000) (iadd (35729732299/10000000000) (37708205459/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-21863751261/5000000000) (-2645963163/625000000) hT hS30 (by norm_num)
  have f2 := imul_py (-8092059159/10000000000) (-7518712863/10000000000) hM hI30 (by norm_num)
  have f3 := icmul (-2045211123/500000000) (-249162861/62500000) (((30:ℕ)):ℝ) (by positivity) hi30 (by norm_num)
  have hPI : (3657268101/10000000000) ≤ PIm 30 σ t ∧ PIm 30 σ t ≤ (6660871011/10000000000) := isub (3657268101/10000000000) (6660871011/10000000000) (isub (-36208789659/10000000000) (-34243351449/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (4190415109/10000000000)^2 ≤ PRe 30 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3657268101/10000000000)^2 ≤ PIm 30 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 30 σ t (133/256) (67/128) (153/128) (2866221/16777216) (4190415109/10000000000) (3657268101/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp30.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx2 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (133/256)) (h3 : (153/128) ≤ t) (h4 : t ≤ (6/5)) : ZC σ t := by
  refine ⟨35, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (153/128) ≤ t ∧ t ≤ (6/5) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-123/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11703757/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (868619/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (872181/1048576) := imul_nn (868619/1048576) (872181/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (425/512) (1781/1048576) (by norm_num) hx2
  have hc2 : (6735636721/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (845089461/1250000000) := cos_encl2 _ (425/512) (isub (6735636721/10000000000) (845089461/1250000000) (imul_nn (6748171337/10000000000) (421761317/625000000) pt157.1 hd2.1 (by norm_num)) (imul_px (-1566827/1250000000) (1566827/1250000000) pt157.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1473673709/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (7391302681/10000000000) := sin_encl2 _ (425/512) (iadd (1473673709/2000000000) (7391302681/10000000000) (imul_nn (737983029/1000000000) (922480117/1250000000) pt157.2 hd2.1 (by norm_num)) (imul_px (-2292349/2000000000) (2292349/2000000000) pt157.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4698768581/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (472905309/1000000000) := imul_nn (4698768581/10000000000) (472905309/1000000000) hp2 hc2 (by norm_num)
  have hi2 : (1285040303/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (646267799/1250000000) := imul_nn (1285040303/2500000000) (646267799/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (14698768581/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1472905309/1000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1285040303/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (646267799/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9480699/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (688487/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (691353/524288) := imul_nn (688487/524288) (691353/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2695/2048) (1433/524288) (by norm_num) hx3
  have hc3 : (2494818257/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (636931573/2500000000) := cos_encl2 _ (2695/2048) (isub (2494818257/10000000000) (636931573/2500000000) (imul_nn (504253513/2000000000) (315159623/1250000000) pt158.1 hd3.1 (by norm_num)) (imul_px (-6612327/2500000000) (6612327/2500000000) pt158.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4835006171/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4841915477/5000000000) := sin_encl2 _ (2695/2048) (iadd (4835006171/5000000000) (4841915477/5000000000) (imul_nn (4838451787/5000000000) (4838469861/5000000000) pt158.2 hd3.1 (by norm_num)) (imul_px (-215351/312500000) (215351/312500000) pt158.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1409806069/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (180737077/1250000000) := imul_nn (1409806069/10000000000) (180737077/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (1092892603/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5495809519/10000000000) := imul_nn (1092892603/2000000000) (5495809519/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (322171493/200000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8087474853/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (10604624227/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10665951911/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (4082261/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (868619/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (872181/524288) := imul_nn (868619/524288) (872181/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (425/256) (1781/524288) (by norm_num) hx4
  have hc4 : (-231561197/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-429285477/5000000000) := cos_encl2 _ (425/256) (isub (-231561197/2500000000) (-429285477/5000000000) (imul_py (-446205223/5000000000) (-55775331/625000000) pt159.1 hd4.1 (by norm_num)) (imul_px (-16917171/5000000000) (16917171/5000000000) pt159.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (1991402321/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (996313209/1000000000) := sin_encl2 _ (425/256) (iadd (1991402321/2000000000) (996313209/1000000000) (imul_nn (9960043113/10000000000) (4980050291/5000000000) pt159.2 hd4.1 (by norm_num)) (imul_nx (-757877/2500000000) (757877/2500000000) pt159.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-453198779/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-417817917/10000000000) := imul_px (-453198779/10000000000) (-417817917/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (969102863/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (974964577/2000000000) := imul_nn (969102863/2000000000) (974964577/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (15655375871/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (15757131789/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (7725069271/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3885193699/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7270813/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1008615/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1012761/524288) := imul_nn (1008615/524288) (1012761/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (987/512) (2073/524288) (by norm_num) hx5
  have hc5 : (-3531116371/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-27655957/80000000) := cos_encl2 _ (987/512) (isub (-3531116371/10000000000) (-27655957/80000000) (imul_py (-698813831/2000000000) (-3494041841/10000000000) pt160.1 hd5.1 (by norm_num)) (imul_px (-2315451/625000000) (2315451/625000000) pt160.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4677911127/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9383526133/10000000000) := sin_encl2 _ (987/512) (iadd (4677911127/5000000000) (9383526133/10000000000) (imul_nn (2342409393/2500000000) (1873942163/2000000000) pt160.2 hd5.1 (by norm_num)) (imul_nx (-6907659/5000000000) (6907659/5000000000) pt160.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-769973511/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-149817237/1000000000) := imul_px (-769973511/5000000000) (-149817237/1000000000) hp5 hc5 (by norm_num)
  have hi5 : (1013643057/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2046113977/5000000000) := imul_nn (1013643057/2500000000) (2046113977/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (14115428849/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (14258959419/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1950471077/1000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (78532011/40000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6613721/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (561437/262144) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (563683/262144) := imul_nn (561437/262144) (563683/262144) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4395/2048) (1123/262144) (by norm_num) hx6
  have hc6 : (-219038791/400000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2702014381/5000000000) := cos_encl2 _ (4395/2048) (isub (-219038791/400000000) (-2702014381/5000000000) (imul_py (-1360006057/2500000000) (-5439974309/10000000000) pt161.1 hd6.1 (by norm_num)) (imul_px (-35945547/10000000000) (35945547/10000000000) pt161.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (130741483/156250000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (8414141003/10000000000) := sin_encl2 _ (4395/2048) (iadd (130741483/156250000) (8414141003/10000000000) (imul_nn (419537973/500000000) (1678167291/2000000000) pt161.2 hd6.1 (by norm_num)) (imul_nx (-5826137/2500000000) (5826137/2500000000) pt161.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-271729629/1250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1065157011/5000000000) := imul_px (-271729629/1250000000) (-1065157011/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (3298521773/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3340225029/10000000000) := imul_nn (3298521773/10000000000) (3340225029/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (11941591817/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (12128645397/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (22803232543/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22973227779/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1526177/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (2438957/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2448595/1048576) := imul_nn (2438957/1048576) (2448595/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4773/2048) (4819/1048576) (by norm_num) hx7
  have hc7 : (-69208667/100000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-6854156009/10000000000) := cos_encl2 _ (4773/2048) (isub (-69208667/100000000) (-6854156009/10000000000) (imul_py (-6887547723/10000000000) (-3443737493/5000000000) pt162.1 hd7.1 (by norm_num)) (imul_px (-33318977/10000000000) (33318977/10000000000) pt162.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (7218213831/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (7281597381/10000000000) := sin_encl2 _ (4773/2048) (iadd (7218213831/10000000000) (7281597381/10000000000) (imul_nn (1812466831/2500000000) (453121493/625000000) pt162.2 hd7.1 (by norm_num)) (imul_nx (-31653493/10000000000) (31653493/10000000000) pt162.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-2537505561/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1247007281/5000000000) := imul_px (-2537505561/10000000000) (-1247007281/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (26264839/100000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (266976589/1000000000) := imul_nn (26264839/100000000) (266976589/1000000000) hp7 hs7 (by norm_num)
  have hS7 : (587755391/625000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1926926167/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (25429716443/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (25642993669/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5695557/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5742015/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (2605857/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2616543/1048576) := imul_nn (2605857/1048576) (2616543/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (1275/512) (5343/1048576) (by norm_num) hx8
  have hc8 : (-7983502761/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7921615053/10000000000) := cos_encl2 _ (1275/512) (isub (-7983502761/10000000000) (-7921615053/10000000000) (imul_py (-248519079/312500000) (-3976253643/5000000000) pt163.1 hd8.1 (by norm_num)) (imul_px (-30892233/10000000000) (30892233/10000000000) pt163.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3011035209/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (6103193891/10000000000) := sin_encl2 _ (1275/512) (iadd (3011035209/5000000000) (6103193891/10000000000) (imul_nn (6062592801/10000000000) (1515667877/2500000000) pt163.2 hd8.1 (by norm_num)) (imul_nx (-40522383/10000000000) (40522383/10000000000) pt163.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2732359923/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1344621481/5000000000) := imul_px (-2732359923/10000000000) (-1344621481/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (511095603/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (83552911/400000000) := imul_nn (511095603/2500000000) (83552911/400000000) hp8 hs8 (by norm_num)
  have hS8 : (6671726333/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (6945387873/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (5494819771/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (6932954111/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1339371/4194304) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2701835/8388608) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (2753587/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2764749/1048576) := imul_nn (2753587/1048576) (2764749/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5389/2048) (5581/1048576) (by norm_num) hx9
  have hc9 : (-1750448639/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8700130791/10000000000) := cos_encl2 _ (5389/2048) (isub (-1750448639/2000000000) (-8700130791/10000000000) (imul_py (-4363124397/5000000000) (-1090765649/1250000000) pt164.1 hd9.1 (by norm_num)) (imul_px (-25994401/10000000000) (25994401/10000000000) pt164.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (2418698133/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (4930355603/10000000000) := sin_encl2 _ (5389/2048) (iadd (2418698133/5000000000) (4930355603/10000000000) (imul_nn (976768269/2000000000) (1220977631/2500000000) pt164.2 hd9.1 (by norm_num)) (imul_nx (-46445079/10000000000) (46445079/10000000000) pt164.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2818956017/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1389110431/5000000000) := imul_px (-2818956017/10000000000) (-1389110431/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (1544730251/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (79399391/500000000) := imul_nn (1544730251/10000000000) (79399391/500000000) hp9 hs9 (by norm_num)
  have hS9 : (963192579/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (4167167011/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (14509414553/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (3664975533/1250000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5072107/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5117939/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (721501/262144) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (724387/262144) := imul_nn (721501/262144) (724387/262144) hT hL10 (by norm_num)
  have hd10 := dtrig _ (353/128) (1443/262144) (by norm_num) hx10
  have hc10 : (-9293169487/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-9251807379/10000000000) := cos_encl2 _ (353/128) (isub (-9293169487/10000000000) (-9251807379/10000000000) (imul_py (-370902347/400000000) (-9272418191/10000000000) pt165.1 hd10.1 (by norm_num)) (imul_px (-5152703/2500000000) (5152703/2500000000) pt165.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (3693184527/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1897662431/5000000000) := sin_encl2 _ (353/128) (iadd (3693184527/10000000000) (1897662431/5000000000) (imul_nn (374422633/1000000000) (3744283059/10000000000) pt165.2 hd10.1 (by norm_num)) (imul_nx (-51041803/10000000000) (51041803/10000000000) pt165.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-1417454319/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-699254229/2500000000) := imul_px (-1417454319/5000000000) (-699254229/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (1116527741/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1157774993/10000000000) := imul_nn (1116527741/10000000000) (1157774993/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (508930839/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (274030019/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (30135356847/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (30477579257/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2413535/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2436251/8388608) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (375683/131072) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (377213/131072) := imul_nn (375683/131072) (377213/131072) hT hL11 (by norm_num)
  have hd11 := dtrig _ (2941/1024) (765/131072) (by norm_num) hx11
  have hc11 : (-4827261403/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-9623276881/10000000000) := cos_encl2 _ (2941/1024) (isub (-4827261403/5000000000) (-9623276881/10000000000) (imul_py (-9638981931/10000000000) (-2409704439/2500000000) pt166.1 hd11.1 (by norm_num)) (imul_px (-124327/80000000) (124327/80000000) pt166.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (2606407381/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2718968317/10000000000) := sin_encl2 _ (2941/1024) (iadd (2606407381/10000000000) (2718968317/10000000000) (imul_nn (665666293/2500000000) (1331355263/5000000000) pt166.2 hd11.1 (by norm_num)) (imul_nx (-56257791/10000000000) (56257791/10000000000) pt166.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2803902727/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-553753747/2000000000) := imul_px (-2803902727/10000000000) (-553753747/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (149980913/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (394826489/5000000000) := imul_nn (149980913/2000000000) (394826489/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (-1786041049/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (-17482733/125000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (7721315353/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (6253446447/2000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (576715/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4658727/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (1557261/524288) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1563379/524288) := imul_nn (1557261/524288) (1563379/524288) hT hL12 (by norm_num)
  have hd12 := dtrig _ (6095/2048) (3059/524288) (by norm_num) hx12
  have hc12 : (-9872943957/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-985354953/1000000000) := cos_encl2 _ (6095/2048) (isub (-9872943957/10000000000) (-985354953/1000000000) (imul_py (-9863330687/10000000000) (-24657907/25000000) pt167.1 hd12.1 (by norm_num)) (imul_px (-961327/1000000000) (961327/1000000000) pt167.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (1590060593/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1705185413/10000000000) := sin_encl2 _ (6095/2048) (iadd (1590060593/10000000000) (1705185413/10000000000) (imul_nn (82380449/500000000) (823818513/5000000000) pt167.2 hd12.1 (by norm_num)) (imul_nx (-57548387/10000000000) (57548387/10000000000) pt167.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2741536533/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2709717663/10000000000) := imul_px (-2741536533/10000000000) (-2709717663/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (218632649/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (473498901/10000000000) := imul_nn (218632649/5000000000) (473498901/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-2263788791/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-4108336303/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3132252671/1000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (123987231/39062500) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4425795/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2235183/8388608) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (1607265/524288) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1613727/524288) := imul_nn (1607265/524288) (1613727/524288) hT hL13 (by norm_num)
  have hd13 := dtrig _ (6291/2048) (3231/524288) (by norm_num) hx13
  have hc13 : (-1995987597/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1994230121/2000000000) := cos_encl2 _ (6291/2048) (isub (-1995987597/2000000000) (-1994230121/2000000000) (imul_py (-997563901/1000000000) (-498772479/500000000) pt168.1 hd13.1 (by norm_num)) (imul_px (-171959/400000000) (171959/400000000) pt168.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (39756033/625000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (75906239/1000000000) := sin_encl2 _ (6291/2048) (iadd (39756033/625000000) (75906239/1000000000) (imul_nn (139514567/2000000000) (697586083/10000000000) pt168.2 hd13.1 (by norm_num)) (imul_nx (-61476307/10000000000) (61476307/10000000000) pt168.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2659200159/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2630368977/10000000000) := imul_px (-2659200159/10000000000) (-2630368977/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (20975119/1250000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (202255649/10000000000) := imul_nn (20975119/1250000000) (202255649/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-7186777741/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-10529227/15625000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (15745163831/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (6388597357/2000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2129317/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (268923/1048576) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14 : (3307649/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3320703/1048576) := imul_nn (3307649/1048576) (3320703/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (6473/2048) (6527/1048576) (by norm_num) hx14
  have hc14 : (-9999371023/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-199936113/200000000) := cos_encl2 _ (6473/2048) (isub (-9999371023/10000000000) (-199936113/200000000) (imul_py (-1999637037/2000000000) (-156218617/156250000) pt169.1 hd14.1 (by norm_num)) (imul_nx (-592919/5000000000) (592919/5000000000) pt169.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (-252742279/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-128268533/10000000000) := sin_encl2 _ (6473/2048) (iadd (-252742279/10000000000) (-128268533/10000000000) (imul_py (-47626813/2500000000) (-4762589/250000000) pt169.2 hd14.1 (by norm_num)) (imul_nx (-62235027/10000000000) (62235027/10000000000) pt169.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-160280517/625000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-79297901/312500000) := imul_px (-160280517/625000000) (-79297901/312500000) hp14 hc14 (by norm_num)
  have hi14 : (-64819539/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-32558961/10000000000) := imul_px (-64819539/10000000000) (-32558961/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-9751266013/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-289882441/312500000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (31425508123/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (1994401739/625000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4108691/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2076195/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15 : (848473/262144) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (851879/262144) := imul_nn (848473/262144) (851879/262144) hT hL15 (by norm_num)
  have hd15 := dtrig _ (3321/1024) (1703/262144) (by norm_num) hx15
  have hc15 : (-9955047753/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-9941663471/10000000000) := cos_encl2 _ (3321/1024) (isub (-9955047753/10000000000) (-9941663471/10000000000) (imul_py (-4974230289/5000000000) (-4974125323/5000000000) pt170.1 hd15.1 (by norm_num)) (imul_nx (-263487/400000000) (263487/400000000) pt170.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (-215719597/2000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-949317641/10000000000) := sin_encl2 _ (3321/1024) (iadd (-215719597/2000000000) (-949317641/10000000000) (imul_py (-7921629/78125000) (-506973557/5000000000) pt170.2 hd15.1 (by norm_num)) (imul_nx (-64629473/10000000000) (64629473/10000000000) pt170.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-2463891551/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-243468423/1000000000) := imul_px (-2463891551/10000000000) (-243468423/1000000000) hp15 hc15 (by norm_num)
  have hi15 : (-266954869/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-116242553/5000000000) := imul_px (-266954869/10000000000) (-116242553/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (-3053789391/2500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-5855461171/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (15579276627/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (15838971359/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3973211/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16 : (434387/131072) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (436141/131072) := imul_nn (434387/131072) (436141/131072) hT hL16 (by norm_num)
  have hd16 := dtrig _ (6801/2048) (877/131072) (by norm_num) hx16
  have hc16 : (-9851778229/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-4913852283/5000000000) := cos_encl2 _ (6801/2048) (isub (-9851778229/10000000000) (-4913852283/5000000000) (imul_py (-9839851529/10000000000) (-4919815633/5000000000) pt171.1 hd16.1 (by norm_num)) (imul_nx (-119267/100000000) (119267/100000000) pt171.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-462085657/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-858313123/5000000000) := sin_encl2 _ (6801/2048) (iadd (-462085657/2500000000) (-858313123/5000000000) (imul_py (-445626097/2500000000) (-891232243/5000000000) pt171.2 hd16.1 (by norm_num)) (imul_nx (-411489/62500000) (411489/62500000) pt171.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-2358525391/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-1163707491/5000000000) := imul_px (-2358525391/10000000000) (-1163707491/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (-221247521/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-406534569/10000000000) := imul_px (-221247521/5000000000) (-406534569/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (-2914736591/2000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-3509584331/2500000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (7679014553/2500000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (31271408149/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (962505/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1946435/8388608) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17 : (221923/65536) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (222813/65536) := imul_nn (221923/65536) (222813/65536) hT hL17 (by norm_num)
  have hd17 := dtrig _ (6949/2048) (445/65536) (by norm_num) hx17
  have hc17 : (-9702363643/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-9668348223/10000000000) := cos_encl2 _ (6949/2048) (isub (-9702363643/10000000000) (-9668348223/10000000000) (imul_py (-4842733787/5000000000) (-2421311073/2500000000) pt172.1 hd17.1 (by norm_num)) (imul_nx (-16896069/10000000000) (16896069/10000000000) pt172.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-31926027/125000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-2422493023/10000000000) := sin_encl2 _ (6949/2048) (iadd (-31926027/125000000) (-2422493023/10000000000) (imul_py (-1244158137/5000000000) (-2488258909/10000000000) pt172.2 hd17.1 (by norm_num)) (imul_nx (-32882943/5000000000) (32882943/5000000000) pt172.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-2251269839/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-2218683601/10000000000) := imul_px (-2251269839/10000000000) (-2218683601/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (-592631687/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-17372233/312500000) := imul_px (-592631687/10000000000) (-17372233/312500000) hp17 hs17 (by norm_num)
  have hS17 : (-8412476397/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-650280837/400000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1204937061/400000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (30715496693/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (934343/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3779813/16777216) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18 : (1811361/524288) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1818719/524288) := imul_nn (1811361/524288) (1818719/524288) hT hL18 (by norm_num)
  have hd18 := dtrig _ (3545/1024) (3679/524288) (by norm_num) hx18
  have hc18 : (-594589851/625000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9469013997/10000000000) := cos_encl2 _ (3545/1024) (isub (-594589851/625000000) (-9469013997/10000000000) (imul_py (-4745671323/5000000000) (-9491108967/10000000000) pt173.1 hd18.1 (by norm_num)) (imul_nx (-2209497/1000000000) (2209497/1000000000) pt173.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-321531841/1000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-3082036809/10000000000) := sin_encl2 _ (3545/1024) (iadd (-321531841/1000000000) (-3082036809/10000000000) (imul_py (-3148716371/10000000000) (-24598741/78125000) pt173.2 hd18.1 (by norm_num)) (imul_nx (-66602039/10000000000) (66602039/10000000000) pt173.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-2143324327/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-42187247/200000000) := imul_px (-2143324327/10000000000) (-42187247/200000000) hp18 hc18 (by norm_num)
  have hi18 : (-181098317/2500000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-686569099/10000000000) := imul_px (-181098317/2500000000) (-686569099/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (-18968277121/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-734655331/400000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (29399033257/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (15014463797/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3633851/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3675893/16777216) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19 : (1845183/524288) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (1852481/524288) := imul_nn (1845183/524288) (1852481/524288) hT hL19 (by norm_num)
  have hd19 := dtrig _ (3611/1024) (3649/524288) (by norm_num) hx19
  have hc19 : (-1161869363/1250000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9242482301/10000000000) := cos_encl2 _ (3611/1024) (isub (-1161869363/1250000000) (-9242482301/10000000000) (imul_py (-185376617/200000000) (-1853721271/2000000000) pt174.1 hd19.1 (by norm_num)) (imul_nx (-13062027/5000000000) (13062027/5000000000) pt174.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-3818011933/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-3688900467/10000000000) := sin_encl2 _ (3611/1024) (iadd (-3818011933/10000000000) (-3688900467/10000000000) (imul_py (-469187707/1250000000) (-469176343/1250000000) pt174.2 hd19.1 (by norm_num)) (imul_nx (-64510277/10000000000) (64510277/10000000000) pt174.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-127282961/625000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-200186989/1000000000) := imul_px (-127282961/625000000) (-200186989/1000000000) hp19 hc19 (by norm_num)
  have hi19 : (-836527547/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-99874397/1250000000) := imul_px (-836527547/10000000000) (-99874397/1250000000) hp19 hs19 (by norm_num)
  have hS19 : (-21004804497/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-4073650633/2000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (2856250571/1000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (14614966209/5000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3538293/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3579947/16777216) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20 : (1877389/524288) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (1884787/524288) := imul_nn (1877389/524288) (1884787/524288) hT hL20 (by norm_num)
  have hd20 := dtrig _ (1837/512) (3699/524288) (by norm_num) hx20
  have hc20 : (-1810192897/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-561864667/625000000) := cos_encl2 _ (1837/512) (isub (-1810192897/2000000000) (-561864667/625000000) (imul_py (-9020511833/10000000000) (-2255071831/2500000000) pt175.1 hd20.1 (by norm_num)) (imul_nx (-7613163/2500000000) (7613163/2500000000) pt175.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-547491633/1250000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2126270557/5000000000) := sin_encl2 _ (1837/512) (iadd (-547491633/1250000000) (-2126270557/5000000000) (imul_py (-4316290803/10000000000) (-34529467/80000000) pt175.2 hd20.1 (by norm_num)) (imul_nx (-63642261/10000000000) (63642261/10000000000) pt175.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-19313081/100000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1895944421/10000000000) := imul_px (-19313081/100000000) (-1895944421/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-934596553/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-896855381/10000000000) := imul_px (-934596553/10000000000) (-896855381/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-22936112597/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-11132098793/5000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (27627909157/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (28333077037/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (862433/4194304) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (54547/262144) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21 : (3815931/1048576) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (3831301/1048576) := imul_nn (3815931/1048576) (3831301/1048576) hT hL21 (by norm_num)
  have hd21 := dtrig _ (1867/512) (7685/1048576) (by norm_num) hx21
  have hc21 : (-8787719793/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-2179145563/2500000000) := cos_encl2 _ (1867/512) (isub (-8787719793/10000000000) (-2179145563/2500000000) (imul_py (-8752268553/10000000000) (-2188008373/2500000000) pt176.1 hd21.1 (by norm_num)) (imul_nx (-886281/250000000) (886281/250000000) pt176.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-4901272013/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4772851573/10000000000) := sin_encl2 _ (1867/512) (iadd (-4901272013/10000000000) (-4772851573/10000000000) (imul_py (-4837126749/10000000000) (-4836996837/10000000000) pt176.2 hd21.1 (by norm_num)) (imul_nx (-4009079/625000000) (4009079/625000000) pt176.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-1828551299/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-896152041/5000000000) := imul_px (-1828551299/10000000000) (-896152041/5000000000) hp21 hc21 (by norm_num)
  have hi21 : (-1019858111/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-981393981/10000000000) := imul_px (-1019858111/10000000000) (-981393981/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-3095582987/1250000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-6014125417/2500000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (13304025523/5000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (1709480191/625000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (841839/4194304) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (1704133/8388608) := rpow_mid 22 (by norm_num) rp61 rp62 h1 h2
  have hx22 : (1937119/524288) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (1944865/524288) := imul_nn (1937119/524288) (1944865/524288) hT hL22 (by norm_num)
  have hd22 := dtrig _ (3791/1024) (3873/524288) (by norm_num) hx22
  have hc22 : (-2127217979/2500000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-8430092099/10000000000) := cos_encl2 _ (3791/1024) (isub (-2127217979/2500000000) (-8430092099/10000000000) (imul_py (-1693919511/2000000000) (-423468323/500000000) pt177.1 hd22.1 (by norm_num)) (imul_nx (-39274361/10000000000) (39274361/10000000000) pt177.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-107582727/200000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-5253858719/10000000000) := sin_encl2 _ (3791/1024) (iadd (-107582727/200000000) (-5253858719/10000000000) (imul_py (-5316570067/10000000000) (-2658212501/5000000000) pt177.2 hd22.1 (by norm_num)) (imul_nx (-62566283/10000000000) (62566283/10000000000) pt177.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-1728564433/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-67680171/400000000) := imul_px (-1728564433/10000000000) (-67680171/400000000) hp22 hc22 (by norm_num)
  have hi22 : (-273190849/2500000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1054502289/10000000000) := imul_px (-273190849/2500000000) (-1054502289/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-26493228329/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-25748505943/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (510305753/200000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (26297180767/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3290481/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (832759/4194304) := rpow_mid 23 (by norm_num) rp64 rp65 h1 h2
  have hx23 : (3929953/1048576) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (3945631/1048576) := imul_nn (3929953/1048576) (3945631/1048576) hT hL23 (by norm_num)
  have hd23 := dtrig _ (7691/2048) (7839/1048576) (by norm_num) hx23
  have hc23 : (-8217834217/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-4065744939/5000000000) := cos_encl2 _ (7691/2048) (isub (-8217834217/10000000000) (-4065744939/5000000000) (imul_py (-8174776267/10000000000) (-2043636957/2500000000) pt178.1 hd23.1 (by norm_num)) (imul_nx (-861159/200000000) (861159/200000000) pt178.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-5820716971/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-569832917/1000000000) := sin_encl2 _ (7691/2048) (iadd (-5820716971/10000000000) (-569832917/1000000000) (imul_py (-1151920709/2000000000) (-1439860649/2500000000) pt178.2 hd23.1 (by norm_num)) (imul_nx (-30556713/5000000000) (30556713/5000000000) pt178.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-1631611683/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-1594812449/10000000000) := imul_px (-1631611683/10000000000) (-1594812449/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-577837759/5000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-8940813/80000000) := imul_px (-577837759/5000000000) (-8940813/80000000) hp23 hs23 (by norm_num)
  have hS23 : (-7031210003/2500000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-3417914799/1250000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (6089903033/2500000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (12589789571/5000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (804631/4194304) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (3258733/16777216) := rpow_mid 24 (by norm_num) rp67 rp68 h1 h2
  have hx24 : (1991581/524288) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (1999459/524288) := imul_nn (1991581/524288) (1999459/524288) hT hL24 (by norm_num)
  have hd24 := dtrig _ (7795/2048) (3939/524288) (by norm_num) hx24
  have hc24 : (-7918217963/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (-782532799/1000000000) := cos_encl2 _ (7795/2048) (isub (-7918217963/10000000000) (-782532799/1000000000) (imul_py (-7871884061/10000000000) (-1967915473/2500000000) pt179.1 hd24.1 (by norm_num)) (imul_nx (-23166951/5000000000) (23166951/5000000000) pt179.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24 : (-778283461/1250000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (-1526952493/2500000000) := sin_encl2 _ (7795/2048) (iadd (-778283461/1250000000) (-1526952493/2500000000) (imul_py (-3083562929/5000000000) (-3083475901/5000000000) pt179.2 hd24.1 (by norm_num)) (imul_nx (-5914183/1000000000) (5914183/1000000000) pt179.1 hd24.2 (by norm_num)) (by norm_num))
  have hr24 : (-1537999999/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (-1501202937/10000000000) := imul_px (-1537999999/10000000000) (-1501202937/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (-1209362983/10000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (-1171716033/10000000000) := imul_px (-1209362983/10000000000) (-1171716033/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (-29662840011/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (-28844521329/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (23150249149/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (24007863109/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (3150983/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (1595429/8388608) := rpow_mid 25 (by norm_num) rp70 rp71 h1 h2
  have hx25 : (1008549/262144) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (1012571/262144) := imul_nn (1008549/262144) (1012571/262144) hT hL25 (by norm_num)
  have hd25 := dtrig _ (7895/2048) (2011/262144) (by norm_num) hx25
  have hc25 : (-1522338731/2000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (-938883571/1250000000) := cos_encl2 _ (7895/2048) (isub (-1522338731/2000000000) (-938883571/1250000000) (imul_py (-189037309/250000000) (-7561269863/10000000000) pt180.1 hd25.1 (by norm_num)) (imul_nx (-10040259/2000000000) (10040259/2000000000) pt180.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25 : (-412624941/625000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (-3242896347/5000000000) := sin_encl2 _ (7895/2048) (iadd (-412624941/625000000) (-3242896347/5000000000) (imul_py (-3271996077/5000000000) (-1635949899/2500000000) pt180.2 hd25.1 (by norm_num)) (imul_nx (-29003451/5000000000) (29003451/5000000000) pt180.1 hd25.2 (by norm_num)) (by norm_num))
  have hr25 : (-723833847/5000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (-1410677991/10000000000) := imul_px (-723833847/5000000000) (-1410677991/10000000000) hp25 hc25 (by norm_num)
  have hi25 : (-1255633921/10000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (-9744941/80000000) := imul_px (-1255633921/10000000000) (-9744941/80000000) hp25 hs25 (by norm_num)
  have hS25 : (-6222101541/2000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (-756379983/250000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (5473653807/2500000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (5697436371/2500000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (3087427/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (48859/262144) := rpow_mid 26 (by norm_num) rp73 rp74 h1 h2
  have hx26 : (4083149/1048576) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (4099635/1048576) := imul_nn (4083149/1048576) (4099635/1048576) hT hL26 (by norm_num)
  have hd26 := dtrig _ (7991/2048) (8243/1048576) (by norm_num) hx26
  have hc26 : (-7300721303/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-3596076661/5000000000) := cos_encl2 _ (7991/2048) (isub (-7300721303/10000000000) (-3596076661/5000000000) (imul_py (-1811637317/2500000000) (-7246325357/10000000000) pt181.1 hd26.1 (by norm_num)) (imul_nx (-10834407/2000000000) (10834407/2000000000) pt181.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26 : (-6948085313/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (-1366788029/2000000000) := sin_encl2 _ (7991/2048) (iadd (-6948085313/10000000000) (-1366788029/2000000000) (imul_py (-6891119193/10000000000) (-1378181253/2000000000) pt181.2 hd26.1 (by norm_num)) (imul_nx (-1424153/250000000) (1424153/250000000) pt181.1 hd26.2 (by norm_num)) (by norm_num))
  have hr26 : (-1360725183/10000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-66176797/500000000) := imul_px (-1360725183/10000000000) (-66176797/500000000) hp26 hc26 (by norm_num)
  have hi26 : (-647500039/5000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (-314403941/2500000000) := imul_px (-647500039/5000000000) (-314403941/2500000000) hp26 hs26 (by norm_num)
  have hS26 : (-4058904111/1250000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (-1578936763/500000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (411992303/200000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (538303243/250000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (378435/2097152) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (1533357/8388608) := rpow_mid 27 (by norm_num) rp76 rp77 h1 h2
  have hx27 : (4130893/1048576) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (4147123/1048576) := imul_nn (4130893/1048576) (4147123/1048576) hT hL27 (by norm_num)
  have hd27 := dtrig _ (2021/512) (8115/1048576) (by norm_num) hx27
  have hc27 : (-139641629/200000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-274809229/400000000) := cos_encl2 _ (2021/512) (isub (-139641629/200000000) (-274809229/400000000) (imul_py (-6926259797/10000000000) (-3463026189/5000000000) pt182.1 hd27.1 (by norm_num)) (imul_nx (-55821653/10000000000) (55821653/10000000000) pt182.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27 : (-1816643007/2500000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (-7159150443/10000000000) := sin_encl2 _ (2021/512) (iadd (-1816643007/2500000000) (-7159150443/10000000000) (imul_py (-3606484619/5000000000) (-7212753233/10000000000) pt182.2 hd27.1 (by norm_num)) (imul_nx (-5360279/1000000000) (5360279/1000000000) pt182.1 hd27.2 (by norm_num)) (by norm_num))
  have hr27 : (-319064363/2500000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-1239745981/10000000000) := imul_px (-319064363/2500000000) (-1239745981/10000000000) hp27 hc27 (by norm_num)
  have hi27 : (-664129799/5000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (-322970521/2500000000) := imul_px (-664129799/5000000000) (-322970521/2500000000) hp27 hs27 (by norm_num)
  have hS27 : (-1687374517/500000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (-32818481241/10000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (602229861/312500000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (5060061909/2500000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (46419/262144) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (3009743/16777216) := rpow_mid 28 (by norm_num) rp79 rp80 h1 h2
  have hx28 : (1044067/262144) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (1048221/262144) := imul_nn (1044067/262144) (1048221/262144) hT hL28 (by norm_num)
  have hd28 := dtrig _ (8173/2048) (2077/262144) (by norm_num) hx28
  have hc28 : (-6665844459/10000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-6546678339/10000000000) := cos_encl2 _ (8173/2048) (isub (-6665844459/10000000000) (-6546678339/10000000000) (imul_py (-165159127/250000000) (-3303078859/5000000000) pt183.1 hd28.1 (by norm_num)) (imul_nx (-59479379/10000000000) (59479379/10000000000) pt183.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28 : (-7559402439/10000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (-1863620169/2500000000) := sin_encl2 _ (8173/2048) (iadd (-7559402439/10000000000) (-1863620169/2500000000) (imul_py (-3753529687/5000000000) (-7506823741/10000000000) pt183.2 hd28.1 (by norm_num)) (imul_nx (-10468613/2000000000) (10468613/2000000000) pt183.1 hd28.2 (by norm_num)) (by norm_num))
  have hr28 : (-1195816917/10000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-23184987/200000000) := imul_px (-1195816917/10000000000) (-23184987/200000000) hp28 hc28 (by norm_num)
  have hi28 : (-1356116449/10000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (-659998967/5000000000) := imul_px (-1356116449/10000000000) (-659998967/5000000000) hp28 hs28 (by norm_num)
  have hS28 : (-34943307257/10000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (-33977730591/10000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (17915239103/10000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (9460124851/5000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (2917145/16777216) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (1477887/8388608) := rpow_mid 29 (by norm_num) rp82 rp83 h1 h2
  have hx29 : (4220177/1048576) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (4237039/1048576) := imul_nn (4220177/1048576) (4237039/1048576) hT hL29 (by norm_num)
  have hd29 := dtrig _ (8259/2048) (8431/1048576) (by norm_num) hx29
  have hc29 : (-634793273/1000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-3111328131/5000000000) := cos_encl2 _ (8259/2048) (isub (-634793273/1000000000) (-3111328131/5000000000) (imul_py (-3142698041/5000000000) (-628519291/1000000000) pt184.1 hd29.1 (by norm_num)) (imul_nx (-7817081/1250000000) (7817081/1250000000) pt184.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29 : (-7828313057/10000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (-7726987093/10000000000) := sin_encl2 _ (8259/2048) (iadd (-7828313057/10000000000) (-7726987093/10000000000) (imul_py (-7777775781/10000000000) (-7777524369/10000000000) pt184.2 hd29.1 (by norm_num)) (imul_nx (-12634319/2500000000) (12634319/2500000000) pt184.1 hd29.2 (by norm_num)) (by norm_num))
  have hr29 : (-2795913/25000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-1081966793/10000000000) := imul_px (-2795913/25000000) (-1081966793/10000000000) hp29 hc29 (by norm_num)
  have hi29 : (-1379175437/10000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (-268706581/2000000000) := imul_px (-1379175437/10000000000) (-268706581/2000000000) hp29 hs29 (by norm_num)
  have hS29 : (-36061672457/10000000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (-4382462173/1250000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (8268031833/5000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (17576716797/10000000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (358277/2097152) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (2904555/16777216) := rpow_mid 30 (by norm_num) rp85 rp86 h1 h2
  have hx30 : (4262511/1048576) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (4279697/1048576) := imul_nn (4262511/1048576) (4279697/1048576) hT hL30 (by norm_num)
  have hd30 := dtrig _ (4171/1024) (8593/1048576) (by norm_num) hx30
  have hc30 : (-188465049/312500000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-2949567769/5000000000) := cos_encl2 _ (4171/1024) (isub (-188465049/312500000) (-2949567769/5000000000) (imul_py (-5965108703/10000000000) (-5964908403/10000000000) pt185.1 hd30.1 (by norm_num)) (imul_nx (-13154573/2000000000) (13154573/2000000000) pt185.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30 : (-4037466791/5000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-7976896861/10000000000) := sin_encl2 _ (4171/1024) (iadd (-4037466791/5000000000) (-7976896861/10000000000) (imul_py (-8026049973/10000000000) (-802578047/1000000000) pt185.2 hd30.1 (by norm_num)) (imul_nx (-48883609/10000000000) (48883609/10000000000) pt185.1 hd30.2 (by norm_num)) (by norm_num))
  have hr30 : (-208819237/2000000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-62987941/625000000) := imul_px (-208819237/2000000000) (-62987941/625000000) hp30 hc30 (by norm_num)
  have hi30 : (-1397972627/10000000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-340692839/2500000000) := imul_px (-1397972627/10000000000) (-340692839/2500000000) hp30 hs30 (by norm_num)
  have hS30 : (-18552884321/5000000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-901687611/250000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (15138091039/10000000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (16213945441/10000000000) := SI_step 29 hI29 hi30 (by norm_num)
  have hL31 := logb31
  have hp31 : (1408901/8388608) ≤ (((31:ℕ)):ℝ)^(-σ) ∧ (((31:ℕ)):ℝ)^(-σ) ≤ (713965/4194304) := rpow_mid 31 (by norm_num) rp88 rp89 h1 h2
  have hx31 : (4304077/1048576) ≤ t * Real.log (((31:ℕ)):ℝ) ∧ t * Real.log (((31:ℕ)):ℝ) ≤ (4321075/1048576) := imul_nn (4304077/1048576) (4321075/1048576) hT hL31 (by norm_num)
  have hd31 := dtrig _ (8423/2048) (8499/1048576) (by norm_num) hx31
  have hc31 : (-1427501061/2500000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ≤ (-278799521/500000000) := cos_encl2 _ (8423/2048) (isub (-1427501061/2500000000) (-278799521/500000000) (imul_py (-2821545007/5000000000) (-112858093/200000000) pt186.1 hd31.1 (by norm_num)) (imul_nx (-6691423/1000000000) (6691423/1000000000) pt186.2 hd31.2 (by norm_num)) (by norm_num))
  have hs31 : (-415068769/500000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ≤ (-8209626571/10000000000) := sin_encl2 _ (8423/2048) (iadd (-415068769/500000000) (-8209626571/10000000000) (imul_py (-4127818283/5000000000) (-1651073077/2000000000) pt186.2 hd31.1 (by norm_num)) (imul_nx (-22869407/5000000000) (22869407/5000000000) pt186.1 hd31.2 (by norm_num)) (by norm_num))
  have hr31 : (-971971317/10000000000) ≤ rr 31 σ t ∧ rr 31 σ t ≤ (-936510381/10000000000) := imul_px (-971971317/10000000000) (-936510381/10000000000) hp31 hc31 (by norm_num)
  have hi31 : (-353270261/2500000000) ≤ ii 31 σ t ∧ ii 31 σ t ≤ (-1378840337/10000000000) := imul_px (-353270261/2500000000) (-1378840337/10000000000) hp31 hs31 (by norm_num)
  have hS31 : (-38077739959/10000000000) ≤ SR 31 σ t ∧ SR 31 σ t ≤ (-37004014821/10000000000) := SR_step 30 hS30 hr31 (by norm_num)
  have hI31 : (2745001999/2000000000) ≤ SI 31 σ t ∧ SI 31 σ t ≤ (927194069/625000000) := SI_step 30 hI30 hi31 (by norm_num)
  have hL32 := logb32
  have hp32 : (2771705/16777216) ≤ (((32:ℕ)):ℝ)^(-σ) ∧ (((32:ℕ)):ℝ)^(-σ) ≤ (2809489/16777216) := rpow_mid 32 (by norm_num) rp91 rp92 h1 h2
  have hx32 : (2171935/524288) ≤ t * Real.log (((32:ℕ)):ℝ) ∧ t * Real.log (((32:ℕ)):ℝ) ≤ (2180577/524288) := imul_nn (2171935/524288) (2180577/524288) hT hL32 (by norm_num)
  have hd32 := dtrig _ (8501/2048) (4321/524288) (by norm_num) hx32
  have hc32 : (-5394411741/10000000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ≤ (-5254707617/10000000000) := cos_encl2 _ (8501/2048) (isub (-5394411741/10000000000) (-5254707617/10000000000) (imul_py (-5324650099/10000000000) (-5324469259/10000000000) pt187.1 hd32.1 (by norm_num)) (imul_nx (-34880821/5000000000) (34880821/5000000000) pt187.2 hd32.2 (by norm_num)) (by norm_num))
  have hs32 : (-8508404069/10000000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ≤ (-6736279/8000000) := sin_encl2 _ (8501/2048) (iadd (-8508404069/10000000000) (-6736279/8000000) (imul_py (-2116130037/2500000000) (-8464232671/10000000000) pt187.2 hd32.1 (by norm_num)) (imul_nx (-43883921/10000000000) (43883921/10000000000) pt187.1 hd32.2 (by norm_num)) (by norm_num))
  have hr32 : (-180668121/2000000000) ≤ rr 32 σ t ∧ rr 32 σ t ≤ (-868111811/10000000000) := imul_px (-180668121/2000000000) (-868111811/10000000000) hp32 hc32 (by norm_num)
  have hi32 : (-712402691/5000000000) ≤ ii 32 σ t ∧ ii 32 σ t ≤ (-1391096277/10000000000) := imul_px (-712402691/5000000000) (-1391096277/10000000000) hp32 hs32 (by norm_num)
  have hS32 : (-9745270141/2500000000) ≤ SR 32 σ t ∧ SR 32 σ t ≤ (-4734015829/1250000000) := SR_step 31 hS31 hr32 (by norm_num)
  have hI32 : (12300204613/10000000000) ≤ SI 32 σ t ∧ SI 32 σ t ≤ (13444008827/10000000000) := SI_step 31 hI31 hi32 (by norm_num)
  have hL33 := logb33
  have hp33 : (2727747/16777216) ≤ (((33:ℕ)):ℝ)^(-σ) ∧ (((33:ℕ)):ℝ)^(-σ) ≤ (172829/1048576) := rpow_mid 33 (by norm_num) rp94 rp95 h1 h2
  have hx33 : (4382199/1048576) ≤ t * Real.log (((33:ℕ)):ℝ) ∧ t * Real.log (((33:ℕ)):ℝ) ≤ (4399625/1048576) := imul_nn (4382199/1048576) (4399625/1048576) hT hL33 (by norm_num)
  have hd33 := dtrig _ (67/16) (8713/1048576) (by norm_num) hx33
  have hc33 : (-63538461/125000000) ≤ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ≤ (-4939088793/10000000000) := cos_encl2 _ (67/16) (isub (-63538461/125000000) (-4939088793/10000000000) (imul_py (-5011169337/10000000000) (-313187271/625000000) pt188.1 hd33.1 (by norm_num)) (imul_nx (-71907543/10000000000) (71907543/10000000000) pt188.2 hd33.2 (by norm_num)) (by norm_num))
  have hs33 : (-108692943/125000000) ≤ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ≤ (-4305928711/5000000000) := sin_encl2 _ (67/16) (iadd (-108692943/125000000) (-4305928711/5000000000) (imul_py (-270431119/312500000) (-4326748527/5000000000) pt188.2 hd33.1 (by norm_num)) (imul_nx (-2602477/625000000) (2602477/625000000) pt188.1 hd33.2 (by norm_num)) (by norm_num))
  have hr33 : (-418902919/5000000000) ≤ rr 33 σ t ∧ rr 33 σ t ≤ (-803028621/10000000000) := imul_px (-418902919/5000000000) (-803028621/10000000000) hp33 hc33 (by norm_num)
  have hi33 : (-143320409/1000000000) ≤ ii 33 σ t ∧ ii 33 σ t ≤ (-1400170817/10000000000) := imul_px (-143320409/1000000000) (-1400170817/10000000000) hp33 hs33 (by norm_num)
  have hS33 : (-19909443201/5000000000) ≤ SR 33 σ t ∧ SR 33 σ t ≤ (-38675155253/10000000000) := SR_step 32 hS32 hr33 (by norm_num)
  have hI33 : (10867000523/10000000000) ≤ SI 33 σ t ∧ SI 33 σ t ≤ (1204383801/1000000000) := SI_step 32 hI32 hi33 (by norm_num)
  have hL34 := logb34
  have hp34 : (2685767/16777216) ≤ (((34:ℕ)):ℝ)^(-σ) ∧ (((34:ℕ)):ℝ)^(-σ) ≤ (170189/1048576) := rpow_mid 34 (by norm_num) rp97 rp98 h1 h2
  have hx34 : (4419387/1048576) ≤ t * Real.log (((34:ℕ)):ℝ) ∧ t * Real.log (((34:ℕ)):ℝ) ≤ (4437189/1048576) := imul_nn (4419387/1048576) (4437189/1048576) hT hL34 (by norm_num)
  have hd34 := dtrig _ (8649/2048) (8901/1048576) (by norm_num) hx34
  have hc34 : (-2387259711/5000000000) ≤ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ≤ (-4624493389/10000000000) := cos_encl2 _ (8649/2048) (isub (-2387259711/5000000000) (-4624493389/10000000000) (imul_py (-2349795533/5000000000) (-939884349/2000000000) pt189.1 hd34.1 (by norm_num)) (imul_nx (-18732089/2500000000) (18732089/2500000000) pt189.2 hd34.2 (by norm_num)) (by norm_num))
  have hs34 : (-4433387547/5000000000) ≤ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ≤ (-137291729/156250000) := sin_encl2 _ (8649/2048) (iadd (-4433387547/5000000000) (-137291729/156250000) (imul_py (-4413440943/5000000000) (-1103320483/1250000000) pt189.2 hd34.1 (by norm_num)) (imul_nx (-4986651/1250000000) (4986651/1250000000) pt189.1 hd34.2 (by norm_num)) (by norm_num))
  have hr34 : (-387463897/5000000000) ≤ rr 34 σ t ∧ rr 34 σ t ≤ (-740308269/10000000000) := imul_px (-387463897/5000000000) (-740308269/10000000000) hp34 hc34 (by norm_num)
  have hi34 : (-359780213/2500000000) ≤ ii 34 σ t ∧ ii 34 σ t ≤ (-1406607037/10000000000) := imul_px (-359780213/2500000000) (-1406607037/10000000000) hp34 hs34 (by norm_num)
  have hS34 : (-10148453549/2500000000) ≤ SR 34 σ t ∧ SR 34 σ t ≤ (-19707731761/5000000000) := SR_step 33 hS33 hr34 (by norm_num)
  have hI34 : (9427879671/10000000000) ≤ SI 34 σ t ∧ SI 34 σ t ≤ (10637230973/10000000000) := SI_step 33 hI33 hi34 (by norm_num)
  have hL35 := logb35
  have hp35 : (2645623/16777216) ≤ (((35:ℕ)):ℝ)^(-σ) ∧ (((35:ℕ)):ℝ)^(-σ) ≤ (2682627/16777216) := rpow_mid 35 (by norm_num) rp191 rp192 h1 h2
  have hx35 : (4456187/1048576) ≤ t * Real.log (((35:ℕ)):ℝ) ∧ t * Real.log (((35:ℕ)):ℝ) ≤ (4474117/1048576) := imul_nn (4456187/1048576) (4474117/1048576) hT hL35 (by norm_num)
  have hd35 := dtrig _ (8721/2048) (8965/1048576) (by norm_num) hx35
  have hc35 : (-1115815931/2500000000) ≤ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ≤ (-4309437879/10000000000) := cos_encl2 _ (8721/2048) (isub (-1115815931/2500000000) (-4309437879/10000000000) (imul_py (-4386430961/10000000000) (-2193135321/5000000000) pt190.1 hd35.1 (by norm_num)) (imul_nx (-76832763/10000000000) (76832763/10000000000) pt190.2 hd35.2 (by norm_num)) (by norm_num))
  have hs35 : (-2256029049/2500000000) ≤ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ≤ (-2237195623/2500000000) := sin_encl2 _ (8721/2048) (iadd (-2256029049/2500000000) (-2237195623/2500000000) (imul_py (-8986613569/10000000000) (-8986285119/10000000000) pt190.2 hd35.1 (by norm_num)) (imul_nx (-37502627/10000000000) (37502627/10000000000) pt190.1 hd35.2 (by norm_num)) (by norm_num))
  have hr35 : (-713662611/10000000000) ≤ rr 35 σ t ∧ rr 35 σ t ≤ (-339780687/5000000000) := imul_px (-713662611/10000000000) (-339780687/5000000000) hp35 hc35 (by norm_num)
  have hi35 : (-1442929373/10000000000) ≤ ii 35 σ t ∧ ii 35 σ t ≤ (-141114621/1000000000) := imul_px (-1442929373/10000000000) (-141114621/1000000000) hp35 hs35 (by norm_num)
  have hS35 : (-41307476807/10000000000) ≤ SR 35 σ t ∧ SR 35 σ t ≤ (-156621191/39062500) := SR_step 34 hS34 hr35 (by norm_num)
  have hI35 : (3992475149/5000000000) ≤ SI 35 σ t ∧ SI 35 σ t ≤ (9226084763/10000000000) := SI_step 34 hI34 hi35 (by norm_num)
  have e1 := imul_nx (19264406493/10000000000) (20008309079/10000000000) hM hS35 (by norm_num)
  have e2 := imul_nn (9544510903/10000000000) (2767825429/2500000000) hT hI35 (by norm_num)
  have e3 := icmul (-4995638277/2000000000) (-2378464809/1000000000) (((35:ℕ)):ℝ) (by positivity) hr35 (by norm_num)
  have hPR : (3830726011/10000000000) ≤ PRe 35 σ t ∧ PRe 35 σ t ≤ (1458992541/2000000000) := iadd (3830726011/10000000000) (1458992541/2000000000) (iadd (7202229349/2500000000) (6215922159/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-49568972169/10000000000) (-23963042223/5000000000) hT hS35 (by norm_num)
  have f2 := imul_py (-558610601/1250000000) (-239782443/625000000) hM hI35 (by norm_num)
  have f3 := icmul (-10100505611/2000000000) (-987802347/200000000) (((35:ℕ)):ℝ) (by positivity) hi35 (by norm_num)
  have hPI : (3657664269/10000000000) ≤ PIm 35 σ t ∧ PIm 35 σ t ≤ (7045328417/10000000000) := isub (3657664269/10000000000) (7045328417/10000000000) (isub (-45732453081/10000000000) (-21728599819/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3830726011/10000000000)^2 ≤ PRe 35 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3657664269/10000000000)^2 ≤ PIm 35 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 35 σ t (33/64) (133/256) (6/5) (2682627/16777216) (3830726011/10000000000) (3657664269/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp35.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx3 (σ t : ℝ) (h1 : (133/256) ≤ σ) (h2 : σ ≤ (67/128)) (h3 : (153/128) ≤ t) (h4 : t ≤ (6/5)) : ZC σ t := by
  refine ⟨31, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (153/128) ≤ t ∧ t ≤ (6/5) := ⟨h3, h4⟩
  have hM : (-123/256) ≤ σ - 1 ∧ σ - 1 ≤ (-61/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5851881/8388608) := rpow_mid 2 (by norm_num) rp99 rp100 h1 h2
  have hx2 : (868619/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (872181/1048576) := imul_nn (868619/1048576) (872181/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (425/512) (1781/1048576) (by norm_num) hx2
  have hc2 : (6735636721/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (845089461/1250000000) := cos_encl2 _ (425/512) (isub (6735636721/10000000000) (845089461/1250000000) (imul_nn (6748171337/10000000000) (421761317/625000000) pt157.1 hd2.1 (by norm_num)) (imul_px (-1566827/1250000000) (1566827/1250000000) pt157.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1473673709/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (7391302681/10000000000) := sin_encl2 _ (425/512) (iadd (1473673709/2000000000) (7391302681/10000000000) (imul_nn (737983029/1000000000) (922480117/1250000000) pt157.2 hd2.1 (by norm_num)) (imul_px (-2292349/2000000000) (2292349/2000000000) pt157.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (585757937/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4716265641/10000000000) := imul_nn (585757937/1250000000) (4716265641/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (5126262637/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (515616223/1000000000) := imul_nn (5126262637/10000000000) (515616223/1000000000) hp2 hs2 (by norm_num)
  have hS2 : (1835757937/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14716265641/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (5126262637/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (515616223/1000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (18517/32768) := rpow_mid 3 (by norm_num) rp101 rp102 h1 h2
  have hx3 : (688487/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (691353/524288) := imul_nn (688487/524288) (691353/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2695/2048) (1433/524288) (by norm_num) hx3
  have hc3 : (2494818257/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (636931573/2500000000) := cos_encl2 _ (2695/2048) (isub (2494818257/10000000000) (636931573/2500000000) (imul_nn (504253513/2000000000) (315159623/1250000000) pt158.1 hd3.1 (by norm_num)) (imul_px (-6612327/2500000000) (6612327/2500000000) pt158.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4835006171/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4841915477/5000000000) := sin_encl2 _ (2695/2048) (iadd (4835006171/5000000000) (4841915477/5000000000) (imul_nn (4838451787/5000000000) (4838469861/5000000000) pt158.2 hd3.1 (by norm_num)) (imul_px (-215351/312500000) (215351/312500000) pt158.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (280753807/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1439704827/10000000000) := imul_nn (280753807/2000000000) (1439704827/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1088212647/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5472274713/10000000000) := imul_nn (1088212647/2000000000) (5472274713/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (16089832531/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (4038992617/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (660457867/625000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10628436943/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8164527/16777216) := rpow_mid 4 (by norm_num) rp103 rp104 h1 h2
  have hx4 : (868619/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (872181/524288) := imul_nn (868619/524288) (872181/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (425/256) (1781/524288) (by norm_num) hx4
  have hc4 : (-231561197/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-429285477/5000000000) := cos_encl2 _ (425/256) (isub (-231561197/2500000000) (-429285477/5000000000) (imul_py (-446205223/5000000000) (-55775331/625000000) pt159.1 hd4.1 (by norm_num)) (imul_px (-16917171/5000000000) (16917171/5000000000) pt159.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (1991402321/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (996313209/1000000000) := sin_encl2 _ (425/256) (iadd (1991402321/2000000000) (996313209/1000000000) (imul_nn (9960043113/10000000000) (4980050291/5000000000) pt159.2 hd4.1 (by norm_num)) (imul_nx (-757877/2500000000) (757877/2500000000) pt159.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-450751221/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-83112293/2000000000) := imul_px (-450751221/10000000000) (-83112293/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (4819345819/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4848495779/10000000000) := imul_nn (4819345819/10000000000) (4848495779/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1563908131/1000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (15740409003/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (15386671691/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7738466361/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3635409/8388608) := rpow_mid 5 (by norm_num) rp105 rp106 h1 h2
  have hx5 : (1008615/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1012761/524288) := imul_nn (1008615/524288) (1012761/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (987/512) (2073/524288) (by norm_num) hx5
  have hc5 : (-3531116371/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-27655957/80000000) := cos_encl2 _ (987/512) (isub (-3531116371/10000000000) (-27655957/80000000) (imul_py (-698813831/2000000000) (-3494041841/10000000000) pt160.1 hd5.1 (by norm_num)) (imul_px (-2315451/625000000) (2315451/625000000) pt160.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4677911127/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9383526133/10000000000) := sin_encl2 _ (987/512) (iadd (4677911127/5000000000) (9383526133/10000000000) (imul_nn (2342409393/2500000000) (1873942163/2000000000) pt160.2 hd5.1 (by norm_num)) (imul_nx (-6907659/5000000000) (6907659/5000000000) pt160.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-1530295877/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-372195789/2500000000) := imul_px (-1530295877/10000000000) (-372195789/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (402916177/1000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4066581173/10000000000) := imul_nn (402916177/1000000000) (4066581173/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (14108785433/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (14251625847/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (19415833461/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (3908702779/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3306863/8388608) := rpow_mid 6 (by norm_num) rp107 rp108 h1 h2
  have hx6 : (561437/262144) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (563683/262144) := imul_nn (561437/262144) (563683/262144) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4395/2048) (1123/262144) (by norm_num) hx6
  have hc6 : (-219038791/400000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2702014381/5000000000) := cos_encl2 _ (4395/2048) (isub (-219038791/400000000) (-2702014381/5000000000) (imul_py (-1360006057/2500000000) (-5439974309/10000000000) pt161.1 hd6.1 (by norm_num)) (imul_px (-35945547/10000000000) (35945547/10000000000) pt161.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (130741483/156250000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (8414141003/10000000000) := sin_encl2 _ (4395/2048) (iadd (130741483/156250000) (8414141003/10000000000) (imul_nn (419537973/500000000) (1678167291/2000000000) pt161.2 hd6.1 (by norm_num)) (imul_nx (-5826137/2500000000) (5826137/2500000000) pt161.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-2158675413/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-2115455631/10000000000) := imul_px (-2158675413/10000000000) (-2115455631/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (3275515433/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (663385667/2000000000) := imul_nn (3275515433/10000000000) (663385667/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (597505501/500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1517021277/1250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (11345674447/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (2286044223/1000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6104713/16777216) := rpow_mid 7 (by norm_num) rp109 rp110 h1 h2
  have hx7 : (2438957/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2448595/1048576) := imul_nn (2438957/1048576) (2448595/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4773/2048) (4819/1048576) (by norm_num) hx7
  have hc7 : (-69208667/100000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-6854156009/10000000000) := cos_encl2 _ (4773/2048) (isub (-69208667/100000000) (-6854156009/10000000000) (imul_py (-6887547723/10000000000) (-3443737493/5000000000) pt162.1 hd7.1 (by norm_num)) (imul_px (-33318977/10000000000) (33318977/10000000000) pt162.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (7218213831/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (7281597381/10000000000) := sin_encl2 _ (4773/2048) (iadd (7218213831/10000000000) (7281597381/10000000000) (imul_nn (1812466831/2500000000) (453121493/625000000) pt162.2 hd7.1 (by norm_num)) (imul_nx (-31653493/10000000000) (31653493/10000000000) pt162.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-100731623/400000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-618782149/2500000000) := imul_px (-100731623/400000000) (-618782149/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (325824351/1250000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2649549377/10000000000) := imul_nn (325824351/1250000000) (2649549377/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1886363889/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (483052081/500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (12648971851/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (25509991607/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2847781/8388608) := rpow_mid 8 (by norm_num) rp111 rp112 h1 h2
  have hx8 : (2605857/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2616543/1048576) := imul_nn (2605857/1048576) (2616543/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (1275/512) (5343/1048576) (by norm_num) hx8
  have hc8 : (-7983502761/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7921615053/10000000000) := cos_encl2 _ (1275/512) (isub (-7983502761/10000000000) (-7921615053/10000000000) (imul_py (-248519079/312500000) (-3976253643/5000000000) pt163.1 hd8.1 (by norm_num)) (imul_px (-30892233/10000000000) (30892233/10000000000) pt163.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3011035209/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (6103193891/10000000000) := sin_encl2 _ (1275/512) (iadd (3011035209/5000000000) (6103193891/10000000000) (imul_nn (6062592801/10000000000) (1515667877/2500000000) pt163.2 hd8.1 (by norm_num)) (imul_nx (-40522383/10000000000) (40522383/10000000000) pt163.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-677563771/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1333743743/5000000000) := imul_px (-677563771/2500000000) (-1333743743/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (1013921869/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2071924163/10000000000) := imul_nn (1013921869/5000000000) (2071924163/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (6721564361/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (3496777067/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (341572343/125000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2758191577/1000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5357489/16777216) := rpow_mid 9 (by norm_num) rp113 rp114 h1 h2
  have hx9 : (2753587/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2764749/1048576) := imul_nn (2753587/1048576) (2764749/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5389/2048) (5581/1048576) (by norm_num) hx9
  have hc9 : (-1750448639/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8700130791/10000000000) := cos_encl2 _ (5389/2048) (isub (-1750448639/2000000000) (-8700130791/10000000000) (imul_py (-4363124397/5000000000) (-1090765649/1250000000) pt164.1 hd9.1 (by norm_num)) (imul_px (-25994401/10000000000) (25994401/10000000000) pt164.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (2418698133/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (4930355603/10000000000) := sin_encl2 _ (5389/2048) (iadd (2418698133/5000000000) (4930355603/10000000000) (imul_nn (976768269/2000000000) (1220977631/2500000000) pt164.2 hd9.1 (by norm_num)) (imul_nx (-46445079/10000000000) (46445079/10000000000) pt164.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-1397432287/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1377238849/5000000000) := imul_px (-1397432287/5000000000) (-1377238849/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (306305743/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1574416513/10000000000) := imul_nn (306305743/2000000000) (1574416513/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (3926699787/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1059769109/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (5771463231/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (29156332283/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5026691/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (317007/1048576) := rpow_mid 10 (by norm_num) rp115 rp116 h1 h2
  have hx10 : (721501/262144) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (724387/262144) := imul_nn (721501/262144) (724387/262144) hT hL10 (by norm_num)
  have hd10 := dtrig _ (353/128) (1443/262144) (by norm_num) hx10
  have hc10 : (-9293169487/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-9251807379/10000000000) := cos_encl2 _ (353/128) (isub (-9293169487/10000000000) (-9251807379/10000000000) (imul_py (-370902347/400000000) (-9272418191/10000000000) pt165.1 hd10.1 (by norm_num)) (imul_px (-5152703/2500000000) (5152703/2500000000) pt165.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (3693184527/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1897662431/5000000000) := sin_encl2 _ (353/128) (iadd (3693184527/10000000000) (1897662431/5000000000) (imul_nn (374422633/1000000000) (3744283059/10000000000) pt165.2 hd10.1 (by norm_num)) (imul_nx (-51041803/10000000000) (51041803/10000000000) pt165.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-1404762163/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-346496529/1250000000) := imul_px (-1404762163/5000000000) (-346496529/1250000000) hp10 hc10 (by norm_num)
  have hi10 : (553265137/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (229481611/2000000000) := imul_nn (553265137/5000000000) (229481611/2000000000) hp10 hs10 (by norm_num)
  have hS10 : (1117175461/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (366776051/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (29963846429/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (15151870169/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4782067/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4827075/16777216) := rpow_mid 11 (by norm_num) rp117 rp118 h1 h2
  have hx11 : (375683/131072) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (377213/131072) := imul_nn (375683/131072) (377213/131072) hT hL11 (by norm_num)
  have hd11 := dtrig _ (2941/1024) (765/131072) (by norm_num) hx11
  have hc11 : (-4827261403/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-9623276881/10000000000) := cos_encl2 _ (2941/1024) (isub (-4827261403/5000000000) (-9623276881/10000000000) (imul_py (-9638981931/10000000000) (-2409704439/2500000000) pt166.1 hd11.1 (by norm_num)) (imul_px (-124327/80000000) (124327/80000000) pt166.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (2606407381/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2718968317/10000000000) := sin_encl2 _ (2941/1024) (iadd (2606407381/10000000000) (2718968317/10000000000) (imul_nn (665666293/2500000000) (1331355263/5000000000) pt166.2 hd11.1 (by norm_num)) (imul_nx (-56257791/10000000000) (56257791/10000000000) pt166.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-69444039/250000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1371477687/5000000000) := imul_px (-69444039/250000000) (-1371477687/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (74291317/1000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (156458187/2000000000) := imul_nn (74291317/1000000000) (156458187/2000000000) hp11 hs11 (by norm_num)
  have hS11 : (-1660586099/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (-127585117/1000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (30706759599/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (31086031273/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4569153/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4613725/16777216) := rpow_mid 12 (by norm_num) rp119 rp120 h1 h2
  have hx12 : (1557261/524288) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1563379/524288) := imul_nn (1557261/524288) (1563379/524288) hT hL12 (by norm_num)
  have hd12 := dtrig _ (6095/2048) (3059/524288) (by norm_num) hx12
  have hc12 : (-9872943957/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-985354953/1000000000) := cos_encl2 _ (6095/2048) (isub (-9872943957/10000000000) (-985354953/1000000000) (imul_py (-9863330687/10000000000) (-24657907/25000000) pt167.1 hd12.1 (by norm_num)) (imul_px (-961327/1000000000) (961327/1000000000) pt167.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (1590060593/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1705185413/10000000000) := sin_encl2 _ (6095/2048) (iadd (1590060593/10000000000) (1705185413/10000000000) (imul_nn (82380449/500000000) (823818513/5000000000) pt167.2 hd12.1 (by norm_num)) (imul_nx (-57548387/10000000000) (57548387/10000000000) pt167.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2715054057/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-670885673/2500000000) := imul_px (-2715054057/10000000000) (-670885673/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (433041461/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (234462517/5000000000) := imul_nn (433041461/10000000000) (234462517/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-1093910039/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-1979696931/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1556990053/500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (31554956307/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4381673/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (553225/2097152) := rpow_mid 13 (by norm_num) rp121 rp122 h1 h2
  have hx13 : (1607265/524288) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1613727/524288) := imul_nn (1607265/524288) (1613727/524288) hT hL13 (by norm_num)
  have hd13 := dtrig _ (6291/2048) (3231/524288) (by norm_num) hx13
  have hc13 : (-1995987597/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1994230121/2000000000) := cos_encl2 _ (6291/2048) (isub (-1995987597/2000000000) (-1994230121/2000000000) (imul_py (-997563901/1000000000) (-498772479/500000000) pt168.1 hd13.1 (by norm_num)) (imul_px (-171959/400000000) (171959/400000000) pt168.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (39756033/625000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (75906239/1000000000) := sin_encl2 _ (6291/2048) (iadd (39756033/625000000) (75906239/1000000000) (imul_nn (139514567/2000000000) (697586083/10000000000) pt168.2 hd13.1 (by norm_num)) (imul_nx (-61476307/10000000000) (61476307/10000000000) pt168.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-526538009/2000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1302073043/5000000000) := imul_px (-526538009/2000000000) (-1302073043/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (166128097/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (200239321/10000000000) := imul_nn (166128097/10000000000) (200239321/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-7008330201/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1640884987/2500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (31305929157/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (7938798907/2500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2107479/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4258639/16777216) := rpow_mid 14 (by norm_num) rp123 rp124 h1 h2
  have hx14 : (3307649/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3320703/1048576) := imul_nn (3307649/1048576) (3320703/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (6473/2048) (6527/1048576) (by norm_num) hx14
  have hc14 : (-9999371023/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-199936113/200000000) := cos_encl2 _ (6473/2048) (isub (-9999371023/10000000000) (-199936113/200000000) (imul_py (-1999637037/2000000000) (-156218617/156250000) pt169.1 hd14.1 (by norm_num)) (imul_nx (-592919/5000000000) (592919/5000000000) pt169.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (-252742279/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-128268533/10000000000) := sin_encl2 _ (6473/2048) (iadd (-252742279/10000000000) (-128268533/10000000000) (imul_py (-47626813/2500000000) (-4762589/250000000) pt169.2 hd14.1 (by norm_num)) (imul_nx (-62235027/10000000000) (62235027/10000000000) pt169.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-2538186993/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-2511508223/10000000000) := imul_px (-2538186993/10000000000) (-2511508223/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-501209/78125000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-32225041/10000000000) := imul_px (-501209/78125000) (-32225041/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-4773258597/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-9075048171/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (6248354881/2000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (31722970587/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4065457/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (513587/2097152) := rpow_mid 15 (by norm_num) rp125 rp126 h1 h2
  have hx15 : (848473/262144) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (851879/262144) := imul_nn (848473/262144) (851879/262144) hT hL15 (by norm_num)
  have hd15 := dtrig _ (3321/1024) (1703/262144) (by norm_num) hx15
  have hc15 : (-9955047753/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-9941663471/10000000000) := cos_encl2 _ (3321/1024) (isub (-9955047753/10000000000) (-9941663471/10000000000) (imul_py (-4974230289/5000000000) (-4974125323/5000000000) pt170.1 hd15.1 (by norm_num)) (imul_nx (-263487/400000000) (263487/400000000) pt170.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (-215719597/2000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-949317641/10000000000) := sin_encl2 _ (3321/1024) (iadd (-215719597/2000000000) (-949317641/10000000000) (imul_py (-7921629/78125000) (-506973557/5000000000) pt170.2 hd15.1 (by norm_num)) (imul_nx (-64629473/10000000000) (64629473/10000000000) pt170.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-2437964969/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-18820821/78125000) := imul_px (-2437964969/10000000000) (-18820821/78125000) hp15 hc15 (by norm_num)
  have hi15 : (-132072903/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-46007753/2000000000) := imul_px (-132072903/5000000000) (-46007753/2000000000) hp15 hs15 (by norm_num)
  have hS15 : (-11984482163/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-11484113259/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (30977628599/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (15746465911/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (982603/4194304) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (124163/524288) := rpow_mid 16 (by norm_num) rp127 rp128 h1 h2
  have hx16 : (434387/131072) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (436141/131072) := imul_nn (434387/131072) (436141/131072) hT hL16 (by norm_num)
  have hd16 := dtrig _ (6801/2048) (877/131072) (by norm_num) hx16
  have hc16 : (-9851778229/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-4913852283/5000000000) := cos_encl2 _ (6801/2048) (isub (-9851778229/10000000000) (-4913852283/5000000000) (imul_py (-9839851529/10000000000) (-4919815633/5000000000) pt171.1 hd16.1 (by norm_num)) (imul_nx (-119267/100000000) (119267/100000000) pt171.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-462085657/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-858313123/5000000000) := sin_encl2 _ (6801/2048) (iadd (-462085657/2500000000) (-858313123/5000000000) (imul_py (-445626097/2500000000) (-891232243/5000000000) pt171.2 hd16.1 (by norm_num)) (imul_nx (-411489/62500000) (411489/62500000) pt171.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-145819943/625000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-2302344319/10000000000) := imul_px (-145819943/625000000) (-2302344319/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (-87545687/2000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-201077711/5000000000) := imul_px (-87545687/2000000000) (-201077711/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (-14317601251/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-6893228789/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (7634975041/2500000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (77726941/25000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3807645/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3850025/16777216) := rpow_mid 17 (by norm_num) rp129 rp130 h1 h2
  have hx17 : (221923/65536) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (222813/65536) := imul_nn (221923/65536) (222813/65536) hT hL17 (by norm_num)
  have hd17 := dtrig _ (6949/2048) (445/65536) (by norm_num) hx17
  have hc17 : (-9702363643/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-9668348223/10000000000) := cos_encl2 _ (6949/2048) (isub (-9702363643/10000000000) (-9668348223/10000000000) (imul_py (-4842733787/5000000000) (-2421311073/2500000000) pt172.1 hd17.1 (by norm_num)) (imul_nx (-16896069/10000000000) (16896069/10000000000) pt172.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-31926027/125000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-2422493023/10000000000) := sin_encl2 _ (6949/2048) (iadd (-31926027/125000000) (-2422493023/10000000000) (imul_py (-1244158137/5000000000) (-2488258909/10000000000) pt172.2 hd17.1 (by norm_num)) (imul_nx (-32882943/5000000000) (32882943/5000000000) pt172.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-2226492321/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-1097131901/5000000000) := imul_px (-2226492321/10000000000) (-1097131901/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (-146527293/2500000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-137448213/2500000000) := imul_px (-146527293/2500000000) (-137448213/2500000000) hp17 hs17 (by norm_num)
  have hS17 : (-4136023393/2500000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-799036069/500000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1872111937/625000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (7635245887/2500000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (923853/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3737377/16777216) := rpow_mid 18 (by norm_num) rp131 rp132 h1 h2
  have hx18 : (1811361/524288) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1818719/524288) := imul_nn (1811361/524288) (1818719/524288) hT hL18 (by norm_num)
  have hd18 := dtrig _ (3545/1024) (3679/524288) (by norm_num) hx18
  have hc18 : (-594589851/625000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9469013997/10000000000) := cos_encl2 _ (3545/1024) (isub (-594589851/625000000) (-9469013997/10000000000) (imul_py (-4745671323/5000000000) (-9491108967/10000000000) pt173.1 hd18.1 (by norm_num)) (imul_nx (-2209497/1000000000) (2209497/1000000000) pt173.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-321531841/1000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-3082036809/10000000000) := sin_encl2 _ (3545/1024) (iadd (-321531841/1000000000) (-3082036809/10000000000) (imul_py (-3148716371/10000000000) (-24598741/78125000) pt173.2 hd18.1 (by norm_num)) (imul_nx (-66602039/10000000000) (66602039/10000000000) pt173.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-1059630601/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-2085680243/10000000000) := imul_px (-1059630601/5000000000) (-2085680243/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (-358130249/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-678860891/10000000000) := imul_px (-358130249/5000000000) (-678860891/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (-9331677387/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-18066401623/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (14618765247/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (29862122657/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3592295/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (56779/262144) := rpow_mid 19 (by norm_num) rp133 rp134 h1 h2
  have hx19 : (1845183/524288) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (1852481/524288) := imul_nn (1845183/524288) (1852481/524288) hT hL19 (by norm_num)
  have hd19 := dtrig _ (3611/1024) (3649/524288) (by norm_num) hx19
  have hc19 : (-1161869363/1250000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9242482301/10000000000) := cos_encl2 _ (3611/1024) (isub (-1161869363/1250000000) (-9242482301/10000000000) (imul_py (-185376617/200000000) (-1853721271/2000000000) pt174.1 hd19.1 (by norm_num)) (imul_nx (-13062027/5000000000) (13062027/5000000000) pt174.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-3818011933/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-3688900467/10000000000) := sin_encl2 _ (3611/1024) (iadd (-3818011933/10000000000) (-3688900467/10000000000) (imul_py (-469187707/1250000000) (-469176343/1250000000) pt174.2 hd19.1 (by norm_num)) (imul_nx (-64510277/10000000000) (64510277/10000000000) pt174.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-2013237933/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-989488451/5000000000) := imul_px (-2013237933/10000000000) (-989488451/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (-165392227/2000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-31594321/400000000) := imul_px (-165392227/2000000000) (-31594321/400000000) hp19 hs19 (by norm_num)
  have hS19 : (-20676592707/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-801815141/400000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (28410569359/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (3634033079/1250000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3497129/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1769149/8388608) := rpow_mid 20 (by norm_num) rp135 rp136 h1 h2
  have hx20 : (1877389/524288) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (1884787/524288) := imul_nn (1877389/524288) (1884787/524288) hT hL20 (by norm_num)
  have hd20 := dtrig _ (1837/512) (3699/524288) (by norm_num) hx20
  have hc20 : (-1810192897/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-561864667/625000000) := cos_encl2 _ (1837/512) (isub (-1810192897/2000000000) (-561864667/625000000) (imul_py (-9020511833/10000000000) (-2255071831/2500000000) pt175.1 hd20.1 (by norm_num)) (imul_nx (-7613163/2500000000) (7613163/2500000000) pt175.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-547491633/1250000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2126270557/5000000000) := sin_encl2 _ (1837/512) (iadd (-547491633/1250000000) (-2126270557/5000000000) (imul_py (-4316290803/10000000000) (-34529467/80000000) pt175.2 hd20.1 (by norm_num)) (imul_nx (-63642261/10000000000) (63642261/10000000000) pt175.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-954419659/5000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-234235909/1250000000) := imul_px (-954419659/5000000000) (-234235909/1250000000) hp20 hc20 (by norm_num)
  have hi20 : (-230930871/2500000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-221605373/2500000000) := imul_px (-230930871/2500000000) (-221605373/2500000000) hp20 hs20 (by norm_num)
  have hS20 : (-903417281/400000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-21919265797/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (219894767/80000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1409292157/500000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (852237/4194304) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3449737/16777216) := rpow_mid 21 (by norm_num) rp137 rp138 h1 h2
  have hx21 : (3815931/1048576) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (3831301/1048576) := imul_nn (3815931/1048576) (3831301/1048576) hT hL21 (by norm_num)
  have hd21 := dtrig _ (1867/512) (7685/1048576) (by norm_num) hx21
  have hc21 : (-8787719793/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-2179145563/2500000000) := cos_encl2 _ (1867/512) (isub (-8787719793/10000000000) (-2179145563/2500000000) (imul_py (-8752268553/10000000000) (-2188008373/2500000000) pt176.1 hd21.1 (by norm_num)) (imul_nx (-886281/250000000) (886281/250000000) pt176.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-4901272013/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4772851573/10000000000) := sin_encl2 _ (1867/512) (iadd (-4901272013/10000000000) (-4772851573/10000000000) (imul_py (-4837126749/10000000000) (-4836996837/10000000000) pt176.2 hd21.1 (by norm_num)) (imul_nx (-4009079/625000000) (4009079/625000000) pt176.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-903467003/5000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-442778701/2500000000) := imul_px (-903467003/5000000000) (-442778701/2500000000) hp21 hc21 (by norm_num)
  have hi21 : (-50390063/500000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-48489579/500000000) := imul_px (-50390063/500000000) (-48489579/500000000) hp21 hs21 (by norm_num)
  have hS21 : (-24392366031/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-23690380601/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (5295808923/2000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (680401289/250000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (1663471/8388608) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3367361/16777216) := rpow_mid 22 (by norm_num) rp139 rp140 h1 h2
  have hx22 : (1937119/524288) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (1944865/524288) := imul_nn (1937119/524288) (1944865/524288) hT hL22 (by norm_num)
  have hd22 := dtrig _ (3791/1024) (3873/524288) (by norm_num) hx22
  have hc22 : (-2127217979/2500000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-8430092099/10000000000) := cos_encl2 _ (3791/1024) (isub (-2127217979/2500000000) (-8430092099/10000000000) (imul_py (-1693919511/2000000000) (-423468323/500000000) pt177.1 hd22.1 (by norm_num)) (imul_nx (-39274361/10000000000) (39274361/10000000000) pt177.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-107582727/200000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-5253858719/10000000000) := sin_encl2 _ (3791/1024) (iadd (-107582727/200000000) (-5253858719/10000000000) (imul_py (-5316570067/10000000000) (-2658212501/5000000000) pt177.2 hd22.1 (by norm_num)) (imul_nx (-62566283/10000000000) (62566283/10000000000) pt177.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-853909357/5000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-835848673/5000000000) := imul_px (-853909357/5000000000) (-835848673/5000000000) hp22 hc22 (by norm_num)
  have hi22 : (-539824187/5000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-260461617/2500000000) := imul_px (-539824187/5000000000) (-260461617/2500000000) hp22 hs22 (by norm_num)
  have hS22 : (-5220036949/2000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-25362077947/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (25399396241/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (6543551273/2500000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3250425/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1645243/8388608) := rpow_mid 23 (by norm_num) rp141 rp142 h1 h2
  have hx23 : (3929953/1048576) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (3945631/1048576) := imul_nn (3929953/1048576) (3945631/1048576) hT hL23 (by norm_num)
  have hd23 := dtrig _ (7691/2048) (7839/1048576) (by norm_num) hx23
  have hc23 : (-8217834217/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-4065744939/5000000000) := cos_encl2 _ (7691/2048) (isub (-8217834217/10000000000) (-4065744939/5000000000) (imul_py (-8174776267/10000000000) (-2043636957/2500000000) pt178.1 hd23.1 (by norm_num)) (imul_nx (-861159/200000000) (861159/200000000) pt178.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-5820716971/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-569832917/1000000000) := sin_encl2 _ (7691/2048) (iadd (-5820716971/10000000000) (-569832917/1000000000) (imul_py (-1151920709/2000000000) (-1439860649/2500000000) pt178.2 hd23.1 (by norm_num)) (imul_nx (-30556713/5000000000) (30556713/5000000000) pt178.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-1611749437/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-63015933/400000000) := imul_px (-1611749437/10000000000) (-63015933/400000000) hp23 hc23 (by norm_num)
  have hi23 : (-1141607029/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-1103996729/10000000000) := imul_px (-1141607029/10000000000) (-1103996729/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (-13855967091/5000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-1683592267/625000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (6064447303/2500000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (25070208363/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3178815/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (3218529/16777216) := rpow_mid 24 (by norm_num) rp143 rp144 h1 h2
  have hx24 : (1991581/524288) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (1999459/524288) := imul_nn (1991581/524288) (1999459/524288) hT hL24 (by norm_num)
  have hd24 := dtrig _ (7795/2048) (3939/524288) (by norm_num) hx24
  have hc24 : (-7918217963/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (-782532799/1000000000) := cos_encl2 _ (7795/2048) (isub (-7918217963/10000000000) (-782532799/1000000000) (imul_py (-7871884061/10000000000) (-1967915473/2500000000) pt179.1 hd24.1 (by norm_num)) (imul_nx (-23166951/5000000000) (23166951/5000000000) pt179.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24 : (-778283461/1250000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (-1526952493/2500000000) := sin_encl2 _ (7795/2048) (iadd (-778283461/1250000000) (-1526952493/2500000000) (imul_py (-3083562929/5000000000) (-3083475901/5000000000) pt179.2 hd24.1 (by norm_num)) (imul_nx (-5914183/1000000000) (5914183/1000000000) pt179.1 hd24.2 (by norm_num)) (by norm_num))
  have hr24 : (-23734769/156250000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (-1482681631/10000000000) := imul_px (-23734769/156250000) (-1482681631/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (-1194442697/10000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (-1157259819/10000000000) := imul_px (-1194442697/10000000000) (-1157259819/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (-14615479699/5000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (-28420157903/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (4612669303/2000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (373639821/156250000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (3111611/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (787747/4194304) := rpow_mid 25 (by norm_num) rp145 rp146 h1 h2
  have hx25 : (1008549/262144) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (1012571/262144) := imul_nn (1008549/262144) (1012571/262144) hT hL25 (by norm_num)
  have hd25 := dtrig _ (7895/2048) (2011/262144) (by norm_num) hx25
  have hc25 : (-1522338731/2000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (-938883571/1250000000) := cos_encl2 _ (7895/2048) (isub (-1522338731/2000000000) (-938883571/1250000000) (imul_py (-189037309/250000000) (-7561269863/10000000000) pt180.1 hd25.1 (by norm_num)) (imul_nx (-10040259/2000000000) (10040259/2000000000) pt180.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25 : (-412624941/625000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (-3242896347/5000000000) := sin_encl2 _ (7895/2048) (iadd (-412624941/625000000) (-3242896347/5000000000) (imul_py (-3271996077/5000000000) (-1635949899/2500000000) pt180.2 hd25.1 (by norm_num)) (imul_nx (-29003451/5000000000) (29003451/5000000000) pt180.1 hd25.2 (by norm_num)) (by norm_num))
  have hr25 : (-714789491/5000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (-8706571/62500000) := imul_px (-714789491/5000000000) (-8706571/62500000) hp25 hc25 (by norm_num)
  have hi25 : (-247988937/2000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (-240579413/2000000000) := imul_px (-247988937/2000000000) (-240579413/2000000000) hp25 hs25 (by norm_num)
  have hS25 : (-1533026919/500000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (-29813209263/10000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (2182340183/1000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (22710051479/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (1524191/8388608) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (385929/2097152) := rpow_mid 26 (by norm_num) rp147 rp148 h1 h2
  have hx26 : (4083149/1048576) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (4099635/1048576) := imul_nn (4083149/1048576) (4099635/1048576) hT hL26 (by norm_num)
  have hd26 := dtrig _ (7991/2048) (8243/1048576) (by norm_num) hx26
  have hc26 : (-7300721303/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-3596076661/5000000000) := cos_encl2 _ (7991/2048) (isub (-7300721303/10000000000) (-3596076661/5000000000) (imul_py (-1811637317/2500000000) (-7246325357/10000000000) pt181.1 hd26.1 (by norm_num)) (imul_nx (-10834407/2000000000) (10834407/2000000000) pt181.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26 : (-6948085313/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (-1366788029/2000000000) := sin_encl2 _ (7991/2048) (iadd (-6948085313/10000000000) (-1366788029/2000000000) (imul_py (-6891119193/10000000000) (-1378181253/2000000000) pt181.2 hd26.1 (by norm_num)) (imul_nx (-1424153/250000000) (1424153/250000000) pt181.1 hd26.2 (by norm_num)) (by norm_num))
  have hr26 : (-671758669/5000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-261359581/2000000000) := imul_px (-671758669/5000000000) (-261359581/2000000000) hp26 hc26 (by norm_num)
  have hi26 : (-1278623399/10000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (-248342277/2000000000) := imul_px (-1278623399/10000000000) (-248342277/2000000000) hp26 hs26 (by norm_num)
  have hS26 : (-16002027859/5000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (-30390632/9765625) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (20544778431/10000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (10734170047/5000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (2988753/16777216) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (3027485/16777216) := rpow_mid 27 (by norm_num) rp149 rp150 h1 h2
  have hx27 : (4130893/1048576) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (4147123/1048576) := imul_nn (4130893/1048576) (4147123/1048576) hT hL27 (by norm_num)
  have hd27 := dtrig _ (2021/512) (8115/1048576) (by norm_num) hx27
  have hc27 : (-139641629/200000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-274809229/400000000) := cos_encl2 _ (2021/512) (isub (-139641629/200000000) (-274809229/400000000) (imul_py (-6926259797/10000000000) (-3463026189/5000000000) pt182.1 hd27.1 (by norm_num)) (imul_nx (-55821653/10000000000) (55821653/10000000000) pt182.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27 : (-1816643007/2500000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (-7159150443/10000000000) := sin_encl2 _ (2021/512) (iadd (-1816643007/2500000000) (-7159150443/10000000000) (imul_py (-3606484619/5000000000) (-7212753233/10000000000) pt182.2 hd27.1 (by norm_num)) (imul_nx (-5360279/1000000000) (5360279/1000000000) pt182.1 hd27.2 (by norm_num)) (by norm_num))
  have hr27 : (-251986347/2000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-244777473/2000000000) := imul_px (-251986347/2000000000) (-244777473/2000000000) hp27 hc27 (by norm_num)
  have hi27 : (-1311268677/10000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (-159419569/1250000000) := imul_px (-1311268677/10000000000) (-159419569/1250000000) hp27 hs27 (by norm_num)
  have hS27 : (-33263987453/10000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (-32343894533/10000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (9616754877/5000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (10096491771/5000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (2932397/16777216) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (2970821/16777216) := rpow_mid 28 (by norm_num) rp151 rp152 h1 h2
  have hx28 : (1044067/262144) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (1048221/262144) := imul_nn (1044067/262144) (1048221/262144) hT hL28 (by norm_num)
  have hd28 := dtrig _ (8173/2048) (2077/262144) (by norm_num) hx28
  have hc28 : (-6665844459/10000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-6546678339/10000000000) := cos_encl2 _ (8173/2048) (isub (-6665844459/10000000000) (-6546678339/10000000000) (imul_py (-165159127/250000000) (-3303078859/5000000000) pt183.1 hd28.1 (by norm_num)) (imul_nx (-59479379/10000000000) (59479379/10000000000) pt183.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28 : (-7559402439/10000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (-1863620169/2500000000) := sin_encl2 _ (8173/2048) (iadd (-7559402439/10000000000) (-1863620169/2500000000) (imul_py (-3753529687/5000000000) (-7506823741/10000000000) pt183.2 hd28.1 (by norm_num)) (imul_nx (-10468613/2000000000) (10468613/2000000000) pt183.1 hd28.2 (by norm_num)) (by norm_num))
  have hr28 : (-1180352611/10000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-1144257779/10000000000) := imul_px (-1180352611/10000000000) (-1144257779/10000000000) hp28 hc28 (by norm_num)
  have hi28 : (-1338579149/10000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (-1302927539/10000000000) := imul_px (-1338579149/10000000000) (-1302927539/10000000000) hp28 hs28 (by norm_num)
  have hS28 : (-1076385627/312500000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (-4186019039/1250000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (3578986121/2000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (18890056003/10000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (1439513/8388608) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (1458575/8388608) := rpow_mid 29 (by norm_num) rp153 rp154 h1 h2
  have hx29 : (4220177/1048576) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (4237039/1048576) := imul_nn (4220177/1048576) (4237039/1048576) hT hL29 (by norm_num)
  have hd29 := dtrig _ (8259/2048) (8431/1048576) (by norm_num) hx29
  have hc29 : (-634793273/1000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-3111328131/5000000000) := cos_encl2 _ (8259/2048) (isub (-634793273/1000000000) (-3111328131/5000000000) (imul_py (-3142698041/5000000000) (-628519291/1000000000) pt184.1 hd29.1 (by norm_num)) (imul_nx (-7817081/1250000000) (7817081/1250000000) pt184.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29 : (-7828313057/10000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (-7726987093/10000000000) := sin_encl2 _ (8259/2048) (iadd (-7828313057/10000000000) (-7726987093/10000000000) (imul_py (-7777775781/10000000000) (-7777524369/10000000000) pt184.2 hd29.1 (by norm_num)) (imul_nx (-12634319/2500000000) (12634319/2500000000) pt184.1 hd29.2 (by norm_num)) (by norm_num))
  have hr29 : (-1103751181/10000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-533914243/5000000000) := imul_px (-1103751181/10000000000) (-533914243/5000000000) hp29 hc29 (by norm_num)
  have hi29 : (-1361153331/10000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (-662988327/5000000000) := imul_px (-1361153331/10000000000) (-662988327/5000000000) hp29 hs29 (by norm_num)
  have hS29 : (-7109618249/2000000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (-17277990399/5000000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (8266888637/5000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (17564079349/10000000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (2828387/16777216) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (2866221/16777216) := rpow_mid 30 (by norm_num) rp155 rp156 h1 h2
  have hx30 : (4262511/1048576) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (4279697/1048576) := imul_nn (4262511/1048576) (4279697/1048576) hT hL30 (by norm_num)
  have hd30 := dtrig _ (4171/1024) (8593/1048576) (by norm_num) hx30
  have hc30 : (-188465049/312500000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-2949567769/5000000000) := cos_encl2 _ (4171/1024) (isub (-188465049/312500000) (-2949567769/5000000000) (imul_py (-5965108703/10000000000) (-5964908403/10000000000) pt185.1 hd30.1 (by norm_num)) (imul_nx (-13154573/2000000000) (13154573/2000000000) pt185.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30 : (-4037466791/5000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-7976896861/10000000000) := sin_encl2 _ (4171/1024) (iadd (-4037466791/5000000000) (-7976896861/10000000000) (imul_py (-8026049973/10000000000) (-802578047/1000000000) pt185.2 hd30.1 (by norm_num)) (imul_nx (-48883609/10000000000) (48883609/10000000000) pt185.1 hd30.2 (by norm_num)) (by norm_num))
  have hr30 : (-515158159/5000000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-497252889/5000000000) := imul_px (-515158159/5000000000) (-497252889/5000000000) hp30 hc30 (by norm_num)
  have hi30 : (-43110073/312500000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-168098147/1250000000) := imul_px (-43110073/312500000) (-168098147/1250000000) hp30 hs30 (by norm_num)
  have hS30 : (-36578407563/10000000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-2221905411/625000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (7577127469/5000000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (16219294173/10000000000) := SI_step 29 hI29 hi30 (by norm_num)
  have hL31 := logb31
  have hp31 : (2780257/16777216) ≤ (((31:ℕ)):ℝ)^(-σ) ∧ (((31:ℕ)):ℝ)^(-σ) ≤ (2817807/16777216) := rpow_mid 31 (by norm_num) rp193 rp194 h1 h2
  have hx31 : (4304077/1048576) ≤ t * Real.log (((31:ℕ)):ℝ) ∧ t * Real.log (((31:ℕ)):ℝ) ≤ (4321075/1048576) := imul_nn (4304077/1048576) (4321075/1048576) hT hL31 (by norm_num)
  have hd31 := dtrig _ (8423/2048) (8499/1048576) (by norm_num) hx31
  have hc31 : (-1427501061/2500000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ≤ (-278799521/500000000) := cos_encl2 _ (8423/2048) (isub (-1427501061/2500000000) (-278799521/500000000) (imul_py (-2821545007/5000000000) (-112858093/200000000) pt186.1 hd31.1 (by norm_num)) (imul_nx (-6691423/1000000000) (6691423/1000000000) pt186.2 hd31.2 (by norm_num)) (by norm_num))
  have hs31 : (-415068769/500000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ≤ (-8209626571/10000000000) := sin_encl2 _ (8423/2048) (iadd (-415068769/500000000) (-8209626571/10000000000) (imul_py (-4127818283/5000000000) (-1651073077/2000000000) pt186.2 hd31.1 (by norm_num)) (imul_nx (-22869407/5000000000) (22869407/5000000000) pt186.1 hd31.2 (by norm_num)) (by norm_num))
  have hr31 : (-959020253/10000000000) ≤ rr 31 σ t ∧ rr 31 σ t ≤ (-184806423/2000000000) := imul_px (-959020253/10000000000) (-184806423/2000000000) hp31 hc31 (by norm_num)
  have hi31 : (-1394252399/10000000000) ≤ ii 31 σ t ∧ ii 31 σ t ≤ (-340117093/2500000000) := imul_px (-1394252399/10000000000) (-340117093/2500000000) hp31 hs31 (by norm_num)
  have hS31 : (-4692178477/1250000000) ≤ SR 31 σ t ∧ SR 31 σ t ≤ (-36474518691/10000000000) := SR_step 30 hS30 hr31 (by norm_num)
  have hI31 : (13760002539/10000000000) ≤ SI 31 σ t ∧ SI 31 σ t ≤ (14858825801/10000000000) := SI_step 30 hI30 hi31 (by norm_num)
  have e1 := imul_nx (17382387813/10000000000) (18035561021/10000000000) hM hS31 (by norm_num)
  have e2 := imul_nn (8223751517/5000000000) (8915295481/5000000000) hT hI31 (by norm_num)
  have e3 := icmul (-29729627843/10000000000) (-5728999113/2000000000) (((31:ℕ)):ℝ) (by positivity) hr31 (by norm_num)
  have hPR : (1025065751/2500000000) ≤ PRe 31 σ t ∧ PRe 31 σ t ≤ (3610578209/5000000000) := iadd (1025065751/2500000000) (3610578209/5000000000) (iadd (33829890847/10000000000) (35866151983/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-2252245669/500000000) (-21799224061/5000000000) hT hS31 (by norm_num)
  have f2 := imul_py (-356960073/500000000) (-6557501209/10000000000) hM hI31 (by norm_num)
  have f3 := icmul (-43221824369/10000000000) (-10543629883/2500000000) (((31:ℕ)):ℝ) (by positivity) hi31 (by norm_num)
  have hPI : (3687107361/10000000000) ≤ PIm 31 σ t ∧ PIm 31 σ t ≤ (6762577707/10000000000) := isub (3687107361/10000000000) (6762577707/10000000000) (isub (-38487412171/10000000000) (-18229623331/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1025065751/2500000000)^2 ≤ PRe 31 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3687107361/10000000000)^2 ≤ PIm 31 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 31 σ t (133/256) (67/128) (6/5) (2817807/16777216) (1025065751/2500000000) (3687107361/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp31.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx4 (σ t : ℝ) (h1 : (67/128) ≤ σ) (h2 : σ ≤ (135/256)) (h3 : (381/320) ≤ t) (h4 : t ≤ (153/128)) : ZC σ t := by
  refine ⟨26, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (381/320) ≤ t ∧ t ≤ (153/128) := ⟨h3, h4⟩
  have hM : (-61/128) ≤ σ - 1 ∧ σ - 1 ≤ (-121/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5820275/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2918029/4194304) := rpow_mid 2 (by norm_num) rp195 rp196 h1 h2
  have hx2 : (864857/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (868775/1048576) := imul_nn (864857/1048576) (868775/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1693/2048) (1959/1048576) (by norm_num) hx2
  have hc2 : (6759609647/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (6787109873/10000000000) := cos_encl2 _ (1693/2048) (isub (6759609647/10000000000) (6787109873/10000000000) (imul_nn (6773353849/10000000000) (6773365671/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-6872101/5000000000) (6872101/5000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3672032817/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (921173391/1250000000) := sin_encl2 _ (1693/2048) (iadd (3672032817/5000000000) (921173391/1250000000) (imul_nn (7356719961/10000000000) (7356732801/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-12654327/10000000000) (12654327/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4690025691/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (472187601/1000000000) := imul_nn (4690025691/10000000000) (472187601/1000000000) hp2 hc2 (by norm_num)
  have hi2 : (1273884821/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (205078939/400000000) := imul_nn (1273884821/2500000000) (205078939/400000000) hp2 hs2 (by norm_num)
  have hS2 : (14690025691/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1472187601/1000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1273884821/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (205078939/400000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (2349919/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4720053/8388608) := rpow_mid 3 (by norm_num) rp197 rp198 h1 h2
  have hx3 : (1371441/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1376975/1048576) := imul_nn (1371441/1048576) (1376975/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (671/512) (2767/1048576) (by norm_num) hx3
  have hc3 : (2547707587/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1299357843/5000000000) := cos_encl2 _ (671/512) (isub (2547707587/10000000000) (1299357843/5000000000) (imul_nn (643301789/2500000000) (2573216117/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-25499569/10000000000) (25499569/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1207054287/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2417512109/2500000000) := sin_encl2 _ (671/512) (iadd (1207054287/1250000000) (2417512109/2500000000) (imul_nn (9663224543/10000000000) (9663258189/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-6790247/10000000000) (6790247/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (356847433/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1462230179/10000000000) := imul_nn (356847433/2500000000) (1462230179/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2705077937/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1360271607/2500000000) := imul_nn (2705077937/5000000000) (1360271607/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (16117415423/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16184106189/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (5252847579/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10568059903/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (4038287/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4060217/8388608) := rpow_mid 4 (by norm_num) rp199 rp200 h1 h2
  have hx4 : (865367/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (868777/524288) := imul_nn (865367/524288) (868777/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3387/2048) (1705/524288) (by norm_num) hx4
  have hc4 : (-215394477/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-398378451/5000000000) := cos_encl2 _ (3387/2048) (isub (-215394477/2500000000) (-398378451/5000000000) (imul_py (-414584799/5000000000) (-207291303/2500000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-3240831/1000000000) (3240831/1000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4981407709/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2492065271/2500000000) := sin_encl2 _ (3387/2048) (iadd (4981407709/5000000000) (2492065271/2500000000) (imul_nn (4982755951/5000000000) (49827823/50000000) pt6.2 hd4.1 (by norm_num)) (imul_nx (-674121/2500000000) (674121/2500000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-83403427/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-383559827/10000000000) := imul_px (-83403427/2000000000) (-383559827/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (959222507/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (482479371/1000000000) := imul_nn (959222507/2000000000) (482479371/1000000000) hp4 hs4 (by norm_num)
  have hS4 : (981274893/625000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (7900273181/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (15301807693/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (15392853613/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1794991/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7225251/16777216) := rpow_mid 5 (by norm_num) rp201 rp202 h1 h2
  have hx5 : (2009137/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2017231/1048576) := imul_nn (2009137/1048576) (2017231/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (983/512) (4047/1048576) (by norm_num) hx5
  have hc5 : (-3457029241/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-423058761/1250000000) := cos_encl2 _ (983/512) (isub (-3457029241/10000000000) (-423058761/1250000000) (imul_py (-855190601/2500000000) (-136829477/400000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-36266837/10000000000) (36266837/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2345862381/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4704962257/5000000000) := sin_encl2 _ (983/512) (iadd (2345862381/2500000000) (4704962257/5000000000) (imul_nn (375866081/400000000) (9396722013/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-13202501/10000000000) (13202501/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-744399547/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1448415123/10000000000) := imul_px (-744399547/5000000000) (-1448415123/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (2007866793/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2026232079/5000000000) := imul_nn (2007866793/5000000000) (2026232079/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (7105799597/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (14352131239/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (19317541279/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19445317771/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3260893/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6567597/16777216) := rpow_mid 6 (by norm_num) rp203 rp204 h1 h2
  have hx6 : (2236941/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2246131/1048576) := imul_nn (2236941/1048576) (2246131/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (2189/1024) (4595/1048576) (by norm_num) hx6
  have hc6 : (-1351788373/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1333292293/2500000000) := cos_encl2 _ (2189/1024) (isub (-1351788373/2500000000) (-1333292293/2500000000) (imul_py (-2685093557/5000000000) (-107402711/200000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-18483189/5000000000) (18483189/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4206044719/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (8459236189/10000000000) := sin_encl2 _ (2189/1024) (iadd (4206044719/5000000000) (8459236189/10000000000) (imul_nn (1687124463/2000000000) (527231457/625000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-23532877/10000000000) (23532877/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-2116680447/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-51828903/250000000) := imul_px (-2116680447/10000000000) (-51828903/250000000) hp6 hc6 (by norm_num)
  have hi6 : (3270020909/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3311446561/10000000000) := imul_nn (3270020909/10000000000) (3311446561/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (12094918747/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (12278975119/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (5646890547/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (5689191083/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6012603/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6058485/16777216) := rpow_mid 7 (by norm_num) rp205 rp206 h1 h2
  have hx7 : (1214569/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1219479/524288) := imul_nn (1214569/524288) (1219479/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2377/1024) (2455/524288) (by norm_num) hx7
  have hc7 : (-1370847593/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1357134279/2000000000) := cos_encl2 _ (2377/1024) (isub (-1370847593/2000000000) (-1357134279/2000000000) (imul_py (-1363998413/2000000000) (-1363983459/2000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-342459/100000000) (342459/100000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (1820378513/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (459091501/625000000) := sin_encl2 _ (2377/1024) (iadd (1820378513/2500000000) (459091501/625000000) (imul_nn (457090559/625000000) (1828382281/2500000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-7983723/2500000000) (7983723/2500000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-618790059/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-151990161/625000000) := imul_px (-618790059/2500000000) (-151990161/625000000) hp7 hc7 (by norm_num)
  have hi7 : (652385551/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (663137191/2500000000) := imul_nn (652385551/2500000000) (663137191/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (9619758511/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (9847132543/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3149638049/1250000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3176164137/1250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5603777/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2824743/8388608) := rpow_mid 8 (by norm_num) rp207 rp208 h1 h2
  have hx8 : (2595597/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2606323/1048576) := imul_nn (2595597/1048576) (2606323/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (635/256) (5363/1048576) (by norm_num) hx8
  have hc8 : (-7924430077/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-982689957/1250000000) := cos_encl2 _ (635/256) (isub (-7924430077/10000000000) (-982689957/1250000000) (imul_py (-1578605297/2000000000) (-493307703/625000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-3925449/1250000000) (3925449/1250000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (6099593767/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (3090206359/5000000000) := sin_encl2 _ (635/256) (iadd (6099593767/10000000000) (3090206359/5000000000) (imul_nn (383747693/625000000) (6140043397/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-40369321/10000000000) (40369321/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1334218883/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1312917561/5000000000) := imul_px (-1334218883/5000000000) (-1312917561/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (509333063/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (65036407/312500000) := imul_nn (509333063/2500000000) (65036407/312500000) hp8 hs8 (by norm_num)
  have hS8 : (1390264149/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (7221297421/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (6808609161/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (687261953/250000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5266303/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5311703/16777216) := rpow_mid 9 (by norm_num) rp209 rp210 h1 h2
  have hx9 : (2742883/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2753949/1048576) := imul_nn (2742883/1048576) (2753949/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (671/256) (5533/1048576) (by norm_num) hx9
  have hc9 : (-8701953383/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1729869873/2000000000) := cos_encl2 _ (671/256) (isub (-8701953383/10000000000) (-1729869873/2000000000) (imul_py (-1735142353/2000000000) (-8675590983/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-13120809/5000000000) (13120809/5000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (98545643/200000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (313681831/625000000) := sin_encl2 _ (671/256) (iadd (98545643/200000000) (313681831/625000000) (imul_nn (994612221/2000000000) (4973130341/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-9155791/2000000000) (9155791/2000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2755057329/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1357498601/5000000000) := imul_px (-2755057329/10000000000) (-1357498601/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (1546654747/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1588997577/10000000000) := imul_nn (1546654747/10000000000) (1588997577/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (524532927/1250000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (4506300219/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (28781091391/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (29079475697/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4981681/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (628337/2097152) := rpow_mid 10 (by norm_num) rp211 rp212 h1 h2
  have hx10 : (2874687/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2886337/1048576) := imul_nn (2874687/1048576) (2886337/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (2813/1024) (5825/1048576) (by norm_num) hx10
  have hc10 : (-2313288713/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-368412321/400000000) := cos_encl2 _ (2813/1024) (isub (-2313288713/2500000000) (-368412321/400000000) (imul_py (-4615901331/5000000000) (-1846332043/2000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-2135219/1000000000) (2135219/1000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (3792329289/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (15579827/40000000) := sin_encl2 _ (2813/1024) (iadd (3792329289/10000000000) (15579827/40000000) (imul_nn (768722673/2000000000) (1921836337/5000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-12821019/2500000000) (12821019/2500000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-346547339/1250000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-1367414489/5000000000) := imul_px (-346547339/1250000000) (-1367414489/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (225212273/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (233397049/2000000000) := imul_nn (225212273/2000000000) (233397049/2000000000) hp10 hs10 (by norm_num)
  have hS10 : (44496397/312500000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1771471241/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (7476788189/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (15123230471/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1184371/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (597759/2097152) := rpow_mid 11 (by norm_num) rp213 rp214 h1 h2
  have hx11 : (1496839/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1502969/524288) := imul_nn (1496839/524288) (1502969/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5859/2048) (3065/524288) (by norm_num) hx11
  have hc11 : (-1203083667/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-9592108929/10000000000) := cos_encl2 _ (5859/2048) (isub (-1203083667/1250000000) (-9592108929/10000000000) (imul_py (-2402117807/2500000000) (-9608307037/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-4049527/2500000000) (4049527/2500000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (2714571923/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (706740493/2500000000) := sin_encl2 _ (5859/2048) (iadd (2714571923/10000000000) (706740493/2500000000) (imul_nn (2770743273/10000000000) (1385395311/5000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-1123427/200000000) (1123427/200000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-137167757/500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2708581839/10000000000) := imul_px (-137167757/500000000) (-2708581839/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (766530099/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (805779439/10000000000) := imul_nn (766530099/10000000000) (805779439/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (-329867609/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (-468555299/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (6134736571/2000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (31052240381/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4525017/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2284579/8388608) := rpow_mid 12 (by norm_num) rp215 rp216 h1 h2
  have hx12 : (3102181/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (3114523/1048576) := imul_nn (3102181/1048576) (3114523/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (6071/2048) (6171/1048576) (by norm_num) hx12
  have hc12 : (-4926860867/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4916399531/5000000000) := cos_encl2 _ (6071/2048) (isub (-4926860867/5000000000) (-4916399531/5000000000) (imul_py (-9843345629/10000000000) (-9843175167/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-2075221/2000000000) (2075221/2000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (426286827/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (910518233/5000000000) := sin_encl2 _ (6071/2048) (iadd (426286827/2500000000) (910518233/5000000000) (imul_nn (88153831/500000000) (881553577/5000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-1810291/312500000) (1810291/312500000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-167724533/625000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-663006051/2500000000) := imul_px (-167724533/625000000) (-663006051/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (459898743/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (495946607/10000000000) := imul_nn (459898743/10000000000) (495946607/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-1000765741/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-1794567401/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (15566790799/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (7887046747/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (2168995/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2190839/8388608) := rpow_mid 13 (by norm_num) rp217 rp218 h1 h2
  have hx13 : (1601119/524288) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1607585/524288) := imul_nn (1601119/524288) (1607585/524288) hT hL13 (by norm_num)
  have hd13 := dtrig _ (6267/2048) (3233/524288) (by norm_num) hx13
  have hc13 : (-9971801591/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1992313541/2000000000) := cos_encl2 _ (6267/2048) (isub (-9971801591/10000000000) (-1992313541/2000000000) (imul_py (-2491694849/2500000000) (-99665899/100000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-1004439/2000000000) (1004439/2000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (150592463/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (875897257/10000000000) := sin_encl2 _ (6267/2048) (iadd (150592463/2000000000) (875897257/10000000000) (imul_nn (814422043/10000000000) (814437529/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-3841233/625000000) (3841233/625000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-104172763/400000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-643926577/2500000000) := imul_px (-104172763/400000000) (-643926577/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (194689213/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (228756651/10000000000) := imul_nn (194689213/10000000000) (228756651/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-6607382039/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-616484111/1000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (31328270811/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (31776943639/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2085865/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4214963/16777216) := rpow_mid 14 (by norm_num) rp219 rp220 h1 h2
  have hx14 : (3294759/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3307993/1048576) := imul_nn (3294759/1048576) (3307993/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (403/128) (6617/1048576) (by norm_num) hx14
  have hc14 : (-10000197681/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1249891837/1250000000) := cos_encl2 _ (403/128) (isub (-10000197681/10000000000) (-1249891837/1250000000) (imul_py (-4999882871/5000000000) (-1999913327/2000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-431939/10000000000) (431939/10000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (-65775541/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-2671707/5000000000) := sin_encl2 _ (403/128) (iadd (-65775541/5000000000) (-2671707/5000000000) (imul_py (-6844793/1000000000) (-34223283/5000000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-3943947/625000000) (3943947/625000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-628090847/2500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-497265937/2000000000) := imul_px (-628090847/2500000000) (-497265937/2000000000) hp14 hc14 (by norm_num)
  have hi14 : (-33049759/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1328663/10000000000) := imul_px (-33049759/10000000000) (-1328663/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-9119745427/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-1730234159/2000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (7823805263/2500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (31030874/9765625) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (2011339/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2032731/8388608) := rpow_mid 15 (by norm_num) rp221 rp222 h1 h2
  have hx15 : (1690289/524288) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1697103/524288) := imul_nn (1690289/524288) (1697103/524288) hT hL15 (by norm_num)
  have hd15 := dtrig _ (827/256) (3407/524288) (by norm_num) hx15
  have hc15 : (-622893691/625000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-995455301/1000000000) := cos_encl2 _ (827/256) (isub (-622893691/625000000) (-995455301/1000000000) (imul_py (-2490132797/2500000000) (-4980160439/5000000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-1441967/2500000000) (1441967/2500000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (-476159133/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-3291383/40000000) := sin_encl2 _ (827/256) (iadd (-476159133/5000000000) (-3291383/40000000) (imul_py (-887591379/10000000000) (-887572637/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_nx (-64726887/10000000000) (64726887/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-2415037757/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-1193403047/5000000000) := imul_px (-2415037757/10000000000) (-1193403047/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (-230766161/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-98646983/5000000000) := imul_px (-230766161/10000000000) (-98646983/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (-720923949/625000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-11037976889/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (31064454891/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (3157832101/1000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (1944037/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3930417/16777216) := rpow_mid 16 (by norm_num) rp223 rp224 h1 h2
  have hx16 : (865367/262144) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (868777/262144) := imul_nn (865367/262144) (868777/262144) hT hL16 (by norm_num)
  have hd16 := dtrig _ (3387/1024) (1705/262144) (by norm_num) hx16
  have hc16 : (-197464887/200000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-1970307631/2000000000) := cos_encl2 _ (3387/1024) (isub (-197464887/200000000) (-1970307631/2000000000) (imul_py (-2465623889/2500000000) (-9862286949/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_nx (-5374397/5000000000) (5374397/5000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-1716774889/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-397111857/2500000000) := sin_encl2 _ (3387/1024) (iadd (-1716774889/10000000000) (-397111857/2500000000) (imul_py (-1652628637/10000000000) (-20657421/125000000) pt42.2 hd16.1 (by norm_num)) (imul_nx (-16036563/2500000000) (16036563/2500000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-462603181/2000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-2283067069/10000000000) := imul_px (-462603181/2000000000) (-2283067069/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (-201095379/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-184059177/5000000000) := imul_px (-201095379/5000000000) (-184059177/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (-13847799089/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-6660521979/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (30662264133/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (975318833/312500000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (1882869/8388608) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1903825/8388608) := rpow_mid 17 (by norm_num) rp225 rp226 h1 h2
  have hx17 : (1768523/524288) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (1775541/524288) := imul_nn (1768523/524288) (1775541/524288) hT hL17 (by norm_num)
  have hd17 := dtrig _ (3461/1024) (3509/524288) (by norm_num) hx17
  have hc17 : (-9733227871/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-9701414253/10000000000) := cos_encl2 _ (3461/1024) (isub (-9733227871/10000000000) (-9701414253/10000000000) (imul_py (-1943485977/2000000000) (-9717212239/10000000000) pt45.1 hd17.1 (by norm_num)) (imul_nx (-7898993/5000000000) (7898993/5000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-606363029/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-2295323939/10000000000) := sin_encl2 _ (3461/1024) (iadd (-606363029/2500000000) (-2295323939/10000000000) (imul_py (-1180207231/5000000000) (-2360361593/10000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-32518827/5000000000) (32518827/5000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-441798271/2000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-34023993/156250000) := imul_px (-441798271/2000000000) (-34023993/156250000) hp17 hc17 (by norm_num)
  have hi17 : (-4300509/78125000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-257599013/5000000000) := imul_px (-4300509/78125000) (-257599013/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (-4014197611/2500000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-1549857951/1000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (30111798981/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3069500463/1000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (913481/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3695417/16777216) := rpow_mid 18 (by norm_num) rp227 rp228 h1 h2
  have hx18 : (3608515/1048576) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (3622973/1048576) := imul_nn (3608515/1048576) (3622973/1048576) hT hL18 (by norm_num)
  have hd18 := dtrig _ (3531/1024) (7229/1048576) (by norm_num) hx18
  have hc18 : (-1910862821/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-2378116391/2500000000) := cos_encl2 _ (3531/1024) (isub (-1910862821/2000000000) (-2378116391/2500000000) (imul_py (-4766751557/5000000000) (-1906655311/2000000000) pt48.1 hd18.1 (by norm_num)) (imul_nx (-20810991/10000000000) (20810991/10000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-771096681/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-738216229/2500000000) := sin_encl2 _ (3531/1024) (iadd (-771096681/2500000000) (-738216229/2500000000) (imul_py (-3018661689/10000000000) (-3018589951/10000000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-13145007/2000000000) (13145007/2000000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-2104471611/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-414345577/2000000000) := imul_px (-2104471611/10000000000) (-414345577/2000000000) hp18 hc18 (by norm_num)
  have hi18 : (-169844853/2500000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-80388367/1250000000) := imul_px (-169844853/2500000000) (-80388367/1250000000) hp18 hs18 (by norm_num)
  have hS18 : (-3632252411/2000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-3514061479/2000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (29432419569/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (15025948847/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1775607/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (898075/4194304) := rpow_mid 19 (by norm_num) rp229 rp230 h1 h2
  have hx19 : (229751/65536) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (230665/65536) := imul_nn (229751/65536) (230665/65536) hT hL19 (by norm_num)
  have hd19 := dtrig _ (3597/1024) (457/65536) (by norm_num) hx19
  have hc19 : (-4672284243/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9293765741/10000000000) := cos_encl2 _ (3597/1024) (isub (-4672284243/5000000000) (-9293765741/10000000000) (imul_py (-1863856081/2000000000) (-4659526911/5000000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-25288081/10000000000) (25288081/10000000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-3691418337/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-3561358511/10000000000) := sin_encl2 _ (3597/1024) (iadd (-3691418337/10000000000) (-3561358511/10000000000) (imul_py (-362643251/1000000000) (-1813172169/5000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-64985827/10000000000) (64985827/10000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-500209531/2500000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1967200697/10000000000) := imul_px (-500209531/2500000000) (-1967200697/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-395199123/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-47114291/625000000) := imul_px (-395199123/5000000000) (-47114291/625000000) hp19 hs19 (by norm_num)
  have hS19 : (-20162100179/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-4884377023/2500000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (28642021323/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (14649034519/5000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (864111/4194304) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1748567/8388608) := rpow_mid 20 (by norm_num) rp231 rp232 h1 h2
  have hx20 : (3739877/1048576) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (3754779/1048576) := imul_nn (3739877/1048576) (3754779/1048576) hT hL20 (by norm_num)
  have hd20 := dtrig _ (7319/2048) (7451/1048576) (by norm_num) hx20
  have hc20 : (-9110484939/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-1131341927/1250000000) := cos_encl2 _ (7319/2048) (isub (-9110484939/10000000000) (-1131341927/1250000000) (imul_py (-4540362403/5000000000) (-9080495549/10000000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-29760133/10000000000) (29760133/10000000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-850531311/2000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-1030874673/2500000000) := sin_encl2 _ (7319/2048) (iadd (-850531311/2000000000) (-1030874673/2500000000) (imul_py (-1047032623/2500000000) (-837604951/2000000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-64526063/10000000000) (64526063/10000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-1899038949/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1864633567/10000000000) := imul_px (-1899038949/10000000000) (-1864633567/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-110805853/1250000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-424761841/5000000000) := imul_px (-110805853/1250000000) (-424761841/5000000000) hp20 hs20 (by norm_num)
  have hS20 : (-2757642391/1250000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-21402141659/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (27755574499/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (7112136339/2500000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3368647/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3408953/16777216) := rpow_mid 21 (by norm_num) rp233 rp234 h1 h2
  have hx21 : (950145/262144) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (953983/262144) := imul_nn (950145/262144) (953983/262144) hT hL21 (by norm_num)
  have hd21 := dtrig _ (3719/1024) (1919/262144) (by norm_num) hx21
  have hc21 : (-4428325399/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4393739777/5000000000) := cos_encl2 _ (3719/1024) (isub (-4428325399/5000000000) (-4393739777/5000000000) (imul_py (-1102772921/1250000000) (-1102743373/1250000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-3446743/1000000000) (3446743/1000000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-37288963/78125000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4643697211/10000000000) := sin_encl2 _ (3719/1024) (iadd (-37288963/78125000) (-4643697211/10000000000) (imul_py (-4708405317/10000000000) (-2354139579/5000000000) pt57.2 hd21.1 (by norm_num)) (imul_nx (-64581947/10000000000) (64581947/10000000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-1799577851/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-70576469/400000000) := imul_px (-1799577851/10000000000) (-70576469/400000000) hp21 hc21 (by norm_num)
  have hi21 : (-38792823/400000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-233098517/2500000000) := imul_px (-38792823/400000000) (-233098517/2500000000) hp21 hs21 (by norm_num)
  have hS21 : (-23860716979/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-2895819173/1250000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (6696438481/2500000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (3439518911/1250000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (821753/4194304) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3326947/16777216) := rpow_mid 22 (by norm_num) rp235 rp236 h1 h2
  have hx22 : (3859009/1048576) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (3874239/1048576) := imul_nn (3859009/1048576) (3874239/1048576) hT hL22 (by norm_num)
  have hd22 := dtrig _ (59/16) (7615/1048576) (by norm_num) hx22
  have hc22 : (-8584270587/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-8508635121/10000000000) := cos_encl2 _ (59/16) (isub (-8584270587/10000000000) (-8508635121/10000000000) (imul_py (-8546565541/10000000000) (-8546340167/10000000000) pt60.1 hd22.1 (by norm_num)) (imul_nx (-18852523/5000000000) (18852523/5000000000) pt60.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-5254004861/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-51297337/100000000) := sin_encl2 _ (59/16) (iadd (-5254004861/10000000000) (-51297337/100000000) (imul_py (-5191937737/10000000000) (-648975103/1250000000) pt60.2 hd22.1 (by norm_num)) (imul_nx (-15516781/2500000000) (15516781/2500000000) pt60.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-425568421/2500000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-333404371/2000000000) := imul_px (-425568421/2500000000) (-333404371/2000000000) hp22 hc22 (by norm_num)
  have hi22 : (-208375403/2000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1005023493/10000000000) := imul_px (-208375403/2000000000) (-1005023493/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-25562990663/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-24833575239/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (25743876909/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (5302225559/2000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (401357/2097152) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1625215/8388608) := rpow_mid 23 (by norm_num) rp237 rp238 h1 h2
  have hx23 : (3914541/1048576) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (3930323/1048576) := imul_nn (3914541/1048576) (3930323/1048576) hT hL23 (by norm_num)
  have hd23 := dtrig _ (7661/2048) (7891/1048576) (by norm_num) hx23
  have hc23 : (-4150351601/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-4107796877/5000000000) := cos_encl2 _ (7661/2048) (isub (-4150351601/5000000000) (-4107796877/5000000000) (imul_py (-41291327/50000000) (-2064507889/2500000000) pt63.1 hd23.1 (by norm_num)) (imul_nx (-21218901/5000000000) (21218901/5000000000) pt63.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-1425347329/2500000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-5576935403/10000000000) := sin_encl2 _ (7661/2048) (iadd (-1425347329/2500000000) (-5576935403/10000000000) (imul_py (-5639242201/10000000000) (-2819541259/5000000000) pt63.2 hd23.1 (by norm_num)) (imul_nx (-12429423/2000000000) (12429423/2000000000) pt63.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-1608184261/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-1572316199/10000000000) := imul_px (-1608184261/10000000000) (-1572316199/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-1104591303/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-266831167/2500000000) := imul_px (-1104591303/10000000000) (-266831167/2500000000) hp23 hs23 (by norm_num)
  have hS23 : (-6792793731/2500000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-13202945719/5000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (12319642803/5000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (25443803127/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (784899/4194304) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (794705/4194304) := rpow_mid 24 (by norm_num) rp239 rp240 h1 h2
  have hx24 : (3967675/1048576) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (3983685/1048576) := imul_nn (3967675/1048576) (3983685/1048576) hT hL24 (by norm_num)
  have hd24 := dtrig _ (7765/2048) (8005/1048576) (by norm_num) hx24
  have hc24 : (-2001892641/2500000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (-24734211/31250000) := cos_encl2 _ (7765/2048) (isub (-2001892641/2500000000) (-24734211/31250000) (imul_py (-7961375041/10000000000) (-7961143043/10000000000) pt66.1 hd24.1 (by norm_num)) (imul_nx (-46195523/10000000000) (46195523/10000000000) pt66.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24 : (-1222387193/2000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (-5990202763/10000000000) := sin_encl2 _ (7765/2048) (iadd (-1222387193/2000000000) (-5990202763/10000000000) (imul_py (-6051157531/10000000000) (-6050981197/10000000000) pt66.2 hd24.1 (by norm_num)) (imul_nx (-30389217/5000000000) (30389217/5000000000) pt66.1 hd24.2 (by norm_num)) (by norm_num))
  have hr24 : (-1517213909/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (-74057989/500000000) := imul_px (-1517213909/10000000000) (-74057989/500000000) hp24 hc24 (by norm_num)
  have hi24 : (-579021701/5000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (-140121703/1250000000) := imul_px (-579021701/5000000000) (-140121703/1250000000) hp24 hs24 (by norm_num)
  have hS24 : (-28688388833/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (-13943525609/5000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (5870310551/2500000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (24322829503/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (768183/4194304) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (48619/262144) := rpow_mid 25 (by norm_num) rp241 rp242 h1 h2
  have hx25 : (2009137/524288) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (2017231/524288) := imul_nn (2009137/524288) (2017231/524288) hT hL25 (by norm_num)
  have hd25 := dtrig _ (983/256) (4047/524288) (by norm_num) hx25
  have hc25 : (-7709301009/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (-1902456157/2500000000) := cos_encl2 _ (983/256) (isub (-7709301009/10000000000) (-1902456157/2500000000) (imul_py (-7659676917/10000000000) (-95743109/125000000) pt69.1 hd25.1 (by norm_num)) (imul_nx (-12406023/2500000000) (12406023/2500000000) pt69.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25 : (-6487916027/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (-1592368449/2500000000) := sin_encl2 _ (983/256) (iadd (-6487916027/10000000000) (-1592368449/2500000000) (imul_py (-257151627/400000000) (-1607149787/2500000000) pt69.2 hd25.1 (by norm_num)) (imul_nx (-7390669/1250000000) (7390669/1250000000) pt69.1 hd25.2 (by norm_num)) (by norm_num))
  have hr25 : (-142981913/1000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (-696866263/5000000000) := imul_px (-142981913/1000000000) (-696866263/5000000000) hp25 hc25 (by norm_num)
  have hi25 : (-601646403/5000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (-1166563389/10000000000) := imul_px (-601646403/5000000000) (-1166563389/10000000000) hp25 hs25 (by norm_num)
  have hS25 : (-30118207963/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (-228756123/78125000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (11138974699/5000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (11578133057/5000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (376229/2097152) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (3048387/16777216) := rpow_mid 26 (by norm_num) rp243 rp244 h1 h2
  have hx26 : (4067419/1048576) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (4083621/1048576) := imul_nn (4067419/1048576) (4083621/1048576) hT hL26 (by norm_num)
  have hd26 := dtrig _ (995/256) (8101/1048576) (by norm_num) hx26
  have hc26 : (-7402409403/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-3648709691/5000000000) := cos_encl2 _ (995/256) (isub (-7402409403/10000000000) (-3648709691/5000000000) (imul_py (-1837506017/2500000000) (-7349804717/10000000000) pt72.1 hd26.1 (by norm_num)) (imul_nx (-10477067/2000000000) (10477067/2000000000) pt72.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26 : (-6837429167/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (-420228651/625000000) := sin_encl2 _ (995/256) (iadd (-6837429167/10000000000) (-420228651/625000000) (imul_py (-6780644971/10000000000) (-1695110653/2500000000) pt72.2 hd26.1 (by norm_num)) (imul_nx (-14196049/2500000000) (14196049/2500000000) pt72.1 hd26.2 (by norm_num)) (by norm_num))
  have hr26 : (-336250791/2500000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-1309156797/10000000000) := imul_px (-336250791/2500000000) (-1309156797/10000000000) hp26 hc26 (by norm_num)
  have hi26 : (-1242347371/10000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (-1206224099/10000000000) := imul_px (-1242347371/10000000000) (-1206224099/10000000000) hp26 hs26 (by norm_num)
  have hS26 : (-31463211127/10000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (-30589940541/10000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (21035602027/10000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (4390008403/2000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have e1 := imul_nx (14458526583/10000000000) (14994186553/10000000000) hM hS26 (by norm_num)
  have e2 := imul_nn (25045513663/10000000000) (26237159597/10000000000) hT hI26 (by norm_num)
  have e3 := icmul (-4371260283/1250000000) (-17019038361/5000000000) (((26:ℕ)):ℝ) (by positivity) hr26 (by norm_num)
  have hPR : (2266978991/5000000000) ≤ PRe 26 σ t ∧ PRe 26 σ t ≤ (1798317357/2500000000) := iadd (2266978991/5000000000) (1798317357/2500000000) (iadd (19752020123/5000000000) (824626923/200000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-37608369551/10000000000) (-9105286989/2500000000) hT hS26 (by norm_num)
  have f2 := imul_py (-5230283449/5000000000) (-994260877/1000000000) hM hI26 (by norm_num)
  have f3 := icmul (-16150515823/5000000000) (-15680913287/5000000000) (((26:ℕ)):ℝ) (by positivity) hi26 (by norm_num)
  have hPI : (3696065793/10000000000) ≤ PIm 26 σ t ∧ PIm 26 σ t ≤ (1585112647/2500000000) := isub (3696065793/10000000000) (1585112647/2500000000) (isub (-27665760781/10000000000) (-12980290529/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (2266978991/5000000000)^2 ≤ PRe 26 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3696065793/10000000000)^2 ≤ PIm 26 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 26 σ t (67/128) (135/256) (153/128) (3048387/16777216) (2266978991/5000000000) (3696065793/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp26.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx5 (σ t : ℝ) (h1 : (135/256) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (381/320) ≤ t) (h4 : t ≤ (153/128)) : ZC σ t := by
  refine ⟨23, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (381/320) ≤ t ∧ t ≤ (153/128) := ⟨h3, h4⟩
  have hM : (-121/256) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11640555/16777216) := rpow_mid 2 (by norm_num) rp245 rp246 h1 h2
  have hx2 : (864857/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (868775/1048576) := imul_nn (864857/1048576) (868775/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1693/2048) (1959/1048576) (by norm_num) hx2
  have hc2 : (6759609647/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (6787109873/10000000000) := cos_encl2 _ (1693/2048) (isub (6759609647/10000000000) (6787109873/10000000000) (imul_nn (6773353849/10000000000) (6773365671/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-6872101/5000000000) (6872101/5000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3672032817/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (921173391/1250000000) := sin_encl2 _ (1693/2048) (iadd (3672032817/5000000000) (921173391/1250000000) (imul_nn (7356719961/10000000000) (7356732801/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-12654327/10000000000) (12654327/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1169336071/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (235455411/500000000) := imul_nn (1169336071/2500000000) (235455411/500000000) hp2 hc2 (by norm_num)
  have hi2 : (1270440351/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1022622063/2000000000) := imul_nn (1270440351/2500000000) (1022622063/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (3669336071/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (735455411/500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1270440351/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1022622063/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9399681/16777216) := rpow_mid 3 (by norm_num) rp247 rp248 h1 h2
  have hx3 : (1371441/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1376975/1048576) := imul_nn (1371441/1048576) (1376975/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (671/512) (2767/1048576) (by norm_num) hx3
  have hc3 : (2547707587/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1299357843/5000000000) := cos_encl2 _ (671/512) (isub (2547707587/10000000000) (1299357843/5000000000) (imul_nn (643301789/2500000000) (2573216117/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-25499569/10000000000) (25499569/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1207054287/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2417512109/2500000000) := sin_encl2 _ (671/512) (iadd (1207054287/1250000000) (2417512109/2500000000) (imul_nn (9663224543/10000000000) (9663258189/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-6790247/10000000000) (6790247/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (177659657/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1455968527/10000000000) := imul_nn (177659657/1250000000) (1455968527/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (5386988097/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2708893137/5000000000) := imul_nn (5386988097/10000000000) (2708893137/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (804931077/500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16165076747/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (10468749501/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10530896589/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8076579/16777216) := rpow_mid 4 (by norm_num) rp249 rp250 h1 h2
  have hx4 : (865367/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (868777/524288) := imul_nn (865367/524288) (868777/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3387/2048) (1705/524288) (by norm_num) hx4
  have hc4 : (-215394477/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-398378451/5000000000) := cos_encl2 _ (3387/2048) (isub (-215394477/2500000000) (-398378451/5000000000) (imul_py (-414584799/5000000000) (-207291303/2500000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-3240831/1000000000) (3240831/1000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4981407709/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2492065271/2500000000) := sin_encl2 _ (3387/2048) (iadd (4981407709/5000000000) (2492065271/2500000000) (imul_nn (4982755951/5000000000) (49827823/50000000) pt6.2 hd4.1 (by norm_num)) (imul_nx (-674121/2500000000) (674121/2500000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-414765003/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-38148839/1000000000) := imul_px (-414765003/10000000000) (-38148839/1000000000) hp4 hc4 (by norm_num)
  have hi4 : (954042171/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2399368529/5000000000) := imul_nn (954042171/2000000000) (2399368529/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (15683856537/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (15783588357/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3809740089/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (15329633647/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7179969/16777216) := rpow_mid 5 (by norm_num) rp251 rp252 h1 h2
  have hx5 : (2009137/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2017231/1048576) := imul_nn (2009137/1048576) (2017231/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (983/512) (4047/1048576) (by norm_num) hx5
  have hc5 : (-3457029241/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-423058761/1250000000) := cos_encl2 _ (983/512) (isub (-3457029241/10000000000) (-423058761/1250000000) (imul_py (-855190601/2500000000) (-136829477/400000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-36266837/10000000000) (36266837/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2345862381/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4704962257/5000000000) := sin_encl2 _ (983/512) (iadd (2345862381/2500000000) (4704962257/5000000000) (imul_nn (375866081/400000000) (9396722013/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-13202501/10000000000) (13202501/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-46233391/312500000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1439337671/10000000000) := imul_px (-46233391/312500000) (-1439337671/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (997641583/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4027066607/10000000000) := imul_nn (997641583/2500000000) (4027066607/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (568175521/400000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (7172125343/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (600922709/312500000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9678350127/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6521791/16777216) := rpow_mid 6 (by norm_num) rp253 rp254 h1 h2
  have hx6 : (2236941/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2246131/1048576) := imul_nn (2236941/1048576) (2246131/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (2189/1024) (4595/1048576) (by norm_num) hx6
  have hc6 : (-1351788373/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1333292293/2500000000) := cos_encl2 _ (2189/1024) (isub (-1351788373/2500000000) (-1333292293/2500000000) (imul_py (-2685093557/5000000000) (-107402711/200000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-18483189/5000000000) (18483189/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4206044719/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (8459236189/10000000000) := sin_encl2 _ (2189/1024) (iadd (4206044719/5000000000) (8459236189/10000000000) (imul_nn (1687124463/2000000000) (527231457/625000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-23532877/10000000000) (23532877/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-525479391/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1029348319/5000000000) := imul_px (-525479391/2500000000) (-1029348319/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (1623606873/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (411043841/1250000000) := imul_nn (1623606873/5000000000) (411043841/1250000000) hp6 hs6 (by norm_num)
  have hS6 : (12102470461/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (95980891/78125000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (11238370217/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (11322525491/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (93947/262144) := rpow_mid 7 (by norm_num) rp255 rp256 h1 h2
  have hx7 : (1214569/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1219479/524288) := imul_nn (1214569/524288) (1219479/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2377/1024) (2455/524288) (by norm_num) hx7
  have hc7 : (-1370847593/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1357134279/2000000000) := cos_encl2 _ (2377/1024) (isub (-1370847593/2000000000) (-1357134279/2000000000) (imul_py (-1363998413/2000000000) (-1363983459/2000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-342459/100000000) (342459/100000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (1820378513/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (459091501/625000000) := sin_encl2 _ (2377/1024) (iadd (1820378513/2500000000) (459091501/625000000) (imul_nn (457090559/625000000) (1828382281/2500000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-7983723/2500000000) (7983723/2500000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-2456417443/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-19307421/80000000) := imul_px (-2456417443/10000000000) (-19307421/80000000) hp7 hc7 (by norm_num)
  have hi7 : (517956327/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2632462723/10000000000) := imul_nn (517956327/2000000000) (2632462723/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (4823026509/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (9872126423/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (25066522069/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (5055502741/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2801891/8388608) := rpow_mid 8 (by norm_num) rp257 rp258 h1 h2
  have hx8 : (2595597/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2606323/1048576) := imul_nn (2595597/1048576) (2606323/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (635/256) (5363/1048576) (by norm_num) hx8
  have hc8 : (-7924430077/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-982689957/1250000000) := cos_encl2 _ (635/256) (isub (-7924430077/10000000000) (-982689957/1250000000) (imul_py (-1578605297/2000000000) (-493307703/625000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-3925449/1250000000) (3925449/1250000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (6099593767/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (3090206359/5000000000) := sin_encl2 _ (635/256) (iadd (6099593767/10000000000) (3090206359/5000000000) (imul_nn (383747693/625000000) (6140043397/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-40369321/10000000000) (40369321/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1323425133/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2604592377/10000000000) := imul_px (-1323425133/5000000000) (-2604592377/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (505212609/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (516082131/2500000000) := imul_nn (505212609/2500000000) (516082131/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (109362543/156250000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (3633767023/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (5417474501/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (27341842229/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (1316577/4194304) := rpow_mid 9 (by norm_num) rp259 rp260 h1 h2
  have hx9 : (2742883/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2753949/1048576) := imul_nn (2742883/1048576) (2753949/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (671/256) (5533/1048576) (by norm_num) hx9
  have hc9 : (-8701953383/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1729869873/2000000000) := cos_encl2 _ (671/256) (isub (-8701953383/10000000000) (-1729869873/2000000000) (imul_py (-1735142353/2000000000) (-8675590983/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-13120809/5000000000) (13120809/5000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (98545643/200000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (313681831/625000000) := sin_encl2 _ (671/256) (iadd (98545643/200000000) (313681831/625000000) (imul_nn (994612221/2000000000) (4973130341/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-9155791/2000000000) (9155791/2000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-1365755997/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2691794231/10000000000) := imul_px (-1365755997/5000000000) (-2691794231/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (153343669/1000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1575417649/10000000000) := imul_nn (153343669/1000000000) (1575417649/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (2133845379/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (915147963/2000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (5724161839/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (14458629939/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2490843/8388608) := rpow_mid 10 (by norm_num) rp261 rp262 h1 h2
  have hx10 : (2874687/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2886337/1048576) := imul_nn (2874687/1048576) (2886337/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (2813/1024) (5825/1048576) (by norm_num) hx10
  have hc10 : (-2313288713/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-368412321/400000000) := cos_encl2 _ (2813/1024) (isub (-2313288713/2500000000) (-368412321/400000000) (imul_py (-4615901331/5000000000) (-1846332043/2000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-2135219/1000000000) (2135219/1000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (3792329289/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (15579827/40000000) := sin_encl2 _ (2813/1024) (iadd (3792329289/10000000000) (15579827/40000000) (imul_nn (768722673/2000000000) (1921836337/5000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-12821019/2500000000) (12821019/2500000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-1373777151/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-542068151/2000000000) := imul_px (-1373777151/5000000000) (-542068151/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (1115978379/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (231307167/2000000000) := imul_nn (1115978379/10000000000) (231307167/2000000000) hp10 hs10 (by norm_num)
  have hS10 : (190017057/1250000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (93269953/500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (14868393787/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (30073795713/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4737489/16777216) := rpow_mid 11 (by norm_num) rp263 rp264 h1 h2
  have hx11 : (1496839/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1502969/524288) := imul_nn (1496839/524288) (1502969/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5859/2048) (3065/524288) (by norm_num) hx11
  have hc11 : (-1203083667/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-9592108929/10000000000) := cos_encl2 _ (5859/2048) (isub (-1203083667/1250000000) (-9592108929/10000000000) (imul_py (-2402117807/2500000000) (-9608307037/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-4049527/2500000000) (4049527/2500000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (2714571923/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (706740493/2500000000) := sin_encl2 _ (5859/2048) (iadd (2714571923/10000000000) (706740493/2500000000) (imul_nn (2770743273/10000000000) (1385395311/5000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-1123427/200000000) (1123427/200000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-679444747/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2683329481/10000000000) := imul_px (-679444747/2500000000) (-2683329481/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (189845917/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (798267201/10000000000) := imul_nn (189845917/2500000000) (798267201/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (-299410633/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (-817930421/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (15248085621/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (15436031457/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2262511/8388608) := rpow_mid 12 (by norm_num) rp265 rp266 h1 h2
  have hx12 : (3102181/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (3114523/1048576) := imul_nn (3102181/1048576) (3114523/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (6071/2048) (6171/1048576) (by norm_num) hx12
  have hc12 : (-4926860867/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4916399531/5000000000) := cos_encl2 _ (6071/2048) (isub (-4926860867/5000000000) (-4916399531/5000000000) (imul_py (-9843345629/10000000000) (-9843175167/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-2075221/2000000000) (2075221/2000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (426286827/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (910518233/5000000000) := sin_encl2 _ (6071/2048) (iadd (426286827/2500000000) (910518233/5000000000) (imul_nn (88153831/500000000) (881553577/5000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-1810291/312500000) (1810291/312500000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-1328835119/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2626406039/10000000000) := imul_px (-1328835119/5000000000) (-2626406039/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (455456189/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (491155987/10000000000) := imul_nn (455456189/10000000000) (491155987/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-385531277/1000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-172216823/500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (30951627431/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (31363218901/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4337995/16777216) := rpow_mid 13 (by norm_num) rp267 rp268 h1 h2
  have hx13 : (1601119/524288) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1607585/524288) := imul_nn (1601119/524288) (1607585/524288) hT hL13 (by norm_num)
  have hd13 := dtrig _ (6267/2048) (3233/524288) (by norm_num) hx13
  have hc13 : (-9971801591/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1992313541/2000000000) := cos_encl2 _ (6267/2048) (isub (-9971801591/10000000000) (-1992313541/2000000000) (imul_py (-2491694849/2500000000) (-99665899/100000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-1004439/2000000000) (1004439/2000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (150592463/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (875897257/10000000000) := sin_encl2 _ (6267/2048) (iadd (150592463/2000000000) (875897257/10000000000) (imul_nn (814422043/10000000000) (814437529/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-3841233/625000000) (3841233/625000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2578355399/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2550028749/10000000000) := imul_px (-2578355399/10000000000) (-2550028749/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (192748331/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (226476069/10000000000) := imul_nn (192748331/10000000000) (226476069/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-6433668169/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-5994365209/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (15572187881/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (3158969497/1000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4171735/16777216) := rpow_mid 14 (by norm_num) rp269 rp270 h1 h2
  have hx14 : (3294759/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3307993/1048576) := imul_nn (3294759/1048576) (3307993/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (403/128) (6617/1048576) (by norm_num) hx14
  have hc14 : (-10000197681/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1249891837/1250000000) := cos_encl2 _ (403/128) (isub (-10000197681/10000000000) (-1249891837/1250000000) (imul_py (-4999882871/5000000000) (-1999913327/2000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-431939/10000000000) (431939/10000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (-65775541/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-2671707/5000000000) := sin_encl2 _ (403/128) (iadd (-65775541/5000000000) (-2671707/5000000000) (imul_py (-6844793/1000000000) (-34223283/5000000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-3943947/625000000) (3943947/625000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-2486596983/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-492166009/2000000000) := imul_px (-2486596983/10000000000) (-492166009/2000000000) hp14 hc14 (by norm_num)
  have hi14 : (-16355403/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1315037/10000000000) := imul_px (-16355403/5000000000) (-1315037/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-139379143/156250000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-4227597627/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (7777916239/2500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (31588379933/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3980349/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4022683/16777216) := rpow_mid 15 (by norm_num) rp271 rp272 h1 h2
  have hx15 : (1690289/524288) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1697103/524288) := imul_nn (1690289/524288) (1697103/524288) hT hL15 (by norm_num)
  have hd15 := dtrig _ (827/256) (3407/524288) (by norm_num) hx15
  have hc15 : (-622893691/625000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-995455301/1000000000) := cos_encl2 _ (827/256) (isub (-622893691/625000000) (-995455301/1000000000) (imul_py (-2490132797/2500000000) (-4980160439/5000000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-1441967/2500000000) (1441967/2500000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (-476159133/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-3291383/40000000) := sin_encl2 _ (827/256) (iadd (-476159133/5000000000) (-3291383/40000000) (imul_py (-887591379/10000000000) (-887572637/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_nx (-64726887/10000000000) (64726887/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-1194812709/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-2361690707/10000000000) := imul_px (-1194812709/5000000000) (-2361690707/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-114168957/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-97608961/5000000000) := imul_px (-114168957/5000000000) (-97608961/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (-1130989057/1000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-10816885961/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (15441663521/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (31393162011/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3846191/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3888079/16777216) := rpow_mid 16 (by norm_num) rp273 rp274 h1 h2
  have hx16 : (865367/262144) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (868777/262144) := imul_nn (865367/262144) (868777/262144) hT hL16 (by norm_num)
  have hd16 := dtrig _ (3387/1024) (1705/262144) (by norm_num) hx16
  have hc16 : (-197464887/200000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-1970307631/2000000000) := cos_encl2 _ (3387/1024) (isub (-197464887/200000000) (-1970307631/2000000000) (imul_py (-2465623889/2500000000) (-9862286949/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_nx (-5374397/5000000000) (5374397/5000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-1716774889/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-397111857/2500000000) := sin_encl2 _ (3387/1024) (iadd (-1716774889/10000000000) (-397111857/2500000000) (imul_py (-1652628637/10000000000) (-20657421/125000000) pt42.2 hd16.1 (by norm_num)) (imul_nx (-16036563/2500000000) (16036563/2500000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-2288100363/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-2258473479/10000000000) := imul_px (-2288100363/10000000000) (-2258473479/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (-79571681/2000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-9103823/250000000) := imul_px (-79571681/2000000000) (-9103823/250000000) hp16 hs16 (by norm_num)
  have hS16 : (-13597990933/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-163441993/125000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (30485468637/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (31029009091/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3724291/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3765743/16777216) := rpow_mid 17 (by norm_num) rp275 rp276 h1 h2
  have hx17 : (1768523/524288) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (1775541/524288) := imul_nn (1768523/524288) (1775541/524288) hT hL17 (by norm_num)
  have hd17 := dtrig _ (3461/1024) (3509/524288) (by norm_num) hx17
  have hc17 : (-9733227871/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-9701414253/10000000000) := cos_encl2 _ (3461/1024) (isub (-9733227871/10000000000) (-9701414253/10000000000) (imul_py (-1943485977/2000000000) (-9717212239/10000000000) pt45.1 hd17.1 (by norm_num)) (imul_nx (-7898993/5000000000) (7898993/5000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-606363029/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-2295323939/10000000000) := sin_encl2 _ (3461/1024) (iadd (-606363029/2500000000) (-2295323939/10000000000) (imul_py (-1180207231/5000000000) (-2360361593/10000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-32518827/5000000000) (32518827/5000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-1092339597/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-2153568851/10000000000) := imul_px (-1092339597/5000000000) (-2153568851/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (-136101683/2500000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-509527581/10000000000) := imul_px (-136101683/2500000000) (-509527581/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (-15782670127/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-15228928291/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (5988212381/2000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3051948151/1000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3612901/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3653929/16777216) := rpow_mid 18 (by norm_num) rp277 rp278 h1 h2
  have hx18 : (3608515/1048576) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (3622973/1048576) := imul_nn (3608515/1048576) (3622973/1048576) hT hL18 (by norm_num)
  have hd18 := dtrig _ (3531/1024) (7229/1048576) (by norm_num) hx18
  have hc18 : (-1910862821/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-2378116391/2500000000) := cos_encl2 _ (3531/1024) (isub (-1910862821/2000000000) (-2378116391/2500000000) (imul_py (-4766751557/5000000000) (-1906655311/2000000000) pt48.1 hd18.1 (by norm_num)) (imul_nx (-20810991/10000000000) (20810991/10000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-771096681/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-738216229/2500000000) := sin_encl2 _ (3531/1024) (iadd (-771096681/2500000000) (-738216229/2500000000) (imul_py (-3018661689/10000000000) (-3018589951/10000000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-13145007/2000000000) (13145007/2000000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-1040422481/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-512117093/2500000000) := imul_px (-1040422481/5000000000) (-512117093/2500000000) hp18 hc18 (by norm_num)
  have hi18 : (-335876051/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-127177341/2000000000) := imul_px (-335876051/5000000000) (-127177341/2000000000) hp18 hs18 (by norm_num)
  have hS18 : (-17863515089/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-17277396663/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (29269309803/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (5976718961/2000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3510603/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3551219/16777216) := rpow_mid 19 (by norm_num) rp279 rp280 h1 h2
  have hx19 : (229751/65536) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (230665/65536) := imul_nn (229751/65536) (230665/65536) hT hL19 (by norm_num)
  have hd19 := dtrig _ (3597/1024) (457/65536) (by norm_num) hx19
  have hc19 : (-4672284243/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9293765741/10000000000) := cos_encl2 _ (3597/1024) (isub (-4672284243/5000000000) (-9293765741/10000000000) (imul_py (-1863856081/2000000000) (-4659526911/5000000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-25288081/10000000000) (25288081/10000000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-3691418337/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-3561358511/10000000000) := sin_encl2 _ (3597/1024) (iadd (-3691418337/10000000000) (-3561358511/10000000000) (imul_py (-362643251/1000000000) (-1813172169/5000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-64985827/10000000000) (64985827/10000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-1977956841/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-243088021/1250000000) := imul_px (-1977956841/10000000000) (-243088021/1250000000) hp19 hc19 (by norm_num)
  have hi19 : (-781359371/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-745208017/10000000000) := imul_px (-781359371/10000000000) (-745208017/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-1984147193/1000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-19222100831/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (890248451/312500000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (7284596697/2500000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (427029/2097152) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3456449/16777216) := rpow_mid 20 (by norm_num) rp281 rp282 h1 h2
  have hx20 : (3739877/1048576) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (3754779/1048576) := imul_nn (3739877/1048576) (3754779/1048576) hT hL20 (by norm_num)
  have hd20 := dtrig _ (7319/2048) (7451/1048576) (by norm_num) hx20
  have hc20 : (-9110484939/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-1131341927/1250000000) := cos_encl2 _ (7319/2048) (isub (-9110484939/10000000000) (-1131341927/1250000000) (imul_py (-4540362403/5000000000) (-9080495549/10000000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-29760133/10000000000) (29760133/10000000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-850531311/2000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-1030874673/2500000000) := sin_encl2 _ (7319/2048) (iadd (-850531311/2000000000) (-1030874673/2500000000) (imul_py (-1047032623/2500000000) (-837604951/2000000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-64526063/10000000000) (64526063/10000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-1876945887/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-921470283/5000000000) := imul_px (-1876945887/10000000000) (-921470283/5000000000) hp20 hc20 (by norm_num)
  have hi20 : (-219033517/2500000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-839640389/10000000000) := imul_px (-219033517/2500000000) (-839640389/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-21718417817/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-21065041397/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (6902954091/2500000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (28298746399/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (1664411/8388608) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (842163/4194304) := rpow_mid 21 (by norm_num) rp283 rp284 h1 h2
  have hx21 : (950145/262144) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (953983/262144) := imul_nn (950145/262144) (953983/262144) hT hL21 (by norm_num)
  have hd21 := dtrig _ (3719/1024) (1919/262144) (by norm_num) hx21
  have hc21 : (-4428325399/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4393739777/5000000000) := cos_encl2 _ (3719/1024) (isub (-4428325399/5000000000) (-4393739777/5000000000) (imul_py (-1102772921/1250000000) (-1102743373/1250000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-3446743/1000000000) (3446743/1000000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-37288963/78125000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4643697211/10000000000) := sin_encl2 _ (3719/1024) (iadd (-37288963/78125000) (-4643697211/10000000000) (imul_py (-4708405317/10000000000) (-2354139579/5000000000) pt57.2 hd21.1 (by norm_num)) (imul_nx (-64581947/10000000000) (64581947/10000000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-1778303053/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-871776201/5000000000) := imul_px (-1778303053/10000000000) (-871776201/5000000000) hp21 hc21 (by norm_num)
  have hi21 : (-479177627/5000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-230342767/2500000000) := imul_px (-479177627/5000000000) (-230342767/2500000000) hp21 hs21 (by norm_num)
  have hS21 : (-2349672087/1000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-22808593799/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (2665346111/1000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (27377375331/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (1623781/8388608) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3287017/16777216) := rpow_mid 22 (by norm_num) rp285 rp286 h1 h2
  have hx22 : (3859009/1048576) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (3874239/1048576) := imul_nn (3859009/1048576) (3874239/1048576) hT hL22 (by norm_num)
  have hd22 := dtrig _ (59/16) (7615/1048576) (by norm_num) hx22
  have hc22 : (-8584270587/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-8508635121/10000000000) := cos_encl2 _ (59/16) (isub (-8584270587/10000000000) (-8508635121/10000000000) (imul_py (-8546565541/10000000000) (-8546340167/10000000000) pt60.1 hd22.1 (by norm_num)) (imul_nx (-18852523/5000000000) (18852523/5000000000) pt60.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-5254004861/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-51297337/100000000) := sin_encl2 _ (59/16) (iadd (-5254004861/10000000000) (-51297337/100000000) (imul_py (-5191937737/10000000000) (-648975103/1250000000) pt60.2 hd22.1 (by norm_num)) (imul_nx (-15516781/2500000000) (15516781/2500000000) pt60.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-420460751/2500000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-1647014623/10000000000) := imul_px (-420460751/2500000000) (-1647014623/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-257343103/2500000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-49648071/500000000) := imul_px (-257343103/2500000000) (-49648071/500000000) hp22 hs22 (by norm_num)
  have hS22 : (-12589281937/5000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-12227804211/5000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (12812044349/5000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (26384413911/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (1585885/8388608) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (3210861/16777216) := rpow_mid 23 (by norm_num) rp287 rp288 h1 h2
  have hx23 : (3914541/1048576) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (3930323/1048576) := imul_nn (3914541/1048576) (3930323/1048576) hT hL23 (by norm_num)
  have hd23 := dtrig _ (7661/2048) (7891/1048576) (by norm_num) hx23
  have hc23 : (-4150351601/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-4107796877/5000000000) := cos_encl2 _ (7661/2048) (isub (-4150351601/5000000000) (-4107796877/5000000000) (imul_py (-41291327/50000000) (-2064507889/2500000000) pt63.1 hd23.1 (by norm_num)) (imul_nx (-21218901/5000000000) (21218901/5000000000) pt63.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-1425347329/2500000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-5576935403/10000000000) := sin_encl2 _ (7661/2048) (iadd (-1425347329/2500000000) (-5576935403/10000000000) (imul_py (-5639242201/10000000000) (-2819541259/5000000000) pt63.2 hd23.1 (by norm_num)) (imul_nx (-12429423/2000000000) (12429423/2000000000) pt63.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-397151771/2500000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-1553176271/10000000000) := imul_px (-397151771/2500000000) (-1553176271/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-545572299/5000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-1054332041/10000000000) := imul_px (-545572299/5000000000) (-1054332041/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (-13383585479/5000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-26008784693/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (245329441/100000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (2533008187/1000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have e1 := imul_nx (380988057/312500000) (12651670649/10000000000) hM hS23 (by norm_num)
  have e2 := imul_nn (29209536569/10000000000) (15138681743/5000000000) hT hI23 (by norm_num)
  have e3 := icmul (-9134490733/2500000000) (-35723054233/10000000000) (((23:ℕ)):ℝ) (by positivity) hr23 (by norm_num)
  have hPR : (4863191461/10000000000) ≤ PRe 23 σ t ∧ PRe 23 σ t ≤ (3602989951/5000000000) := iadd (4863191461/10000000000) (3602989951/5000000000) (iadd (41401154393/10000000000) (8585806827/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-7998783509/2500000000) (-1238668371/400000000) hT hS23 (by norm_num)
  have f2 := imul_py (-11972421509/10000000000) (-5749908773/5000000000) hM hI23 (by norm_num)
  have f3 := icmul (-12548162877/5000000000) (-24249636943/10000000000) (((23:ℕ)):ℝ) (by positivity) hi23 (by norm_num)
  have hPI : (3754320453/10000000000) ≤ PIm 23 σ t ∧ PIm 23 σ t ≤ (1525509497/2500000000) := isub (3754320453/10000000000) (1525509497/2500000000) (isub (-2049531649/1000000000) (-9497143883/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (4863191461/10000000000)^2 ≤ PRe 23 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3754320453/10000000000)^2 ≤ PIm 23 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 23 σ t (135/256) (17/32) (153/128) (3210861/16777216) (4863191461/10000000000) (3754320453/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp23.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx6 (σ t : ℝ) (h1 : (67/128) ≤ σ) (h2 : σ ≤ (135/256)) (h3 : (153/128) ≤ t) (h4 : t ≤ (6/5)) : ZC σ t := by
  refine ⟨27, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (153/128) ≤ t ∧ t ≤ (6/5) := ⟨h3, h4⟩
  have hM : (-61/128) ≤ σ - 1 ∧ σ - 1 ≤ (-121/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5820275/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2918029/4194304) := rpow_mid 2 (by norm_num) rp195 rp196 h1 h2
  have hx2 : (868619/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (872181/1048576) := imul_nn (868619/1048576) (872181/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (425/512) (1781/1048576) (by norm_num) hx2
  have hc2 : (6735636721/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (845089461/1250000000) := cos_encl2 _ (425/512) (isub (6735636721/10000000000) (845089461/1250000000) (imul_nn (6748171337/10000000000) (421761317/625000000) pt157.1 hd2.1 (by norm_num)) (imul_px (-1566827/1250000000) (1566827/1250000000) pt157.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1473673709/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (7391302681/10000000000) := sin_encl2 _ (425/512) (iadd (1473673709/2000000000) (7391302681/10000000000) (imul_nn (737983029/1000000000) (922480117/1250000000) pt157.2 hd2.1 (by norm_num)) (imul_px (-2292349/2000000000) (2292349/2000000000) pt157.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (584174067/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (18814053/40000000) := imul_nn (584174067/1250000000) (18814053/40000000) hp2 hc2 (by norm_num)
  have hi2 : (2556200697/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1028444079/2000000000) := imul_nn (2556200697/5000000000) (1028444079/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (1834174067/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (58814053/40000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2556200697/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1028444079/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (2349919/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4720053/8388608) := rpow_mid 3 (by norm_num) rp197 rp198 h1 h2
  have hx3 : (688487/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (691353/524288) := imul_nn (688487/524288) (691353/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2695/2048) (1433/524288) (by norm_num) hx3
  have hc3 : (2494818257/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (636931573/2500000000) := cos_encl2 _ (2695/2048) (isub (2494818257/10000000000) (636931573/2500000000) (imul_nn (504253513/2000000000) (315159623/1250000000) pt158.1 hd3.1 (by norm_num)) (imul_px (-6612327/2500000000) (6612327/2500000000) pt158.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4835006171/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4841915477/5000000000) := sin_encl2 _ (2695/2048) (iadd (4835006171/5000000000) (4841915477/5000000000) (imul_nn (4838451787/5000000000) (4838469861/5000000000) pt158.2 hd3.1 (by norm_num)) (imul_px (-215351/312500000) (215351/312500000) pt158.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (698878863/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (358384941/2500000000) := imul_nn (698878863/5000000000) (358384941/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (5417763169/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2724420747/5000000000) := imul_nn (5417763169/10000000000) (2724420747/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (8035575131/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8068526507/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (10530164563/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10591061889/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (4038287/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4060217/8388608) := rpow_mid 4 (by norm_num) rp199 rp200 h1 h2
  have hx4 : (868619/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (872181/524288) := imul_nn (868619/524288) (872181/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (425/256) (1781/524288) (by norm_num) hx4
  have hc4 : (-231561197/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-429285477/5000000000) := cos_encl2 _ (425/256) (isub (-231561197/2500000000) (-429285477/5000000000) (imul_py (-446205223/5000000000) (-55775331/625000000) pt159.1 hd4.1 (by norm_num)) (imul_px (-16917171/5000000000) (16917171/5000000000) pt159.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (1991402321/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (996313209/1000000000) := sin_encl2 _ (425/256) (iadd (1991402321/2000000000) (996313209/1000000000) (imul_nn (9960043113/10000000000) (4980050291/5000000000) pt159.2 hd4.1 (by norm_num)) (imul_nx (-757877/2500000000) (757877/2500000000) pt159.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-28019807/625000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-206658597/5000000000) := imul_px (-28019807/625000000) (-206658597/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (1198329643/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4822311197/10000000000) := imul_nn (1198329643/2500000000) (4822311197/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (312456667/200000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (786186791/500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3064696627/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7706686543/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1794991/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7225251/16777216) := rpow_mid 5 (by norm_num) rp201 rp202 h1 h2
  have hx5 : (1008615/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1012761/524288) := imul_nn (1008615/524288) (1012761/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (987/512) (2073/524288) (by norm_num) hx5
  have hc5 : (-3531116371/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-27655957/80000000) := cos_encl2 _ (987/512) (isub (-3531116371/10000000000) (-27655957/80000000) (imul_py (-698813831/2000000000) (-3494041841/10000000000) pt160.1 hd5.1 (by norm_num)) (imul_px (-2315451/625000000) (2315451/625000000) pt160.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4677911127/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9383526133/10000000000) := sin_encl2 _ (987/512) (iadd (4677911127/5000000000) (9383526133/10000000000) (imul_nn (2342409393/2500000000) (1873942163/2000000000) pt160.2 hd5.1 (by norm_num)) (imul_nx (-6907659/5000000000) (6907659/5000000000) pt160.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-380176337/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-739726333/5000000000) := imul_px (-380176337/2500000000) (-739726333/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (4003910241/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (404109547/1000000000) := imul_nn (4003910241/10000000000) (404109547/1000000000) hp5 hs5 (by norm_num)
  have hS5 : (7051064001/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (7122141577/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (603981043/312500000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (4863617139/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3260893/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6567597/16777216) := rpow_mid 6 (by norm_num) rp203 rp204 h1 h2
  have hx6 : (561437/262144) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (563683/262144) := imul_nn (561437/262144) (563683/262144) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4395/2048) (1123/262144) (by norm_num) hx6
  have hc6 : (-219038791/400000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2702014381/5000000000) := cos_encl2 _ (4395/2048) (isub (-219038791/400000000) (-2702014381/5000000000) (imul_py (-1360006057/2500000000) (-5439974309/10000000000) pt161.1 hd6.1 (by norm_num)) (imul_px (-35945547/10000000000) (35945547/10000000000) pt161.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (130741483/156250000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (8414141003/10000000000) := sin_encl2 _ (4395/2048) (iadd (130741483/156250000) (8414141003/10000000000) (imul_nn (419537973/500000000) (1678167291/2000000000) pt161.2 hd6.1 (by norm_num)) (imul_nx (-5826137/2500000000) (5826137/2500000000) pt161.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-107180961/500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-2100701279/10000000000) := imul_px (-107180961/500000000) (-2100701279/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (1626335093/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (102931051/312500000) := imul_nn (1626335093/5000000000) (102931051/312500000) hp6 hs6 (by norm_num)
  have hS6 : (5979254391/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (19429731/16000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (11290031781/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (5687065547/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6012603/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6058485/16777216) := rpow_mid 7 (by norm_num) rp205 rp206 h1 h2
  have hx7 : (2438957/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2448595/1048576) := imul_nn (2438957/1048576) (2448595/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4773/2048) (4819/1048576) (by norm_num) hx7
  have hc7 : (-69208667/100000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-6854156009/10000000000) := cos_encl2 _ (4773/2048) (isub (-69208667/100000000) (-6854156009/10000000000) (imul_py (-6887547723/10000000000) (-3443737493/5000000000) pt162.1 hd7.1 (by norm_num)) (imul_px (-33318977/10000000000) (33318977/10000000000) pt162.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (7218213831/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (7281597381/10000000000) := sin_encl2 _ (4773/2048) (iadd (7218213831/10000000000) (7281597381/10000000000) (imul_nn (1812466831/2500000000) (453121493/625000000) pt162.2 hd7.1 (by norm_num)) (imul_nx (-31653493/10000000000) (31653493/10000000000) pt162.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1249610397/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-614096507/2500000000) := imul_px (-1249610397/5000000000) (-614096507/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (258685673/1000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1314742819/5000000000) := imul_nn (258685673/1000000000) (1314742819/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (2364821997/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (9687195847/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (6291730073/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (12688873913/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5603777/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2824743/8388608) := rpow_mid 8 (by norm_num) rp207 rp208 h1 h2
  have hx8 : (2605857/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2616543/1048576) := imul_nn (2605857/1048576) (2616543/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (1275/512) (5343/1048576) (by norm_num) hx8
  have hc8 : (-7983502761/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7921615053/10000000000) := cos_encl2 _ (1275/512) (isub (-7983502761/10000000000) (-7921615053/10000000000) (imul_py (-248519079/312500000) (-3976253643/5000000000) pt163.1 hd8.1 (by norm_num)) (imul_px (-30892233/10000000000) (30892233/10000000000) pt163.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3011035209/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (6103193891/10000000000) := sin_encl2 _ (1275/512) (iadd (3011035209/5000000000) (6103193891/10000000000) (imul_nn (6062592801/10000000000) (1515667877/2500000000) pt163.2 hd8.1 (by norm_num)) (imul_nx (-40522383/10000000000) (40522383/10000000000) pt163.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1344164821/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1322953827/5000000000) := imul_px (-1344164821/5000000000) (-1322953827/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (201143859/1000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (411032539/2000000000) := imul_nn (201143859/1000000000) (411032539/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (3385479173/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (7041288193/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (13589179441/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (27432910521/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5266303/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5311703/16777216) := rpow_mid 9 (by norm_num) rp209 rp210 h1 h2
  have hx9 : (2753587/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2764749/1048576) := imul_nn (2753587/1048576) (2764749/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5389/2048) (5581/1048576) (by norm_num) hx9
  have hc9 : (-1750448639/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8700130791/10000000000) := cos_encl2 _ (5389/2048) (isub (-1750448639/2000000000) (-8700130791/10000000000) (imul_py (-4363124397/5000000000) (-1090765649/1250000000) pt164.1 hd9.1 (by norm_num)) (imul_px (-25994401/10000000000) (25994401/10000000000) pt164.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (2418698133/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (4930355603/10000000000) := sin_encl2 _ (5389/2048) (iadd (2418698133/5000000000) (4930355603/10000000000) (imul_nn (976768269/2000000000) (1220977631/2500000000) pt164.2 hd9.1 (by norm_num)) (imul_nx (-46445079/10000000000) (46445079/10000000000) pt164.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-346372399/1250000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-546187459/2000000000) := imul_px (-346372399/1250000000) (-546187459/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (379609979/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (780480643/5000000000) := imul_nn (379609979/2500000000) (780480643/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (1999989577/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2155175449/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (14348399399/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (28993871807/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4981681/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (628337/2097152) := rpow_mid 10 (by norm_num) rp211 rp212 h1 h2
  have hx10 : (721501/262144) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (724387/262144) := imul_nn (721501/262144) (724387/262144) hT hL10 (by norm_num)
  have hd10 := dtrig _ (353/128) (1443/262144) (by norm_num) hx10
  have hc10 : (-9293169487/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-9251807379/10000000000) := cos_encl2 _ (353/128) (isub (-9293169487/10000000000) (-9251807379/10000000000) (imul_py (-370902347/400000000) (-9272418191/10000000000) pt165.1 hd10.1 (by norm_num)) (imul_px (-5152703/2500000000) (5152703/2500000000) pt165.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (3693184527/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1897662431/5000000000) := sin_encl2 _ (353/128) (iadd (3693184527/10000000000) (1897662431/5000000000) (imul_nn (374422633/1000000000) (3744283059/10000000000) pt165.2 hd10.1 (by norm_num)) (imul_nx (-51041803/10000000000) (51041803/10000000000) pt165.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-1392183837/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-686787859/2500000000) := imul_px (-1392183837/5000000000) (-686787859/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (54831109/500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (568567047/5000000000) := imul_nn (54831109/500000000) (568567047/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (30390287/250000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (781599731/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (14896710489/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (30131005901/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1184371/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (597759/2097152) := rpow_mid 11 (by norm_num) rp213 rp214 h1 h2
  have hx11 : (375683/131072) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (377213/131072) := imul_nn (375683/131072) (377213/131072) hT hL11 (by norm_num)
  have hd11 := dtrig _ (2941/1024) (765/131072) (by norm_num) hx11
  have hc11 : (-4827261403/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-9623276881/10000000000) := cos_encl2 _ (2941/1024) (isub (-4827261403/5000000000) (-9623276881/10000000000) (imul_py (-9638981931/10000000000) (-2409704439/2500000000) pt166.1 hd11.1 (by norm_num)) (imul_px (-124327/80000000) (124327/80000000) pt166.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (2606407381/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2718968317/10000000000) := sin_encl2 _ (2941/1024) (iadd (2606407381/10000000000) (2718968317/10000000000) (imul_nn (665666293/2500000000) (1331355263/5000000000) pt166.2 hd11.1 (by norm_num)) (imul_nx (-56257791/10000000000) (56257791/10000000000) pt166.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-550372877/2000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1358691461/5000000000) := imul_px (-550372877/2000000000) (-1358691461/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (735987023/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (96874701/1250000000) := imul_nn (735987023/10000000000) (96874701/1250000000) hp11 hs11 (by norm_num)
  have hS11 : (-307250581/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (-57709173/500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (30529408001/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (30906003509/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4525017/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2284579/8388608) := rpow_mid 12 (by norm_num) rp215 rp216 h1 h2
  have hx12 : (1557261/524288) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1563379/524288) := imul_nn (1557261/524288) (1563379/524288) hT hL12 (by norm_num)
  have hd12 := dtrig _ (6095/2048) (3059/524288) (by norm_num) hx12
  have hc12 : (-9872943957/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-985354953/1000000000) := cos_encl2 _ (6095/2048) (isub (-9872943957/10000000000) (-985354953/1000000000) (imul_py (-9863330687/10000000000) (-24657907/25000000) pt167.1 hd12.1 (by norm_num)) (imul_px (-961327/1000000000) (961327/1000000000) pt167.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (1590060593/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1705185413/10000000000) := sin_encl2 _ (6095/2048) (iadd (1590060593/10000000000) (1705185413/10000000000) (imul_nn (82380449/500000000) (823818513/5000000000) pt167.2 hd12.1 (by norm_num)) (imul_nx (-57548387/10000000000) (57548387/10000000000) pt167.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2688827567/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-531524171/2000000000) := imul_px (-2688827567/10000000000) (-531524171/2000000000) hp12 hc12 (by norm_num)
  have hi12 : (428858471/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (464395379/10000000000) := imul_nn (428858471/10000000000) (464395379/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-528135059/1250000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-762360863/2000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3869783309/1250000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3921299861/1250000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (2168995/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2190839/8388608) := rpow_mid 13 (by norm_num) rp217 rp218 h1 h2
  have hx13 : (1607265/524288) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1613727/524288) := imul_nn (1607265/524288) (1613727/524288) hT hL13 (by norm_num)
  have hd13 := dtrig _ (6291/2048) (3231/524288) (by norm_num) hx13
  have hc13 : (-1995987597/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1994230121/2000000000) := cos_encl2 _ (6291/2048) (isub (-1995987597/2000000000) (-1994230121/2000000000) (imul_py (-997563901/1000000000) (-498772479/500000000) pt168.1 hd13.1 (by norm_num)) (imul_px (-171959/400000000) (171959/400000000) pt168.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (39756033/625000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (75906239/1000000000) := sin_encl2 _ (6291/2048) (iadd (39756033/625000000) (75906239/1000000000) (imul_nn (139514567/2000000000) (697586083/10000000000) pt168.2 hd13.1 (by norm_num)) (imul_nx (-61476307/10000000000) (61476307/10000000000) pt168.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-651611011/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-322273013/1250000000) := imul_px (-651611011/2500000000) (-322273013/1250000000) hp13 hc13 (by norm_num)
  have hi13 : (164471887/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (198243081/10000000000) := imul_nn (164471887/10000000000) (198243081/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1707881129/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-6389988419/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (31122738359/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (31568641969/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2085865/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4214963/16777216) := rpow_mid 14 (by norm_num) rp219 rp220 h1 h2
  have hx14 : (3307649/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3320703/1048576) := imul_nn (3307649/1048576) (3320703/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (6473/2048) (6527/1048576) (by norm_num) hx14
  have hc14 : (-9999371023/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-199936113/200000000) := cos_encl2 _ (6473/2048) (isub (-9999371023/10000000000) (-199936113/200000000) (imul_py (-1999637037/2000000000) (-156218617/156250000) pt169.1 hd14.1 (by norm_num)) (imul_nx (-592919/5000000000) (592919/5000000000) pt169.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (-252742279/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-128268533/10000000000) := sin_encl2 _ (6473/2048) (iadd (-252742279/10000000000) (-128268533/10000000000) (imul_py (-47626813/2500000000) (-4762589/250000000) pt169.2 hd14.1 (by norm_num)) (imul_nx (-62235027/10000000000) (62235027/10000000000) pt169.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-502431141/2000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-1242875279/5000000000) := imul_px (-502431141/2000000000) (-1242875279/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-6349679/1000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-6378909/2000000000) := imul_px (-6349679/1000000000) (-6378909/2000000000) hp14 hs14 (by norm_num)
  have hS14 : (-9343680221/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-8875738977/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (31059241569/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (985523357/312500000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (2011339/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2032731/8388608) := rpow_mid 15 (by norm_num) rp221 rp222 h1 h2
  have hx15 : (848473/262144) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (851879/262144) := imul_nn (848473/262144) (851879/262144) hT hL15 (by norm_num)
  have hd15 := dtrig _ (3321/1024) (1703/262144) (by norm_num) hx15
  have hc15 : (-9955047753/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-9941663471/10000000000) := cos_encl2 _ (3321/1024) (isub (-9955047753/10000000000) (-9941663471/10000000000) (imul_py (-4974230289/5000000000) (-4974125323/5000000000) pt170.1 hd15.1 (by norm_num)) (imul_nx (-263487/400000000) (263487/400000000) pt170.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (-215719597/2000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-949317641/10000000000) := sin_encl2 _ (3321/1024) (iadd (-215719597/2000000000) (-949317641/10000000000) (imul_py (-7921629/78125000) (-506973557/5000000000) pt170.2 hd15.1 (by norm_num)) (imul_nx (-64629473/10000000000) (64629473/10000000000) pt170.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-2412311337/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-476743113/2000000000) := imul_px (-2412311337/10000000000) (-476743113/2000000000) hp15 hc15 (by norm_num)
  have hi15 : (-52273263/2000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-227618169/10000000000) := imul_px (-52273263/2000000000) (-227618169/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (-5877995779/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-5629727271/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (15398937627/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (6261825851/2000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (1944037/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3930417/16777216) := rpow_mid 16 (by norm_num) rp223 rp224 h1 h2
  have hx16 : (434387/131072) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (436141/131072) := imul_nn (434387/131072) (436141/131072) hT hL16 (by norm_num)
  have hd16 := dtrig _ (6801/2048) (877/131072) (by norm_num) hx16
  have hc16 : (-9851778229/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-4913852283/5000000000) := cos_encl2 _ (6801/2048) (isub (-9851778229/10000000000) (-4913852283/5000000000) (imul_py (-9839851529/10000000000) (-4919815633/5000000000) pt171.1 hd16.1 (by norm_num)) (imul_nx (-119267/100000000) (119267/100000000) pt171.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-462085657/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-858313123/5000000000) := sin_encl2 _ (6801/2048) (iadd (-462085657/2500000000) (-858313123/5000000000) (imul_py (-445626097/2500000000) (-891232243/5000000000) pt171.2 hd16.1 (by norm_num)) (imul_nx (-411489/62500000) (411489/62500000) pt171.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-2307987013/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-2277543699/10000000000) := imul_px (-2307987013/10000000000) (-2277543699/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (-216506639/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-79564689/2000000000) := imul_px (-216506639/5000000000) (-79564689/2000000000) hp16 hs16 (by norm_num)
  have hS16 : (-14063978571/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-13536998241/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (3795607747/1250000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (3091130581/1000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (1882869/8388608) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1903825/8388608) := rpow_mid 17 (by norm_num) rp225 rp226 h1 h2
  have hx17 : (221923/65536) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (222813/65536) := imul_nn (221923/65536) (222813/65536) hT hL17 (by norm_num)
  have hd17 := dtrig _ (6949/2048) (445/65536) (by norm_num) hx17
  have hc17 : (-9702363643/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-9668348223/10000000000) := cos_encl2 _ (6949/2048) (isub (-9702363643/10000000000) (-9668348223/10000000000) (imul_py (-4842733787/5000000000) (-2421311073/2500000000) pt172.1 hd17.1 (by norm_num)) (imul_nx (-16896069/10000000000) (16896069/10000000000) pt172.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-31926027/125000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-2422493023/10000000000) := sin_encl2 _ (6949/2048) (iadd (-31926027/125000000) (-2422493023/10000000000) (imul_py (-1244158137/5000000000) (-2488258909/10000000000) pt172.2 hd17.1 (by norm_num)) (imul_nx (-32882943/5000000000) (32882943/5000000000) pt172.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-2201986607/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-21701137/100000000) := imul_px (-2201986607/10000000000) (-21701137/100000000) hp17 hc17 (by norm_num)
  have hi17 : (-579658207/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-4247983/78125000) := imul_px (-579658207/10000000000) (-4247983/78125000) hp17 hs17 (by norm_num)
  have hS17 : (-8132982589/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-15707111941/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (29785203769/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (15183781993/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (913481/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3695417/16777216) := rpow_mid 18 (by norm_num) rp227 rp228 h1 h2
  have hx18 : (1811361/524288) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1818719/524288) := imul_nn (1811361/524288) (1818719/524288) hT hL18 (by norm_num)
  have hd18 := dtrig _ (3545/1024) (3679/524288) (by norm_num) hx18
  have hc18 : (-594589851/625000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9469013997/10000000000) := cos_encl2 _ (3545/1024) (isub (-594589851/625000000) (-9469013997/10000000000) (imul_py (-4745671323/5000000000) (-9491108967/10000000000) pt173.1 hd18.1 (by norm_num)) (imul_nx (-2209497/1000000000) (2209497/1000000000) pt173.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-321531841/1000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-3082036809/10000000000) := sin_encl2 _ (3545/1024) (iadd (-321531841/1000000000) (-3082036809/10000000000) (imul_py (-3148716371/10000000000) (-24598741/78125000) pt173.2 hd18.1 (by norm_num)) (imul_nx (-66602039/10000000000) (66602039/10000000000) pt173.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-2095467991/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-2062264531/10000000000) := imul_px (-2095467991/10000000000) (-2062264531/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (-708218951/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-671239391/10000000000) := imul_px (-708218951/10000000000) (-671239391/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (-18361433169/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-2221172059/1250000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (14538492409/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (5939264919/2000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1775607/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (898075/4194304) := rpow_mid 19 (by norm_num) rp229 rp230 h1 h2
  have hx19 : (1845183/524288) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (1852481/524288) := imul_nn (1845183/524288) (1852481/524288) hT hL19 (by norm_num)
  have hd19 := dtrig _ (3611/1024) (3649/524288) (by norm_num) hx19
  have hc19 : (-1161869363/1250000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9242482301/10000000000) := cos_encl2 _ (3611/1024) (isub (-1161869363/1250000000) (-9242482301/10000000000) (imul_py (-185376617/200000000) (-1853721271/2000000000) pt174.1 hd19.1 (by norm_num)) (imul_nx (-13062027/5000000000) (13062027/5000000000) pt174.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-3818011933/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-3688900467/10000000000) := sin_encl2 _ (3611/1024) (iadd (-3818011933/10000000000) (-3688900467/10000000000) (imul_py (-469187707/1250000000) (-469176343/1250000000) pt174.2 hd19.1 (by norm_num)) (imul_nx (-64510277/10000000000) (64510277/10000000000) pt174.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-995107487/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-195634559/1000000000) := imul_px (-995107487/5000000000) (-195634559/1000000000) hp19 hc19 (by norm_num)
  have hi19 : (-102188023/1250000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-156165063/2000000000) := imul_px (-102188023/1250000000) (-156165063/2000000000) hp19 hs19 (by norm_num)
  have hS19 : (-20351648143/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-9862861031/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (14129740317/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (361443741/125000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (864111/4194304) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1748567/8388608) := rpow_mid 20 (by norm_num) rp231 rp232 h1 h2
  have hx20 : (1877389/524288) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (1884787/524288) := imul_nn (1877389/524288) (1884787/524288) hT hL20 (by norm_num)
  have hd20 := dtrig _ (1837/512) (3699/524288) (by norm_num) hx20
  have hc20 : (-1810192897/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-561864667/625000000) := cos_encl2 _ (1837/512) (isub (-1810192897/2000000000) (-561864667/625000000) (imul_py (-9020511833/10000000000) (-2255071831/2500000000) pt175.1 hd20.1 (by norm_num)) (imul_nx (-7613163/2500000000) (7613163/2500000000) pt175.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-547491633/1250000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2126270557/5000000000) := sin_encl2 _ (1837/512) (iadd (-547491633/1250000000) (-2126270557/5000000000) (imul_py (-4316290803/10000000000) (-34529467/80000000) pt175.2 hd20.1 (by norm_num)) (imul_nx (-63642261/10000000000) (63642261/10000000000) pt175.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-1886632183/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1852086789/10000000000) := imul_px (-1886632183/10000000000) (-1852086789/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-912977031/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-876109017/10000000000) := imul_px (-912977031/10000000000) (-876109017/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-11119140163/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-21577808851/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (27346503603/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (28039390263/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3368647/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3408953/16777216) := rpow_mid 21 (by norm_num) rp233 rp234 h1 h2
  have hx21 : (3815931/1048576) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (3831301/1048576) := imul_nn (3815931/1048576) (3831301/1048576) hT hL21 (by norm_num)
  have hd21 := dtrig _ (1867/512) (7685/1048576) (by norm_num) hx21
  have hc21 : (-8787719793/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-2179145563/2500000000) := cos_encl2 _ (1867/512) (isub (-8787719793/10000000000) (-2179145563/2500000000) (imul_py (-8752268553/10000000000) (-2188008373/2500000000) pt176.1 hd21.1 (by norm_num)) (imul_nx (-886281/250000000) (886281/250000000) pt176.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-4901272013/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4772851573/10000000000) := sin_encl2 _ (1867/512) (iadd (-4901272013/10000000000) (-4772851573/10000000000) (imul_py (-4837126749/10000000000) (-4836996837/10000000000) pt176.2 hd21.1 (by norm_num)) (imul_nx (-4009079/625000000) (4009079/625000000) pt176.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-1785571799/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-437544117/2500000000) := imul_px (-1785571799/10000000000) (-437544117/2500000000) hp21 hc21 (by norm_num)
  have hi21 : (-24897167/250000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-479163293/5000000000) := imul_px (-24897167/250000000) (-479163293/5000000000) hp21 hs21 (by norm_num)
  have hS21 : (-192190817/80000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-23327985319/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (26350616923/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (27081063677/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (821753/4194304) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3326947/16777216) := rpow_mid 22 (by norm_num) rp235 rp236 h1 h2
  have hx22 : (1937119/524288) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (1944865/524288) := imul_nn (1937119/524288) (1944865/524288) hT hL22 (by norm_num)
  have hd22 := dtrig _ (3791/1024) (3873/524288) (by norm_num) hx22
  have hc22 : (-2127217979/2500000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-8430092099/10000000000) := cos_encl2 _ (3791/1024) (isub (-2127217979/2500000000) (-8430092099/10000000000) (imul_py (-1693919511/2000000000) (-423468323/500000000) pt177.1 hd22.1 (by norm_num)) (imul_nx (-39274361/10000000000) (39274361/10000000000) pt177.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-107582727/200000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-5253858719/10000000000) := sin_encl2 _ (3791/1024) (iadd (-107582727/200000000) (-5253858719/10000000000) (imul_py (-5316570067/10000000000) (-2658212501/5000000000) pt177.2 hd22.1 (by norm_num)) (imul_nx (-62566283/10000000000) (62566283/10000000000) pt177.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-337464403/2000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-1651633613/10000000000) := imul_px (-337464403/2000000000) (-1651633613/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-133336347/1250000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1029342213/10000000000) := imul_px (-133336347/1250000000) (-1029342213/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-1285558707/500000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-6244904733/2500000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (25283926147/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (3256465183/1250000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (401357/2097152) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1625215/8388608) := rpow_mid 23 (by norm_num) rp237 rp238 h1 h2
  have hx23 : (3929953/1048576) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (3945631/1048576) := imul_nn (3929953/1048576) (3945631/1048576) hT hL23 (by norm_num)
  have hd23 := dtrig _ (7691/2048) (7839/1048576) (by norm_num) hx23
  have hc23 : (-8217834217/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-4065744939/5000000000) := cos_encl2 _ (7691/2048) (isub (-8217834217/10000000000) (-4065744939/5000000000) (imul_py (-8174776267/10000000000) (-2043636957/2500000000) pt178.1 hd23.1 (by norm_num)) (imul_nx (-861159/200000000) (861159/200000000) pt178.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-5820716971/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-569832917/1000000000) := sin_encl2 _ (7691/2048) (iadd (-5820716971/10000000000) (-569832917/1000000000) (imul_py (-1151920709/2000000000) (-1439860649/2500000000) pt178.2 hd23.1 (by norm_num)) (imul_nx (-30556713/5000000000) (30556713/5000000000) pt178.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-398032291/2500000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-1556220237/10000000000) := imul_px (-398032291/2500000000) (-1556220237/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-1127709929/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-1090557241/10000000000) := imul_px (-1127709929/10000000000) (-1090557241/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (-3412912913/1250000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-26535839169/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (12078108109/5000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (24961164223/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (784899/4194304) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (794705/4194304) := rpow_mid 24 (by norm_num) rp239 rp240 h1 h2
  have hx24 : (1991581/524288) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (1999459/524288) := imul_nn (1991581/524288) (1999459/524288) hT hL24 (by norm_num)
  have hd24 := dtrig _ (7795/2048) (3939/524288) (by norm_num) hx24
  have hc24 : (-7918217963/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (-782532799/1000000000) := cos_encl2 _ (7795/2048) (isub (-7918217963/10000000000) (-782532799/1000000000) (imul_py (-7871884061/10000000000) (-1967915473/2500000000) pt179.1 hd24.1 (by norm_num)) (imul_nx (-23166951/5000000000) (23166951/5000000000) pt179.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24 : (-778283461/1250000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (-1526952493/2500000000) := sin_encl2 _ (7795/2048) (iadd (-778283461/1250000000) (-1526952493/2500000000) (imul_py (-3083562929/5000000000) (-3083475901/5000000000) pt179.2 hd24.1 (by norm_num)) (imul_nx (-5914183/1000000000) (5914183/1000000000) pt179.1 hd24.2 (by norm_num)) (by norm_num))
  have hr24 : (-750142027/5000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (-732194437/5000000000) := imul_px (-750142027/5000000000) (-732194437/5000000000) hp24 hc24 (by norm_num)
  have hi24 : (-4608227/39062500) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (-1142981991/10000000000) := imul_px (-4608227/39062500) (-1142981991/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (-14401793679/5000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (-28000228043/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (11488255053/5000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (2977272779/1250000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (768183/4194304) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (48619/262144) := rpow_mid 25 (by norm_num) rp241 rp242 h1 h2
  have hx25 : (1008549/262144) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (1012571/262144) := imul_nn (1008549/262144) (1012571/262144) hT hL25 (by norm_num)
  have hd25 := dtrig _ (7895/2048) (2011/262144) (by norm_num) hx25
  have hc25 : (-1522338731/2000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (-938883571/1250000000) := cos_encl2 _ (7895/2048) (isub (-1522338731/2000000000) (-938883571/1250000000) (imul_py (-189037309/250000000) (-7561269863/10000000000) pt180.1 hd25.1 (by norm_num)) (imul_nx (-10040259/2000000000) (10040259/2000000000) pt180.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25 : (-412624941/625000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (-3242896347/5000000000) := sin_encl2 _ (7895/2048) (iadd (-412624941/625000000) (-3242896347/5000000000) (imul_py (-3271996077/5000000000) (-1635949899/2500000000) pt180.2 hd25.1 (by norm_num)) (imul_nx (-29003451/5000000000) (29003451/5000000000) pt180.1 hd25.2 (by norm_num)) (by norm_num))
  have hr25 : (-1411716209/10000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (-1375645443/10000000000) := imul_px (-1411716209/10000000000) (-1375645443/10000000000) hp25 hc25 (by norm_num)
  have hi25 : (-1224451417/10000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (-118786709/1000000000) := imul_px (-1224451417/10000000000) (-118786709/1000000000) hp25 hs25 (by norm_num)
  have hS25 : (-30215303567/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (-14687936743/5000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (21752058689/10000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (11315157571/5000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (376229/2097152) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (3048387/16777216) := rpow_mid 26 (by norm_num) rp243 rp244 h1 h2
  have hx26 : (4083149/1048576) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (4099635/1048576) := imul_nn (4083149/1048576) (4099635/1048576) hT hL26 (by norm_num)
  have hd26 := dtrig _ (7991/2048) (8243/1048576) (by norm_num) hx26
  have hc26 : (-7300721303/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-3596076661/5000000000) := cos_encl2 _ (7991/2048) (isub (-7300721303/10000000000) (-3596076661/5000000000) (imul_py (-1811637317/2500000000) (-7246325357/10000000000) pt181.1 hd26.1 (by norm_num)) (imul_nx (-10834407/2000000000) (10834407/2000000000) pt181.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26 : (-6948085313/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (-1366788029/2000000000) := sin_encl2 _ (7991/2048) (iadd (-6948085313/10000000000) (-1366788029/2000000000) (imul_py (-6891119193/10000000000) (-1378181253/2000000000) pt181.2 hd26.1 (by norm_num)) (imul_nx (-1424153/250000000) (1424153/250000000) pt181.1 hd26.2 (by norm_num)) (by norm_num))
  have hr26 : (-1326526637/10000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-129027207/1000000000) := imul_px (-1326526637/10000000000) (-129027207/1000000000) hp26 hc26 (by norm_num)
  have hi26 : (-631226687/5000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (-1226008637/10000000000) := imul_px (-631226687/5000000000) (-1226008637/10000000000) hp26 hs26 (by norm_num)
  have hS26 : (-7885457551/2500000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (-7666536389/2500000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (4097921063/2000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (4280861301/2000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (1475261/8388608) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (1494379/8388608) := rpow_mid 27 (by norm_num) rp289 rp290 h1 h2
  have hx27 : (4130893/1048576) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (4147123/1048576) := imul_nn (4130893/1048576) (4147123/1048576) hT hL27 (by norm_num)
  have hd27 := dtrig _ (2021/512) (8115/1048576) (by norm_num) hx27
  have hc27 : (-139641629/200000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-274809229/400000000) := cos_encl2 _ (2021/512) (isub (-139641629/200000000) (-274809229/400000000) (imul_py (-6926259797/10000000000) (-3463026189/5000000000) pt182.1 hd27.1 (by norm_num)) (imul_nx (-55821653/10000000000) (55821653/10000000000) pt182.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27 : (-1816643007/2500000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (-7159150443/10000000000) := sin_encl2 _ (2021/512) (iadd (-1816643007/2500000000) (-7159150443/10000000000) (imul_py (-3606484619/5000000000) (-7212753233/10000000000) pt182.2 hd27.1 (by norm_num)) (imul_nx (-5360279/1000000000) (5360279/1000000000) pt182.1 hd27.2 (by norm_num)) (by norm_num))
  have hr27 : (-1243814933/10000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-60411593/500000000) := imul_px (-1243814933/10000000000) (-60411593/500000000) hp27 hc27 (by norm_num)
  have hi27 : (-1294495183/10000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (-1259042673/10000000000) := imul_px (-1294495183/10000000000) (-1259042673/10000000000) hp27 hs27 (by norm_num)
  have hS27 : (-32785645137/10000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (-3984297177/1250000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (4798777533/2500000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (2518157979/1250000000) := SI_step 26 hI26 hi27 (by norm_num)
  have e1 := imul_nx (150656237/100000000) (15624409011/10000000000) hM hS27 (by norm_num)
  have e2 := imul_nn (22944155079/10000000000) (24174316599/10000000000) hT hI27 (by norm_num)
  have e3 := icmul (-33583003191/10000000000) (-1631113011/500000000) (((27:ℕ)):ℝ) (by positivity) hr27 (by norm_num)
  have hPR : (1106693897/2500000000) ≤ PRe 27 σ t ∧ PRe 27 σ t ≤ (717646539/1000000000) := iadd (1106693897/2500000000) (717646539/1000000000) (iadd (38009778779/10000000000) (3979872561/1000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-7868554833/2000000000) (-7619968351/2000000000) hT hS27 (by norm_num)
  have f2 := imul_py (-1920095459/2000000000) (-9072688773/10000000000) hM hI27 (by norm_num)
  have f3 := icmul (-34951369941/10000000000) (-33994152171/10000000000) (((27:ℕ)):ℝ) (by positivity) hi27 (by norm_num)
  have hPI : (3724066779/10000000000) ≤ PIm 27 σ t ∧ PIm 27 σ t ≤ (6452005481/10000000000) := isub (3724066779/10000000000) (6452005481/10000000000) (isub (-1891880337/625000000) (-1424968223/500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1106693897/2500000000)^2 ≤ PRe 27 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3724066779/10000000000)^2 ≤ PIm 27 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 27 σ t (67/128) (135/256) (6/5) (1494379/8388608) (1106693897/2500000000) (3724066779/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp27.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx7 (σ t : ℝ) (h1 : (135/256) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (153/128) ≤ t) (h4 : t ≤ (6/5)) : ZC σ t := by
  refine ⟨24, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (153/128) ≤ t ∧ t ≤ (6/5) := ⟨h3, h4⟩
  have hM : (-121/256) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11640555/16777216) := rpow_mid 2 (by norm_num) rp245 rp246 h1 h2
  have hx2 : (868619/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (872181/1048576) := imul_nn (868619/1048576) (872181/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (425/512) (1781/1048576) (by norm_num) hx2
  have hc2 : (6735636721/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (845089461/1250000000) := cos_encl2 _ (425/512) (isub (6735636721/10000000000) (845089461/1250000000) (imul_nn (6748171337/10000000000) (421761317/625000000) pt157.1 hd2.1 (by norm_num)) (imul_px (-1566827/1250000000) (1566827/1250000000) pt157.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1473673709/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (7391302681/10000000000) := sin_encl2 _ (425/512) (iadd (1473673709/2000000000) (7391302681/10000000000) (imul_nn (737983029/1000000000) (922480117/1250000000) pt157.2 hd2.1 (by norm_num)) (imul_px (-2292349/2000000000) (2292349/2000000000) pt157.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4660756103/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (586349389/1250000000) := imul_nn (4660756103/10000000000) (586349389/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (995816/1953125) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (641039501/1250000000) := imul_nn (995816/1953125) (641039501/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (14660756103/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1836349389/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (995816/1953125) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (641039501/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9399681/16777216) := rpow_mid 3 (by norm_num) rp247 rp248 h1 h2
  have hx3 : (688487/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (691353/524288) := imul_nn (688487/524288) (691353/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2695/2048) (1433/524288) (by norm_num) hx3
  have hc3 : (2494818257/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (636931573/2500000000) := cos_encl2 _ (2695/2048) (isub (2494818257/10000000000) (636931573/2500000000) (imul_nn (504253513/2000000000) (315159623/1250000000) pt158.1 hd3.1 (by norm_num)) (imul_px (-6612327/2500000000) (6612327/2500000000) pt158.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4835006171/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4841915477/5000000000) := sin_encl2 _ (2695/2048) (iadd (4835006171/5000000000) (4841915477/5000000000) (imul_nn (4838451787/5000000000) (4838469861/5000000000) pt158.2 hd3.1 (by norm_num)) (imul_px (-215351/312500000) (215351/312500000) pt158.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1391772143/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (356850243/2500000000) := imul_nn (1391772143/10000000000) (356850243/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (21072511/39062500) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1356377033/2500000000) := imul_nn (21072511/39062500) (1356377033/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (8026264123/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (4029549021/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (40988831/39062500) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (527691207/500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8076579/16777216) := rpow_mid 4 (by norm_num) rp249 rp250 h1 h2
  have hx4 : (868619/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (872181/524288) := imul_nn (868619/524288) (872181/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (425/256) (1781/524288) (by norm_num) hx4
  have hc4 : (-231561197/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-429285477/5000000000) := cos_encl2 _ (425/256) (isub (-231561197/2500000000) (-429285477/5000000000) (imul_py (-446205223/5000000000) (-55775331/625000000) pt159.1 hd4.1 (by norm_num)) (imul_px (-16917171/5000000000) (16917171/5000000000) pt159.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (1991402321/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (996313209/1000000000) := sin_encl2 _ (425/256) (iadd (1991402321/2000000000) (996313209/1000000000) (imul_nn (9960043113/10000000000) (4980050291/5000000000) pt159.2 hd4.1 (by norm_num)) (imul_nx (-757877/2500000000) (757877/2500000000) pt159.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-6967121/156250000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-411085051/10000000000) := imul_px (-6967121/156250000) (-411085051/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4767431981/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (299766747/625000000) := imul_nn (4767431981/10000000000) (299766747/625000000) hp4 hs4 (by norm_num)
  have hS4 : (7803316251/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (15707111033/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (15260572717/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3837523023/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7179969/16777216) := rpow_mid 5 (by norm_num) rp251 rp252 h1 h2
  have hx5 : (1008615/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1012761/524288) := imul_nn (1008615/524288) (1012761/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (987/512) (2073/524288) (by norm_num) hx5
  have hc5 : (-3531116371/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-27655957/80000000) := cos_encl2 _ (987/512) (isub (-3531116371/10000000000) (-27655957/80000000) (imul_py (-698813831/2000000000) (-3494041841/10000000000) pt160.1 hd5.1 (by norm_num)) (imul_px (-2315451/625000000) (2315451/625000000) pt160.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4677911127/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9383526133/10000000000) := sin_encl2 _ (987/512) (iadd (4677911127/5000000000) (9383526133/10000000000) (imul_nn (2342409393/2500000000) (1873942163/2000000000) pt160.2 hd5.1 (by norm_num)) (imul_nx (-6907659/5000000000) (6907659/5000000000) pt160.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-1511174803/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-183772587/1250000000) := imul_px (-1511174803/10000000000) (-183772587/1250000000) hp5 hc5 (by norm_num)
  have hi5 : (1989408543/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4015769169/10000000000) := imul_nn (1989408543/5000000000) (4015769169/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (14095457699/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (14236930337/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (19239389803/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19365861261/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6521791/16777216) := rpow_mid 6 (by norm_num) rp253 rp254 h1 h2
  have hx6 : (561437/262144) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (563683/262144) := imul_nn (561437/262144) (563683/262144) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4395/2048) (1123/262144) (by norm_num) hx6
  have hc6 : (-219038791/400000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2702014381/5000000000) := cos_encl2 _ (4395/2048) (isub (-219038791/400000000) (-2702014381/5000000000) (imul_py (-1360006057/2500000000) (-5439974309/10000000000) pt161.1 hd6.1 (by norm_num)) (imul_px (-35945547/10000000000) (35945547/10000000000) pt161.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (130741483/156250000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (8414141003/10000000000) := sin_encl2 _ (4395/2048) (iadd (130741483/156250000) (8414141003/10000000000) (imul_nn (419537973/500000000) (1678167291/2000000000) pt161.2 hd6.1 (by norm_num)) (imul_nx (-5826137/2500000000) (5826137/2500000000) pt161.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-532167113/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-2086049679/10000000000) := imul_px (-532167113/2500000000) (-2086049679/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (3229984037/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (81770523/250000000) := imul_nn (3229984037/10000000000) (81770523/250000000) hp6 hs6 (by norm_num)
  have hS6 : (11966789247/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (6075440329/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (280867173/125000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22636682181/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (93947/262144) := rpow_mid 7 (by norm_num) rp255 rp256 h1 h2
  have hx7 : (2438957/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2448595/1048576) := imul_nn (2438957/1048576) (2448595/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4773/2048) (4819/1048576) (by norm_num) hx7
  have hc7 : (-69208667/100000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-6854156009/10000000000) := cos_encl2 _ (4773/2048) (isub (-69208667/100000000) (-6854156009/10000000000) (imul_py (-6887547723/10000000000) (-3443737493/5000000000) pt162.1 hd7.1 (by norm_num)) (imul_px (-33318977/10000000000) (33318977/10000000000) pt162.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (7218213831/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (7281597381/10000000000) := sin_encl2 _ (4773/2048) (iadd (7218213831/10000000000) (7281597381/10000000000) (imul_nn (1812466831/2500000000) (453121493/625000000) pt162.2 hd7.1 (by norm_num)) (imul_nx (-31653493/10000000000) (31653493/10000000000) pt162.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-2480295807/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-2437785223/10000000000) := imul_px (-2480295807/10000000000) (-2437785223/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (513453589/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2609574239/10000000000) := imul_nn (513453589/2000000000) (2609574239/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (7411323/7812500) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1942619087/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (5007328357/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1262312821/500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2801891/8388608) := rpow_mid 8 (by norm_num) rp257 rp258 h1 h2
  have hx8 : (2605857/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2616543/1048576) := imul_nn (2605857/1048576) (2616543/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (1275/512) (5343/1048576) (by norm_num) hx8
  have hc8 : (-7983502761/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7921615053/10000000000) := cos_encl2 _ (1275/512) (isub (-7983502761/10000000000) (-7921615053/10000000000) (imul_py (-248519079/312500000) (-3976253643/5000000000) pt163.1 hd8.1 (by norm_num)) (imul_px (-30892233/10000000000) (30892233/10000000000) pt163.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3011035209/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (6103193891/10000000000) := sin_encl2 _ (1275/512) (iadd (3011035209/5000000000) (6103193891/10000000000) (imul_nn (6062592801/10000000000) (1515667877/2500000000) pt163.2 hd8.1 (by norm_num)) (imul_nx (-40522383/10000000000) (40522383/10000000000) pt163.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1333290609/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-656125631/2500000000) := imul_px (-1333290609/5000000000) (-656125631/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (1995166251/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2038536553/10000000000) := imul_nn (1995166251/10000000000) (2038536553/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (3409956111/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (7088592911/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (6757952009/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (27284792973/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (1316577/4194304) := rpow_mid 9 (by norm_num) rp259 rp260 h1 h2
  have hx9 : (2753587/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2764749/1048576) := imul_nn (2753587/1048576) (2764749/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5389/2048) (5581/1048576) (by norm_num) hx9
  have hc9 : (-1750448639/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8700130791/10000000000) := cos_encl2 _ (5389/2048) (isub (-1750448639/2000000000) (-8700130791/10000000000) (imul_py (-4363124397/5000000000) (-1090765649/1250000000) pt164.1 hd9.1 (by norm_num)) (imul_px (-25994401/10000000000) (25994401/10000000000) pt164.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (2418698133/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (4930355603/10000000000) := sin_encl2 _ (5389/2048) (iadd (2418698133/5000000000) (4930355603/10000000000) (imul_nn (976768269/2000000000) (1220977631/2500000000) pt164.2 hd9.1 (by norm_num)) (imul_nx (-46445079/10000000000) (46445079/10000000000) pt164.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-1373648893/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-169224881/625000000) := imul_px (-1373648893/5000000000) (-169224881/625000000) hp9 hc9 (by norm_num)
  have hi9 : (150546299/1000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (773810481/5000000000) := imul_nn (150546299/1000000000) (773810481/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (1018153609/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (876198963/2000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (14268635513/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (5766482787/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2490843/8388608) := rpow_mid 10 (by norm_num) rp261 rp262 h1 h2
  have hx10 : (721501/262144) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (724387/262144) := imul_nn (721501/262144) (724387/262144) hT hL10 (by norm_num)
  have hd10 := dtrig _ (353/128) (1443/262144) (by norm_num) hx10
  have hc10 : (-9293169487/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-9251807379/10000000000) := cos_encl2 _ (353/128) (isub (-9293169487/10000000000) (-9251807379/10000000000) (imul_py (-370902347/400000000) (-9272418191/10000000000) pt165.1 hd10.1 (by norm_num)) (imul_px (-5152703/2500000000) (5152703/2500000000) pt165.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (3693184527/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1897662431/5000000000) := sin_encl2 _ (353/128) (iadd (3693184527/10000000000) (1897662431/5000000000) (imul_nn (374422633/1000000000) (3744283059/10000000000) pt165.2 hd10.1 (by norm_num)) (imul_nx (-51041803/10000000000) (51041803/10000000000) pt165.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-344929489/1250000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-21780423/80000000) := imul_px (-344929489/1250000000) (-21780423/80000000) hp10 hc10 (by norm_num)
  have hi10 : (543401399/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1126951977/10000000000) := imul_nn (543401399/5000000000) (1126951977/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (328294631/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (82922097/500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (925752307/312500000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (3744920739/1250000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4737489/16777216) := rpow_mid 11 (by norm_num) rp263 rp264 h1 h2
  have hx11 : (375683/131072) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (377213/131072) := imul_nn (375683/131072) (377213/131072) hT hL11 (by norm_num)
  have hd11 := dtrig _ (2941/1024) (765/131072) (by norm_num) hx11
  have hc11 : (-4827261403/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-9623276881/10000000000) := cos_encl2 _ (2941/1024) (isub (-4827261403/5000000000) (-9623276881/10000000000) (imul_py (-9638981931/10000000000) (-2409704439/2500000000) pt166.1 hd11.1 (by norm_num)) (imul_px (-124327/80000000) (124327/80000000) pt166.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (2606407381/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2718968317/10000000000) := sin_encl2 _ (2941/1024) (iadd (2606407381/10000000000) (2718968317/10000000000) (imul_nn (665666293/2500000000) (1331355263/5000000000) pt166.2 hd11.1 (by norm_num)) (imul_nx (-56257791/10000000000) (56257791/10000000000) pt166.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-1363104451/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2692048511/10000000000) := imul_px (-1363104451/5000000000) (-2692048511/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (182281337/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (767772347/10000000000) := imul_nn (182281337/2500000000) (767772347/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (-706515189/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (-1033606571/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (7588299793/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (30727138259/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2262511/8388608) := rpow_mid 12 (by norm_num) rp265 rp266 h1 h2
  have hx12 : (1557261/524288) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1563379/524288) := imul_nn (1557261/524288) (1563379/524288) hT hL12 (by norm_num)
  have hd12 := dtrig _ (6095/2048) (3059/524288) (by norm_num) hx12
  have hc12 : (-9872943957/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-985354953/1000000000) := cos_encl2 _ (6095/2048) (isub (-9872943957/10000000000) (-985354953/1000000000) (imul_py (-9863330687/10000000000) (-24657907/25000000) pt167.1 hd12.1 (by norm_num)) (imul_px (-961327/1000000000) (961327/1000000000) pt167.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (1590060593/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1705185413/10000000000) := sin_encl2 _ (6095/2048) (iadd (1590060593/10000000000) (1705185413/10000000000) (imul_nn (82380449/500000000) (823818513/5000000000) pt167.2 hd12.1 (by norm_num)) (imul_nx (-57548387/10000000000) (57548387/10000000000) pt167.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-665713677/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2631948627/10000000000) := imul_px (-665713677/2500000000) (-2631948627/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (424715761/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (459909529/10000000000) := imul_nn (424715761/10000000000) (459909529/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-2037942543/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-1832777599/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (30777914933/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (7796761947/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4337995/16777216) := rpow_mid 13 (by norm_num) rp267 rp268 h1 h2
  have hx13 : (1607265/524288) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1613727/524288) := imul_nn (1607265/524288) (1613727/524288) hT hL13 (by norm_num)
  have hd13 := dtrig _ (6291/2048) (3231/524288) (by norm_num) hx13
  have hc13 : (-1995987597/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1994230121/2000000000) := cos_encl2 _ (6291/2048) (isub (-1995987597/2000000000) (-1994230121/2000000000) (imul_py (-997563901/1000000000) (-498772479/500000000) pt168.1 hd13.1 (by norm_num)) (imul_px (-171959/400000000) (171959/400000000) pt168.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (39756033/625000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (75906239/1000000000) := sin_encl2 _ (6291/2048) (iadd (39756033/625000000) (75906239/1000000000) (imul_nn (139514567/2000000000) (697586083/10000000000) pt168.2 hd13.1 (by norm_num)) (imul_nx (-61476307/10000000000) (61476307/10000000000) pt168.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2580459183/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-638120461/2500000000) := imul_px (-2580459183/10000000000) (-638120461/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (32566449/2000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (98133351/5000000000) := imul_nn (32566449/2000000000) (98133351/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-6656344269/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-3109018521/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (15470373589/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (3138331449/1000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4171735/16777216) := rpow_mid 14 (by norm_num) rp269 rp270 h1 h2
  have hx14 : (3307649/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3320703/1048576) := imul_nn (3307649/1048576) (3320703/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (6473/2048) (6527/1048576) (by norm_num) hx14
  have hc14 : (-9999371023/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-199936113/200000000) := cos_encl2 _ (6473/2048) (isub (-9999371023/10000000000) (-199936113/200000000) (imul_py (-1999637037/2000000000) (-156218617/156250000) pt169.1 hd14.1 (by norm_num)) (imul_nx (-592919/5000000000) (592919/5000000000) pt169.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (-252742279/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-128268533/10000000000) := sin_encl2 _ (6473/2048) (iadd (-252742279/10000000000) (-128268533/10000000000) (imul_py (-47626813/2500000000) (-4762589/250000000) pt169.2 hd14.1 (by norm_num)) (imul_nx (-62235027/10000000000) (62235027/10000000000) pt169.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-248639143/1000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-307532107/1250000000) := imul_px (-248639143/1000000000) (-307532107/1250000000) hp14 hc14 (by norm_num)
  have hi14 : (-62845577/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-31567437/10000000000) := imul_px (-62845577/10000000000) (-31567437/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-9142735699/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-4339146949/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (30877901601/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (31351747053/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3980349/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4022683/16777216) := rpow_mid 15 (by norm_num) rp271 rp272 h1 h2
  have hx15 : (848473/262144) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (851879/262144) := imul_nn (848473/262144) (851879/262144) hT hL15 (by norm_num)
  have hd15 := dtrig _ (3321/1024) (1703/262144) (by norm_num) hx15
  have hc15 : (-9955047753/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-9941663471/10000000000) := cos_encl2 _ (3321/1024) (isub (-9955047753/10000000000) (-9941663471/10000000000) (imul_py (-4974230289/5000000000) (-4974125323/5000000000) pt170.1 hd15.1 (by norm_num)) (imul_nx (-263487/400000000) (263487/400000000) pt170.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (-215719597/2000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-949317641/10000000000) := sin_encl2 _ (3321/1024) (iadd (-215719597/2000000000) (-949317641/10000000000) (imul_py (-7921629/78125000) (-506973557/5000000000) pt170.2 hd15.1 (by norm_num)) (imul_nx (-64629473/10000000000) (64629473/10000000000) pt170.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-1193463843/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-1179316349/5000000000) := imul_px (-1193463843/5000000000) (-1179316349/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (-258616077/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-45044607/2000000000) := imul_px (-258616077/10000000000) (-45044607/2000000000) hp15 hs15 (by norm_num)
  have hS15 : (-2305932677/2000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-2759231649/2500000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (7654821381/2500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (15563262009/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3846191/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3888079/16777216) := rpow_mid 16 (by norm_num) rp273 rp274 h1 h2
  have hx16 : (434387/131072) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (436141/131072) := imul_nn (434387/131072) (436141/131072) hT hL16 (by norm_num)
  have hd16 := dtrig _ (6801/2048) (877/131072) (by norm_num) hx16
  have hc16 : (-9851778229/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-4913852283/5000000000) := cos_encl2 _ (6801/2048) (isub (-9851778229/10000000000) (-4913852283/5000000000) (imul_py (-9839851529/10000000000) (-4919815633/5000000000) pt171.1 hd16.1 (by norm_num)) (imul_nx (-119267/100000000) (119267/100000000) pt171.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-462085657/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-858313123/5000000000) := sin_encl2 _ (6801/2048) (iadd (-462085657/2500000000) (-858313123/5000000000) (imul_py (-445626097/2500000000) (-891232243/5000000000) pt171.2 hd16.1 (by norm_num)) (imul_nx (-411489/62500000) (411489/62500000) pt171.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-1141562821/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-281626201/1250000000) := imul_px (-1141562821/5000000000) (-281626201/1250000000) hp16 hc16 (by norm_num)
  have hi16 : (-428348909/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-393538023/10000000000) := imul_px (-428348909/10000000000) (-393538023/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (-13812789027/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-3322484051/2500000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (6038187323/2000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (6146597199/2000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3724291/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3765743/16777216) := rpow_mid 17 (by norm_num) rp275 rp276 h1 h2
  have hx17 : (221923/65536) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (222813/65536) := imul_nn (221923/65536) (222813/65536) hT hL17 (by norm_num)
  have hd17 := dtrig _ (6949/2048) (445/65536) (by norm_num) hx17
  have hc17 : (-9702363643/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-9668348223/10000000000) := cos_encl2 _ (6949/2048) (isub (-9702363643/10000000000) (-9668348223/10000000000) (imul_py (-4842733787/5000000000) (-2421311073/2500000000) pt172.1 hd17.1 (by norm_num)) (imul_nx (-16896069/10000000000) (16896069/10000000000) pt172.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-31926027/125000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-2422493023/10000000000) := sin_encl2 _ (6949/2048) (iadd (-31926027/125000000) (-2422493023/10000000000) (imul_py (-1244158137/5000000000) (-2488258909/10000000000) pt172.2 hd17.1 (by norm_num)) (imul_nx (-32882943/5000000000) (32882943/5000000000) pt172.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-108887577/500000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-2146228687/10000000000) := imul_px (-108887577/500000000) (-2146228687/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (-71659811/1250000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-107551443/2000000000) := imul_px (-71659811/1250000000) (-107551443/2000000000) hp17 hs17 (by norm_num)
  have hS17 : (-15990540567/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-15436164891/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (29617658127/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1509761439/500000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3612901/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3653929/16777216) := rpow_mid 18 (by norm_num) rp277 rp278 h1 h2
  have hx18 : (1811361/524288) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1818719/524288) := imul_nn (1811361/524288) (1818719/524288) hT hL18 (by norm_num)
  have hd18 := dtrig _ (3545/1024) (3679/524288) (by norm_num) hx18
  have hc18 : (-594589851/625000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9469013997/10000000000) := cos_encl2 _ (3545/1024) (isub (-594589851/625000000) (-9469013997/10000000000) (imul_py (-4745671323/5000000000) (-9491108967/10000000000) pt173.1 hd18.1 (by norm_num)) (imul_nx (-2209497/1000000000) (2209497/1000000000) pt173.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-321531841/1000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-3082036809/10000000000) := sin_encl2 _ (3545/1024) (iadd (-321531841/1000000000) (-3082036809/10000000000) (imul_py (-3148716371/10000000000) (-24598741/78125000) pt173.2 hd18.1 (by norm_num)) (imul_nx (-66602039/10000000000) (66602039/10000000000) pt173.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-82877697/400000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-63722227/312500000) := imul_px (-82877697/400000000) (-63722227/312500000) hp18 hc18 (by norm_num)
  have hi18 : (-700267863/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-331851657/5000000000) := imul_px (-700267863/10000000000) (-331851657/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (-1128905187/625000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-3495055231/2000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3614673783/1250000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (14765762733/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3510603/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3551219/16777216) := rpow_mid 19 (by norm_num) rp279 rp280 h1 h2
  have hx19 : (1845183/524288) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (1852481/524288) := imul_nn (1845183/524288) (1852481/524288) hT hL19 (by norm_num)
  have hd19 := dtrig _ (3611/1024) (3649/524288) (by norm_num) hx19
  have hc19 : (-1161869363/1250000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9242482301/10000000000) := cos_encl2 _ (3611/1024) (isub (-1161869363/1250000000) (-9242482301/10000000000) (imul_py (-185376617/200000000) (-1853721271/2000000000) pt174.1 hd19.1 (by norm_num)) (imul_nx (-13062027/5000000000) (13062027/5000000000) pt174.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-3818011933/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-3688900467/10000000000) := sin_encl2 _ (3611/1024) (iadd (-3818011933/10000000000) (-3688900467/10000000000) (imul_py (-469187707/1250000000) (-469176343/1250000000) pt174.2 hd19.1 (by norm_num)) (imul_nx (-64510277/10000000000) (64510277/10000000000) pt174.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-1967455177/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-966986599/5000000000) := imul_px (-1967455177/10000000000) (-966986599/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (-80815533/1000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-771895947/10000000000) := imul_px (-80815533/1000000000) (-771895947/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-20029938169/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-19409249353/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (14054617467/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (28759629519/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (427029/2097152) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3456449/16777216) := rpow_mid 20 (by norm_num) rp281 rp282 h1 h2
  have hx20 : (1877389/524288) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (1884787/524288) := imul_nn (1877389/524288) (1884787/524288) hT hL20 (by norm_num)
  have hd20 := dtrig _ (1837/512) (3699/524288) (by norm_num) hx20
  have hc20 : (-1810192897/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-561864667/625000000) := cos_encl2 _ (1837/512) (isub (-1810192897/2000000000) (-561864667/625000000) (imul_py (-9020511833/10000000000) (-2255071831/2500000000) pt175.1 hd20.1 (by norm_num)) (imul_nx (-7613163/2500000000) (7613163/2500000000) pt175.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-547491633/1250000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2126270557/5000000000) := sin_encl2 _ (1837/512) (iadd (-547491633/1250000000) (-2126270557/5000000000) (imul_py (-4316290803/10000000000) (-34529467/80000000) pt175.2 hd20.1 (by norm_num)) (imul_nx (-63642261/10000000000) (63642261/10000000000) pt175.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-932341729/5000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-366107951/2000000000) := imul_px (-932341729/5000000000) (-366107951/2000000000) hp20 hc20 (by norm_num)
  have hi20 : (-902355627/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-865916433/10000000000) := imul_px (-902355627/10000000000) (-865916433/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-21894621627/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-5309947277/2500000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (27206879307/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (13946856543/5000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (1664411/8388608) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (842163/4194304) := rpow_mid 21 (by norm_num) rp283 rp284 h1 h2
  have hx21 : (3815931/1048576) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (3831301/1048576) := imul_nn (3815931/1048576) (3831301/1048576) hT hL21 (by norm_num)
  have hd21 := dtrig _ (1867/512) (7685/1048576) (by norm_num) hx21
  have hc21 : (-8787719793/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-2179145563/2500000000) := cos_encl2 _ (1867/512) (isub (-8787719793/10000000000) (-2179145563/2500000000) (imul_py (-8752268553/10000000000) (-2188008373/2500000000) pt176.1 hd21.1 (by norm_num)) (imul_nx (-886281/250000000) (886281/250000000) pt176.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-4901272013/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4772851573/10000000000) := sin_encl2 _ (1867/512) (iadd (-4901272013/10000000000) (-4772851573/10000000000) (imul_py (-4837126749/10000000000) (-4836996837/10000000000) pt176.2 hd21.1 (by norm_num)) (imul_nx (-4009079/625000000) (4009079/625000000) pt176.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-882231291/5000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-864742719/5000000000) := imul_px (-882231291/5000000000) (-864742719/5000000000) hp21 hc21 (by norm_num)
  have hi21 : (-984113203/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-189399401/2000000000) := imul_px (-984113203/10000000000) (-189399401/2000000000) hp21 hs21 (by norm_num)
  have hS21 : (-23659084209/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-11484637273/5000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (3277845763/1250000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (26946716081/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (1623781/8388608) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3287017/16777216) := rpow_mid 22 (by norm_num) rp285 rp286 h1 h2
  have hx22 : (1937119/524288) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (1944865/524288) := imul_nn (1937119/524288) (1944865/524288) hT hL22 (by norm_num)
  have hd22 := dtrig _ (3791/1024) (3873/524288) (by norm_num) hx22
  have hc22 : (-2127217979/2500000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-8430092099/10000000000) := cos_encl2 _ (3791/1024) (isub (-2127217979/2500000000) (-8430092099/10000000000) (imul_py (-1693919511/2000000000) (-423468323/500000000) pt177.1 hd22.1 (by norm_num)) (imul_nx (-39274361/10000000000) (39274361/10000000000) pt177.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-107582727/200000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-5253858719/10000000000) := sin_encl2 _ (3791/1024) (iadd (-107582727/200000000) (-5253858719/10000000000) (imul_py (-5316570067/10000000000) (-2658212501/5000000000) pt177.2 hd22.1 (by norm_num)) (imul_nx (-62566283/10000000000) (62566283/10000000000) pt177.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-333414157/2000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-1631811067/10000000000) := imul_px (-333414157/2000000000) (-1631811067/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-1053888359/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1016988273/10000000000) := imul_px (-1053888359/10000000000) (-1016988273/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-12663077497/5000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-24601085613/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (5033775549/2000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (405151997/156250000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (1585885/8388608) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (3210861/16777216) := rpow_mid 23 (by norm_num) rp287 rp288 h1 h2
  have hx23 : (3929953/1048576) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (3945631/1048576) := imul_nn (3929953/1048576) (3945631/1048576) hT hL23 (by norm_num)
  have hd23 := dtrig _ (7691/2048) (7839/1048576) (by norm_num) hx23
  have hc23 : (-8217834217/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-4065744939/5000000000) := cos_encl2 _ (7691/2048) (isub (-8217834217/10000000000) (-4065744939/5000000000) (imul_py (-8174776267/10000000000) (-2043636957/2500000000) pt178.1 hd23.1 (by norm_num)) (imul_nx (-861159/200000000) (861159/200000000) pt178.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-5820716971/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-569832917/1000000000) := sin_encl2 _ (7691/2048) (iadd (-5820716971/10000000000) (-569832917/1000000000) (imul_py (-1151920709/2000000000) (-1439860649/2500000000) pt178.2 hd23.1 (by norm_num)) (imul_nx (-30556713/5000000000) (30556713/5000000000) pt178.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-1572747433/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-1537276247/10000000000) := imul_px (-1572747433/10000000000) (-1537276247/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-1113981791/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-1077281803/10000000000) := imul_px (-1113981791/10000000000) (-1077281803/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (-26898902427/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-1306918093/500000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (12027447977/5000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (4970489201/2000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3100861/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (3139601/16777216) := rpow_mid 24 (by norm_num) rp291 rp292 h1 h2
  have hx24 : (1991581/524288) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (1999459/524288) := imul_nn (1991581/524288) (1999459/524288) hT hL24 (by norm_num)
  have hd24 := dtrig _ (7795/2048) (3939/524288) (by norm_num) hx24
  have hc24 : (-7918217963/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (-782532799/1000000000) := cos_encl2 _ (7795/2048) (isub (-7918217963/10000000000) (-782532799/1000000000) (imul_py (-7871884061/10000000000) (-1967915473/2500000000) pt179.1 hd24.1 (by norm_num)) (imul_nx (-23166951/5000000000) (23166951/5000000000) pt179.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24 : (-778283461/1250000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (-1526952493/2500000000) := sin_encl2 _ (7795/2048) (iadd (-778283461/1250000000) (-1526952493/2500000000) (imul_py (-3083562929/5000000000) (-3083475901/5000000000) pt179.2 hd24.1 (by norm_num)) (imul_nx (-5914183/1000000000) (5914183/1000000000) pt179.1 hd24.2 (by norm_num)) (by norm_num))
  have hr24 : (-740887077/5000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (-1446321867/10000000000) := imul_px (-740887077/5000000000) (-1446321867/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (-582575687/5000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (-225776073/2000000000) := imul_px (-582575687/5000000000) (-225776073/2000000000) hp24 hs24 (by norm_num)
  have hS24 : (-28380676581/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (-27584683727/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (1144487229/500000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (593089141/250000000) := SI_step 23 hI23 hi24 (by norm_num)
  have e1 := imul_nx (12930320497/10000000000) (6707152083/5000000000) hM hS24 (by norm_num)
  have e2 := imul_nn (13680198909/5000000000) (1779267423/625000000) hT hI24 (by norm_num)
  have e3 := icmul (-2222661231/625000000) (-4338965601/1250000000) (((24:ℕ)):ℝ) (by positivity) hr24 (by norm_num)
  have hPR : (4728138619/10000000000) ≤ PRe 24 σ t ∧ PRe 24 σ t ≤ (3585429063/5000000000) := iadd (4728138619/10000000000) (3585429063/5000000000) (iadd (8058143663/2000000000) (20941291467/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-17028405949/5000000000) (-32972317267/10000000000) hT hS24 (by norm_num)
  have f2 := imul_py (-11213091573/10000000000) (-10729567771/10000000000) hM hI24 (by norm_num)
  have f3 := icmul (-1747727061/625000000) (-677328219/250000000) (((24:ℕ)):ℝ) (by positivity) hi24 (by norm_num)
  have hPI : (3765884633/10000000000) ≤ PIm 24 σ t ∧ PIm 24 σ t ≤ (3102203641/5000000000) := isub (3765884633/10000000000) (3102203641/5000000000) (isub (-23327244127/10000000000) (-10879612847/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (4728138619/10000000000)^2 ≤ PRe 24 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3765884633/10000000000)^2 ≤ PIm 24 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 24 σ t (135/256) (17/32) (6/5) (3139601/16777216) (4728138619/10000000000) (3765884633/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp24.2 hdR hdI (by norm_num)

theorem cover (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (381/320) ≤ t) (h4 : t ≤ (6/5)) : ZC σ t := by
  rcases le_total σ (67/128) with g1 | g1
  · 
    rcases le_total t (153/128) with g2 | g2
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
    rcases le_total t (153/128) with g5 | g5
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

theorem zeta_ne_zero_rect (s : ℂ) : (33/64) ≤ s.re → s.re ≤ (17/32) → (381/320) ≤ |s.im| → |s.im| ≤ (6/5) → riemannZeta s ≠ 0 := by
  intro h1 h2 h0 h3
  exact zeta_of_ZC s (by linarith) (by linarith) (cover s.re |s.im| h1 h2 h0 h3)

end RB_T120_c81
end EM

#print axioms EM.RB_T120_c81.zeta_ne_zero_rect
