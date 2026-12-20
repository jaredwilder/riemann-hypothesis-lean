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

namespace RB_T120_c83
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

theorem pt0 : ((864027893/1250000000) ≤ Real.cos (827/1024) ∧ Real.cos (827/1024) ≤ (1382444629/2000000000)) ∧ ((3613210871/5000000000) ≤ Real.sin (827/1024) ∧ Real.sin (827/1024) ≤ (7226421743/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (5711001/8388608) ≤ (((2:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (71/128) 71 128 (5711001/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (11484027/16777216) :=
  rpow_hi 2 (by norm_num) (35/64) 70 128 (11484027/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((2869210267/10000000000) ≤ Real.cos (2621/2048) ∧ Real.cos (2621/2048) ≤ (717302567/2500000000)) ∧ ((1197442799/1250000000) ≤ Real.sin (2621/2048) ∧ Real.sin (2621/2048) ≤ (9579542393/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (9121507/16777216) ≤ (((3:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (71/128) 71 128 (9121507/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4600069/8388608) :=
  rpow_hi 3 (by norm_num) (35/64) 70 128 (4600069/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((-109839049/2500000000) ≤ Real.cos (3307/2048) ∧ Real.cos (3307/2048) ≤ (-87871239/2000000000)) ∧ ((2497585911/2500000000) ≤ Real.sin (3307/2048) ∧ Real.sin (3307/2048) ≤ (1998068729/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (3888075/8388608) ≤ (((4:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (71/128) 71 128 (3888075/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (7860831/16777216) :=
  rpow_hi 4 (by norm_num) (35/64) 70 128 (7860831/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-747669021/2500000000) ≤ Real.cos (3839/2048) ∧ Real.cos (3839/2048) ≤ (-2990676083/10000000000)) ∧ ((2385579811/2500000000) ≤ Real.sin (3839/2048) ∧ Real.sin (3839/2048) ≤ (1908463849/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (858855/2097152) ≤ (((5:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (71/128) 71 128 (858855/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (3478891/8388608) :=
  rpow_hi 5 (by norm_num) (35/64) 70 128 (3478891/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((-987014597/2000000000) ≤ Real.cos (2137/1024) ∧ Real.cos (2137/1024) ≤ (-616884123/1250000000)) ∧ ((8697416549/10000000000) ≤ Real.sin (2137/1024) ∧ Real.sin (2137/1024) ≤ (173948331/200000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (3104981/8388608) ≤ (((6:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (71/128) 71 128 (3104981/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (3148753/8388608) :=
  rpow_hi 6 (by norm_num) (35/64) 70 128 (3148753/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-3205018481/5000000000) ≤ Real.cos (2321/1024) ∧ Real.cos (2321/1024) ≤ (-6410036961/10000000000)) ∧ ((1918844479/2500000000) ≤ Real.sin (2321/1024) ∧ Real.sin (2321/1024) ≤ (7675377917/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (1425261/4194304) ≤ (((7:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (71/128) 71 128 (1425261/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (5788381/16777216) :=
  rpow_hi 7 (by norm_num) (35/64) 70 128 (5788381/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-376156823/500000000) ≤ Real.cos (4961/2048) ∧ Real.cos (4961/2048) ≤ (-7523136459/10000000000)) ∧ ((6588051139/10000000000) ≤ Real.sin (4961/2048) ∧ Real.sin (4961/2048) ≤ (329402557/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (5294037/16777216) ≤ (((8:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (71/128) 71 128 (5294037/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (5380749/16777216) :=
  rpow_hi 8 (by norm_num) (35/64) 70 128 (5380749/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((-8353526489/10000000000) ≤ Real.cos (2621/1024) ∧ Real.cos (2621/1024) ≤ (-1044190811/1250000000)) ∧ ((5497144277/10000000000) ≤ Real.sin (2621/1024) ∧ Real.sin (2621/1024) ≤ (2748572139/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (4959219/16777216) ≤ (((9:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (71/128) 71 128 (4959219/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (157659/524288) :=
  rpow_hi 9 (by norm_num) (35/64) 70 128 (157659/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((-8962904371/10000000000) ≤ Real.cos (5493/2048) ∧ Real.cos (5493/2048) ≤ (-896290437/1000000000)) ∧ ((2217337663/5000000000) ≤ Real.sin (5493/2048) ∧ Real.sin (5493/2048) ≤ (4434675327/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (2338849/8388608) ≤ (((10:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (71/128) 71 128 (2338849/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4762611/16777216) :=
  rpow_hi 10 (by norm_num) (35/64) 70 128 (4762611/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-4699218419/5000000000) ≤ Real.cos (715/256) ∧ Real.cos (715/256) ≤ (-9398436837/10000000000)) ∧ ((3416048157/10000000000) ≤ Real.sin (715/256) ∧ Real.sin (715/256) ≤ (1708024079/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (4436823/16777216) ≤ (((11:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (71/128) 71 128 (4436823/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4520729/16777216) :=
  rpow_hi 11 (by norm_num) (35/64) 70 128 (4520729/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-9696352577/10000000000) ≤ Real.cos (741/256) ∧ Real.cos (741/256) ≤ (-151505509/156250000)) ∧ ((97822261/400000000) ≤ Real.sin (741/256) ∧ Real.sin (741/256) ≤ (1222778263/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (4227769/16777216) ≤ (((12:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (71/128) 71 128 (4227769/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4310651/16777216) :=
  rpow_hi 12 (by norm_num) (35/64) 70 128 (4310651/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-4940980619/5000000000) ≤ Real.cos (6119/2048) ∧ Real.cos (6119/2048) ≤ (-9881961237/10000000000)) ∧ ((1531940631/10000000000) ≤ Real.sin (6119/2048) ∧ Real.sin (6119/2048) ≤ (191492579/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (505521/2097152) ≤ (((13:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (71/128) 71 128 (505521/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (2063015/8388608) :=
  rpow_hi 13 (by norm_num) (35/64) 70 128 (2063015/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((6891022353/10000000000) ≤ Real.cos (415/512) ∧ Real.cos (415/512) ≤ (3445511177/5000000000)) ∧ ((3623320677/5000000000) ≤ Real.sin (415/512) ∧ Real.sin (415/512) ≤ (1449328271/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt37 : ((141120057/500000000) ≤ Real.cos (2631/2048) ∧ Real.cos (2631/2048) ≤ (2822401141/10000000000)) ∧ ((1918687591/2000000000) ≤ Real.sin (2631/2048) ∧ Real.sin (2631/2048) ≤ (2398359489/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt38 : ((-251381093/5000000000) ≤ Real.cos (415/256) ∧ Real.cos (415/256) ≤ (-100552437/2000000000)) ∧ ((1248419189/1250000000) ≤ Real.sin (415/256) ∧ Real.sin (415/256) ≤ (9987353513/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt39 : ((-3065133427/10000000000) ≤ Real.cos (3855/2048) ∧ Real.cos (3855/2048) ≤ (-1532566713/5000000000)) ∧ ((4759331809/5000000000) ≤ Real.sin (3855/2048) ∧ Real.sin (3855/2048) ≤ (9518663619/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt40 : ((-626415441/1250000000) ≤ Real.cos (1073/512) ∧ Real.cos (1073/512) ≤ (-5011323527/10000000000)) ∧ ((4326853259/5000000000) ≤ Real.sin (1073/512) ∧ Real.sin (1073/512) ≤ (8653706519/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt41 : ((-810120901/1250000000) ≤ Real.cos (4661/2048) ∧ Real.cos (4661/2048) ≤ (-6480967207/10000000000)) ∧ ((1903895087/2500000000) ≤ Real.sin (4661/2048) ∧ Real.sin (4661/2048) ≤ (7615580349/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt42 : ((-3793556573/5000000000) ≤ Real.cos (4981/2048) ∧ Real.cos (4981/2048) ≤ (-1517422629/2000000000)) ∧ ((6514270037/10000000000) ≤ Real.sin (4981/2048) ∧ Real.sin (4981/2048) ≤ (3257135019/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt43 : ((-8409453551/10000000000) ≤ Real.cos (5263/2048) ∧ Real.cos (5263/2048) ≤ (-168189071/200000000)) ∧ ((5411200511/10000000000) ≤ Real.sin (5263/2048) ∧ Real.sin (5263/2048) ≤ (10568751/19531250)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt44 : ((-4505012219/5000000000) ≤ Real.cos (5515/2048) ∧ Real.cos (5515/2048) ≤ (-9010024437/10000000000)) ∧ ((271133757/625000000) ≤ Real.sin (5515/2048) ∧ Real.sin (5515/2048) ≤ (4338140113/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt45 : ((-4718103589/5000000000) ≤ Real.cos (5743/2048) ∧ Real.cos (5743/2048) ≤ (-9436207177/10000000000)) ∧ ((662057221/2000000000) ≤ Real.sin (5743/2048) ∧ Real.sin (5743/2048) ≤ (1655143053/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt46 : ((-4862172499/5000000000) ≤ Real.cos (93/32) ∧ Real.cos (93/32) ≤ (-9724344997/10000000000)) ∧ ((2331762073/10000000000) ≤ Real.sin (93/32) ∧ Real.sin (93/32) ≤ (1165881037/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt47 : ((-9899924967/10000000000) ≤ Real.cos (3) ∧ Real.cos (3) ≤ (-4949962483/5000000000)) ∧ ((17640001/125000000) ≤ Real.sin (3) ∧ Real.sin (3) ≤ (1411200081/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt48 : ((6901630153/10000000000) ≤ Real.cos (1657/2048) ∧ Real.cos (1657/2048) ≤ (3450815077/5000000000)) ∧ ((452283707/625000000) ≤ Real.sin (1657/2048) ∧ Real.sin (1657/2048) ≤ (7236539313/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (9/16) 72 128 (2840079/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((2:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (11422007/16777216) :=
  rpow_hi 2 (by norm_num) (71/128) 71 128 (11422007/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((355726773/1250000000) ≤ Real.cos (1313/1024) ∧ Real.cos (1313/1024) ≤ (569162837/2000000000)) ∧ ((9586518743/10000000000) ≤ Real.sin (1313/1024) ∧ Real.sin (1313/1024) ≤ (1198314843/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (9/16) 72 128 (9043553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((3:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (1140189/2097152) :=
  rpow_hi 3 (by norm_num) (71/128) 71 128 (1140189/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((-236750123/5000000000) ≤ Real.cos (1657/1024) ∧ Real.cos (1657/1024) ≤ (-94700049/2000000000)) ∧ ((1997756717/2000000000) ≤ Real.sin (1657/1024) ∧ Real.sin (1657/1024) ≤ (4994391793/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (9/16) 72 128 (7692385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((4:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (7776155/16777216) :=
  rpow_hi 4 (by norm_num) (71/128) 71 128 (7776155/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((-189245491/625000000) ≤ Real.cos (3847/2048) ∧ Real.cos (3847/2048) ≤ (-605585571/2000000000)) ∧ ((9530564143/10000000000) ≤ Real.sin (3847/2048) ∧ Real.sin (3847/2048) ≤ (595660259/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp58 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (9/16) 72 128 (1696247/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((5:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (6870845/16777216) :=
  rpow_hi 5 (by norm_num) (71/128) 71 128 (6870845/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt60 : ((-2486623139/5000000000) ≤ Real.cos (4283/2048) ∧ Real.cos (4283/2048) ≤ (-4973246277/10000000000)) ∧ ((1735129061/2000000000) ≤ Real.sin (4283/2048) ∧ Real.sin (4283/2048) ≤ (4337822653/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp61 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (9/16) 72 128 (765455/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((6:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (6209967/16777216) :=
  rpow_hi 6 (by norm_num) (71/128) 71 128 (6209967/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt63 : ((-6447437831/10000000000) ≤ Real.cos (1163/512) ∧ Real.cos (1163/512) ≤ (-644743783/1000000000)) ∧ ((3821993767/5000000000) ≤ Real.sin (1163/512) ∧ Real.sin (1163/512) ≤ (1528797507/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp64 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (9/16) 72 128 (2807515/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((7:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (5701049/16777216) :=
  rpow_hi 7 (by norm_num) (71/128) 71 128 (5701049/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt66 : ((-1888803717/2500000000) ≤ Real.cos (4971/2048) ∧ Real.cos (4971/2048) ≤ (-7555214867/10000000000)) ∧ ((1310247737/2000000000) ≤ Real.sin (4971/2048) ∧ Real.sin (4971/2048) ≤ (3275619343/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp67 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 8 (by norm_num) (9/16) 72 128 (5208727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((8:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (2647021/8388608) :=
  rpow_hi 8 (by norm_num) (71/128) 71 128 (2647021/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt69 : ((-335210733/400000000) ≤ Real.cos (1313/512) ∧ Real.cos (1313/512) ≤ (-2095067081/2500000000)) ∧ ((1091258041/2000000000) ≤ Real.sin (1313/512) ∧ Real.sin (1313/512) ≤ (2728145103/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp70 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 9 (by norm_num) (9/16) 72 128 (76169/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (((9:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (619903/2097152) :=
  rpow_hi 9 (by norm_num) (71/128) 71 128 (619903/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt72 : ((-898659403/1000000000) ≤ Real.cos (43/16) ∧ Real.cos (43/16) ≤ (-8986594029/10000000000)) ∧ ((438647099/1000000000) ≤ Real.sin (43/16) ∧ Real.sin (43/16) ≤ (4386470991/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp73 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 10 (by norm_num) (9/16) 72 128 (4594303/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((10:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (4677703/16777216) :=
  rpow_hi 10 (by norm_num) (71/128) 71 128 (4677703/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt75 : ((-294321603/312500000) ≤ Real.cos (1433/512) ∧ Real.cos (1433/512) ≤ (-1883658259/2000000000)) ∧ ((1680460433/5000000000) ≤ Real.sin (1433/512) ∧ Real.sin (1433/512) ≤ (3360920867/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp76 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 11 (by norm_num) (9/16) 72 128 (272155/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (((11:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (1109207/4194304) :=
  rpow_hi 11 (by norm_num) (71/128) 71 128 (1109207/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt78 : ((-9710515479/10000000000) ≤ Real.cos (1485/512) ∧ Real.cos (1485/512) ≤ (-4855257739/5000000000)) ∧ ((149293769/625000000) ≤ Real.sin (1485/512) ∧ Real.sin (1485/512) ≤ (477740061/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp79 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 12 (by norm_num) (9/16) 72 128 (2073243/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (((12:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (2113887/8388608) :=
  rpow_hi 12 (by norm_num) (71/128) 71 128 (2113887/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt81 : ((-9890767767/10000000000) ≤ Real.cos (6131/2048) ∧ Real.cos (6131/2048) ≤ (-4945383883/5000000000)) ∧ ((368503137/2500000000) ≤ Real.sin (6131/2048) ∧ Real.sin (6131/2048) ≤ (1474012549/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp82 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 13 (by norm_num) (9/16) 72 128 (3963935/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (((13:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (4044173/16777216) :=
  rpow_hi 13 (by norm_num) (71/128) 71 128 (4044173/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt84 : ((-499054289/500000000) ≤ Real.cos (1577/512) ∧ Real.cos (1577/512) ≤ (-9981085779/10000000000)) ∧ ((614757403/10000000000) ≤ Real.sin (1577/512) ∧ Real.sin (1577/512) ≤ (153689351/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp85 : (950523/4194304) ≤ (((14:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 14 (by norm_num) (9/16) 72 128 (950523/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (((14:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (3881301/16777216) :=
  rpow_hi 14 (by norm_num) (71/128) 71 128 (3881301/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt87 : ((-1999637037/2000000000) ≤ Real.cos (6473/2048) ∧ Real.cos (6473/2048) ≤ (-312443287/312500000)) ∧ ((-47626813/2500000000) ≤ Real.sin (6473/2048) ∧ Real.sin (6473/2048) ≤ (-190507251/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp88 : (3657365/16777216) ≤ (((15:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 15 (by norm_num) (9/16) 72 128 (3657365/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (((15:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (933893/4194304) :=
  rpow_hi 15 (by norm_num) (71/128) 71 128 (933893/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt90 : ((1373242671/2000000000) ≤ Real.cos (1667/2048) ∧ Real.cos (1667/2048) ≤ (1716553339/2500000000)) ∧ ((3635076139/5000000000) ≤ Real.sin (1667/2048) ∧ Real.sin (1667/2048) ≤ (7270152279/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt91 : ((1385416711/5000000000) ≤ Real.cos (1321/1024) ∧ Real.cos (1321/1024) ≤ (2770833423/10000000000)) ∧ ((1921691777/2000000000) ≤ Real.sin (1321/1024) ∧ Real.sin (1321/1024) ≤ (4804229443/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt92 : ((-35688927/625000000) ≤ Real.cos (1667/1024) ∧ Real.cos (1667/1024) ≤ (-571022831/10000000000)) ∧ ((4991841667/5000000000) ≤ Real.sin (1667/1024) ∧ Real.sin (1667/1024) ≤ (1996736667/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt93 : ((-626953473/2000000000) ≤ Real.cos (1935/1024) ∧ Real.cos (1935/1024) ≤ (-783691841/2500000000)) ∧ ((4747979401/5000000000) ≤ Real.sin (1935/1024) ∧ Real.sin (1935/1024) ≤ (9495958803/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt94 : ((-5082982581/10000000000) ≤ Real.cos (4309/2048) ∧ Real.cos (4309/2048) ≤ (-254149129/500000000)) ∧ ((2152952741/2500000000) ≤ Real.sin (4309/2048) ∧ Real.sin (4309/2048) ≤ (1722362193/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt95 : ((-51182341/78125000) ≤ Real.cos (585/256) ∧ Real.cos (585/256) ≤ (-6551339647/10000000000)) ∧ ((7555127319/10000000000) ≤ Real.sin (585/256) ∧ Real.sin (585/256) ≤ (188878183/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt96 : ((-3825183137/5000000000) ≤ Real.cos (5001/2048) ∧ Real.cos (5001/2048) ≤ (-7650366273/10000000000)) ∧ ((6439867691/10000000000) ≤ Real.sin (5001/2048) ∧ Real.sin (5001/2048) ≤ (1609966923/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt97 : ((-846449643/1000000000) ≤ Real.cos (1321/512) ∧ Real.cos (1321/512) ≤ (-8464496429/10000000000)) ∧ ((5324687803/10000000000) ≤ Real.sin (1321/512) ∧ Real.sin (1321/512) ≤ (1331171951/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt98 : ((-9056104807/10000000000) ≤ Real.cos (5537/2048) ∧ Real.cos (5537/2048) ≤ (-4528052403/5000000000)) ∧ ((848220861/2000000000) ≤ Real.sin (5537/2048) ∧ Real.sin (5537/2048) ≤ (2120552153/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt99 : ((-2368196851/2500000000) ≤ Real.cos (2883/1024) ∧ Real.cos (2883/1024) ≤ (-9472787403/10000000000)) ∧ ((3204106553/10000000000) ≤ Real.sin (2883/1024) ∧ Real.sin (2883/1024) ≤ (1602053277/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt100 : ((-9751001999/10000000000) ≤ Real.cos (747/256) ∧ Real.cos (747/256) ≤ (-4875500999/5000000000)) ∧ ((1108823703/5000000000) ≤ Real.sin (747/256) ∧ Real.sin (747/256) ≤ (2217647407/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt101 : ((-9915782323/10000000000) ≤ Real.cos (771/256) ∧ Real.cos (771/256) ≤ (-4957891161/5000000000)) ∧ ((1295091091/10000000000) ≤ Real.sin (771/256) ∧ Real.sin (771/256) ≤ (323772773/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt102 : ((-124884671/125000000) ≤ Real.cos (3173/1024) ∧ Real.cos (3173/1024) ≤ (-9990773679/10000000000)) ∧ ((214733141/5000000000) ≤ Real.sin (3173/1024) ∧ Real.sin (3173/1024) ≤ (429466283/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp103 : (242581/1048576) ≤ (((14:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (71/128) 71 128 (242581/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (((14:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1981077/8388608) :=
  rpow_hi 14 (by norm_num) (35/64) 70 128 (1981077/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt105 : ((6841324143/10000000000) ≤ Real.cos (837/1024) ∧ Real.cos (837/1024) ≤ (427582759/625000000)) ∧ ((1823394567/2500000000) ≤ Real.sin (837/1024) ∧ Real.sin (837/1024) ≤ (7293578269/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt106 : ((1361942137/5000000000) ≤ Real.cos (663/512) ∧ Real.cos (663/512) ≤ (108955371/400000000)) ∧ ((9621873749/10000000000) ≤ Real.sin (663/512) ∧ Real.sin (663/512) ≤ (7697499/8000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt107 : ((-158595973/2500000000) ≤ Real.cos (3347/2048) ∧ Real.cos (3347/2048) ≤ (-634383891/10000000000)) ∧ ((311870549/312500000) ≤ Real.sin (3347/2048) ∧ Real.sin (3347/2048) ≤ (9979857569/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt108 : ((-3208858123/10000000000) ≤ Real.cos (1943/1024) ∧ Real.cos (1943/1024) ≤ (-1604429061/5000000000)) ∧ ((9471178889/10000000000) ≤ Real.sin (1943/1024) ∧ Real.sin (1943/1024) ≤ (947117889/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt109 : ((-1288572851/2500000000) ≤ Real.cos (2163/1024) ∧ Real.cos (2163/1024) ≤ (-5154291403/10000000000)) ∧ ((4284661017/5000000000) ≤ Real.sin (2163/1024) ∧ Real.sin (2163/1024) ≤ (1713864407/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt110 : ((-6617488243/10000000000) ≤ Real.cos (2349/1024) ∧ Real.cos (2349/1024) ≤ (-3308744121/5000000000)) ∧ ((7497256121/10000000000) ≤ Real.sin (2349/1024) ∧ Real.sin (2349/1024) ≤ (3748628061/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt111 : ((-1928222453/2500000000) ≤ Real.cos (5021/2048) ∧ Real.cos (5021/2048) ≤ (-7712889811/10000000000)) ∧ ((1591212799/2500000000) ≤ Real.sin (5021/2048) ∧ Real.sin (5021/2048) ≤ (6364851197/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt112 : ((-8518649337/10000000000) ≤ Real.cos (5305/2048) ∧ Real.cos (5305/2048) ≤ (-1064831167/1250000000)) ∧ ((5237615247/10000000000) ≤ Real.sin (5305/2048) ∧ Real.sin (5305/2048) ≤ (327350953/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt113 : ((-9101140161/10000000000) ≤ Real.cos (5559/2048) ∧ Real.cos (5559/2048) ≤ (-28441063/31250000)) ∧ ((2071789551/5000000000) ≤ Real.sin (5559/2048) ∧ Real.sin (5559/2048) ≤ (4143579103/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt114 : ((-4754086451/5000000000) ≤ Real.cos (5789/2048) ∧ Real.cos (5789/2048) ≤ (-9508172901/10000000000)) ∧ ((774380723/2500000000) ≤ Real.sin (5789/2048) ∧ Real.sin (5789/2048) ≤ (3097522893/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt115 : ((-122203999/125000000) ≤ Real.cos (375/128) ∧ Real.cos (375/128) ≤ (-9776319919/10000000000)) ∧ ((420645639/2000000000) ≤ Real.sin (375/128) ∧ Real.sin (375/128) ≤ (525807049/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt116 : ((-9930852373/10000000000) ≤ Real.cos (6193/2048) ∧ Real.cos (6193/2048) ≤ (-2482713093/2500000000)) ∧ ((586977671/5000000000) ≤ Real.sin (6193/2048) ∧ Real.sin (6193/2048) ≤ (1173955343/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt117 : ((-4997710321/5000000000) ≤ Real.cos (1593/512) ∧ Real.cos (1593/512) ≤ (-9995420641/10000000000)) ∧ ((302599087/10000000000) ≤ Real.sin (1593/512) ∧ Real.sin (1593/512) ≤ (18912443/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (35/64) ≤ σ) (h2 : σ ≤ (71/128)) (h3 : (93/80) ≤ t) (h4 : t ≤ (747/640)) : ZC σ t := by
  refine ⟨13, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (93/80) ≤ t ∧ t ≤ (747/640) := ⟨h3, h4⟩
  have hM : (-29/64) ≤ σ - 1 ∧ σ - 1 ≤ (-57/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5711001/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11484027/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (844925/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (848771/1048576) := imul_nn (844925/1048576) (848771/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (827/1024) (1923/1048576) (by norm_num) hx2
  have hc2 : (6898958871/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3462737897/5000000000) := cos_encl2 _ (827/1024) (isub (6898958871/10000000000) (3462737897/5000000000) (imul_nn (21600661/31250000) (1382444629/2000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-13252649/10000000000) (13252649/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3606866577/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3619549089/5000000000) := sin_encl2 _ (827/1024) (iadd (3606866577/5000000000) (3619549089/5000000000) (imul_nn (7226409589/10000000000) (7226421743/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-2535287/2000000000) (2535287/2000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (58710517/125000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (474049753/1000000000) := imul_nn (58710517/125000000) (474049753/1000000000) hp2 hc2 (by norm_num)
  have hi2 : (1227785267/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1238793119/2500000000) := imul_nn (1227785267/2500000000) (1238793119/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (183710517/125000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1474049753/1000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1227785267/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1238793119/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9121507/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4600069/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (669587/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (672365/524288) := imul_nn (669587/524288) (672365/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2621/2048) (1389/524288) (by norm_num) hx3
  have hc3 : (568764209/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (144729471/500000000) := cos_encl2 _ (2621/2048) (isub (568764209/2000000000) (144729471/500000000) (imul_nn (2869200197/10000000000) (717302567/2500000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-1586197/625000000) (1586197/625000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9571907353/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9587143813/10000000000) := sin_encl2 _ (2621/2048) (iadd (9571907353/10000000000) (9587143813/10000000000) (imul_nn (9579508773/10000000000) (9579542393/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-380071/500000000) (380071/500000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (61845621/400000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (396827193/2500000000) := imul_nn (61845621/400000000) (396827193/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (5204094643/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5134093/9765625) := imul_nn (5204094643/10000000000) (5134093/9765625) hp3 hs3 (by norm_num)
  have hS3 : (3248596377/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8163903151/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (10115235711/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2553120927/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3888075/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7860831/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1689703/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1696665/1048576) := imul_nn (1689703/1048576) (1696665/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3307/2048) (3481/1048576) (by norm_num) hx4
  have hc4 : (-472521543/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-203094213/5000000000) := cos_encl2 _ (3307/2048) (isub (-472521543/10000000000) (-203094213/5000000000) (imul_py (-109839049/2500000000) (-439353773/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-33165347/10000000000) (33165347/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (2497207511/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4995901097/5000000000) := sin_encl2 _ (3307/2048) (iadd (2497207511/2500000000) (4995901097/5000000000) (imul_nn (9990288593/10000000000) (1998068729/2000000000) pt6.2 hd4.1 (by norm_num)) (imul_nx (-1458549/10000000000) (1458549/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-13837263/625000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-37653233/2000000000) := imul_px (-13837263/625000000) (-37653233/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (4629769369/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2340789689/5000000000) := imul_nn (4629769369/10000000000) (2340789689/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (16021585677/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (16139540137/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (368625127/250000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7447031543/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (858855/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3478891/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1961369/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1969767/1048576) := imul_nn (1961369/1048576) (1969767/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3839/2048) (4199/1048576) (by norm_num) hx5
  have hc5 : (-94652753/312500000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2952440091/10000000000) := cos_encl2 _ (3839/2048) (isub (-94652753/312500000) (-2952440091/10000000000) (imul_py (-747669021/2500000000) (-2990652103/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-9553003/2500000000) (9553003/2500000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2382566659/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9554295343/10000000000) := sin_encl2 _ (3839/2048) (iadd (2382566659/2500000000) (9554295343/10000000000) (imul_nn (4771121367/5000000000) (1908463849/2000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-5988049/5000000000) (5988049/5000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-1256128733/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1209124533/10000000000) := imul_px (-1256128733/10000000000) (-1209124533/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (1951484001/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1981160169/5000000000) := imul_nn (1951484001/5000000000) (1981160169/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (922841059/625000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (3732603901/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (9323986541/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (294630991/156250000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3104981/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3148753/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (545917/262144) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (548227/262144) := imul_nn (545917/262144) (548227/262144) hT hL6 (by norm_num)
  have hd6 := dtrig _ (2137/1024) (1155/262144) (by norm_num) hx6
  have hc6 : (-1243348397/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4896704479/10000000000) := cos_encl2 _ (2137/1024) (isub (-1243348397/2500000000) (-4896704479/10000000000) (imul_py (-987014597/2000000000) (-2467512541/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-38320603/10000000000) (38320603/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (8675588319/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (217979009/250000000) := sin_encl2 _ (2137/1024) (iadd (8675588319/10000000000) (217979009/250000000) (imul_nn (8697332129/10000000000) (173948331/200000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-2174381/1000000000) (2174381/1000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-933408021/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-226559853/1250000000) := imul_px (-933408021/5000000000) (-226559853/1250000000) hp6 hc6 (by norm_num)
  have hi6 : (642240927/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (654565867/2000000000) := imul_nn (642240927/2000000000) (654565867/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (6449320451/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (655896839/500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (21859177717/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22129212759/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1425261/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5788381/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (1185919/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1190785/524288) := imul_nn (1185919/524288) (1190785/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2321/1024) (2433/524288) (by norm_num) hx7
  have hc7 : (-3222827581/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-6374349741/10000000000) := cos_encl2 _ (2321/1024) (isub (-3222827581/5000000000) (-6374349741/10000000000) (imul_py (-3205018481/5000000000) (-6409967941/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-178091/50000000) (178091/50000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (3822774493/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (3852562101/5000000000) := sin_encl2 _ (2321/1024) (iadd (3822774493/5000000000) (3852562101/5000000000) (imul_nn (7675295271/10000000000) (7675377917/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-5949257/2000000000) (5949257/2000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1111921903/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1083029757/5000000000) := imul_px (-1111921903/5000000000) (-1083029757/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (32475301/125000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2658378753/10000000000) := imul_nn (32475301/125000000) (2658378753/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1334349637/1250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (5475938633/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (24457201797/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3098448939/1250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5294037/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5380749/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (316847/131072) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (318161/131072) := imul_nn (316847/131072) (318161/131072) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4961/2048) (657/131072) (by norm_num) hx8
  have hc8 : (-7556159147/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7490019261/10000000000) := cos_encl2 _ (4961/2048) (isub (-7556159147/10000000000) (-7490019261/10000000000) (imul_py (-376156823/500000000) (-1880760487/2500000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-33022687/10000000000) (33022687/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (6550258561/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (3312880477/5000000000) := sin_encl2 _ (4961/2048) (iadd (6550258561/10000000000) (3312880477/5000000000) (imul_nn (52703747/80000000) (329402557/500000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-18854907/5000000000) (18854907/5000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-96935739/400000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1181734773/5000000000) := imul_px (-96935739/400000000) (-1181734773/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (1033464407/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2124998369/10000000000) := imul_nn (1033464407/5000000000) (2124998369/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (8251403621/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (214710193/250000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (26524130611/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (26912589881/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4959219/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (157659/524288) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (2678349/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2689459/1048576) := imul_nn (2678349/1048576) (2689459/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (2621/1024) (5555/1048576) (by norm_num) hx9
  have hc9 : (-1676529699/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-416214363/500000000) := cos_encl2 _ (2621/1024) (isub (-1676529699/2000000000) (-416214363/500000000) (imul_py (-8353526489/10000000000) (-4176704633/5000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-14561003/5000000000) (14561003/5000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (2726406493/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (5541398429/10000000000) := sin_encl2 _ (2621/1024) (iadd (2726406493/5000000000) (5541398429/10000000000) (imul_nn (5497067137/10000000000) (2748572139/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-44254151/10000000000) (44254151/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-1260375957/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-615149193/2500000000) := imul_px (-1260375957/5000000000) (-615149193/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (32236211/200000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (20829471/125000000) := imul_nn (32236211/200000000) (20829471/125000000) hp9 hs9 (by norm_num)
  have hS9 : (5730651707/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1531952737/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (28135941161/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (28578947561/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2338849/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4762611/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (2806733/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2818099/1048576) := imul_nn (2806733/1048576) (2818099/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5493/2048) (5683/1048576) (by norm_num) hx10
  have hc10 : (-8986939119/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-4469368993/5000000000) := cos_encl2 _ (5493/2048) (isub (-8986939119/10000000000) (-4469368993/5000000000) (imul_py (-8962904371/10000000000) (-4481386367/5000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-6008687/2500000000) (6008687/2500000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (4386033663/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (4483251859/10000000000) := sin_encl2 _ (5493/2048) (iadd (4386033663/10000000000) (4483251859/10000000000) (imul_nn (886922039/2000000000) (4434675327/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-12144133/2500000000) (12144133/2500000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2551155991/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2492232131/10000000000) := imul_px (-2551155991/10000000000) (-2492232131/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1222881131/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1272677459/10000000000) := imul_nn (1222881131/10000000000) (1272677459/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (794873929/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3635578817/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (7339705573/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1492581251/500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4436823/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4520729/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (730633/262144) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (733687/262144) := imul_nn (730633/262144) (733687/262144) hT hL11 (by norm_num)
  have hd11 := dtrig _ (715/256) (1527/262144) (by norm_num) hx11
  have hc11 : (-1883667093/2000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-234459469/250000000) := cos_encl2 _ (715/256) (isub (-1883667093/2000000000) (-234459469/250000000) (imul_py (-4699218419/5000000000) (-9398277387/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-19898627/10000000000) (19898627/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (13129859/39062500) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (694158891/2000000000) := sin_encl2 _ (715/256) (iadd (13129859/39062500) (694158891/2000000000) (imul_nn (3415990201/10000000000) (1708024079/5000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-54746297/10000000000) (54746297/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-634457801/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1240080791/5000000000) := imul_px (-634457801/2500000000) (-1240080791/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (444449313/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (46761397/500000000) := imul_nn (444449313/5000000000) (46761397/500000000) hp11 hs11 (by norm_num)
  have hS11 : (1253251/19531250) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (231083447/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (15123860459/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (192417831/62500000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4227769/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4310651/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (3029025/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (3041247/1048576) := imul_nn (3029025/1048576) (3041247/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (741/256) (6111/1048576) (by norm_num) hx12
  have hc12 : (-4855302523/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9681935441/10000000000) := cos_encl2 _ (741/256) (isub (-4855302523/5000000000) (-9681935441/10000000000) (imul_py (-9696352577/10000000000) (-969618791/1000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-14252469/10000000000) (14252469/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (2389005583/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (156379121/625000000) := sin_encl2 _ (741/256) (iadd (2389005583/10000000000) (156379121/625000000) (imul_nn (2445514993/10000000000) (1222778263/5000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-5650941/1000000000) (5650941/1000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-38984259/156250000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-60994903/250000000) := imul_px (-38984259/156250000) (-60994903/250000000) hp12 hc12 (by norm_num)
  have hi12 : (18813021/312500000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (128573573/2000000000) := imul_nn (18813021/312500000) (128573573/2000000000) hp12 hs12 (by norm_num)
  have hS12 : (-28958251/156250000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-256875777/2000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3084973759/1000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1257188833/400000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (505521/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2063015/8388608) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (3126595/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3139261/1048576) := imul_nn (3126595/1048576) (3139261/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (6119/2048) (6333/1048576) (by norm_num) hx13
  have hc13 : (-9891213577/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1974505733/2000000000) := cos_encl2 _ (6119/2048) (isub (-9891213577/10000000000) (-1974505733/2000000000) (imul_py (-4940980619/5000000000) (-2470445251/2500000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-9252339/10000000000) (9252339/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (368057351/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (795811959/5000000000) := sin_encl2 _ (6119/2048) (iadd (368057351/2500000000) (795811959/5000000000) (imul_nn (153191269/1000000000) (191492579/1250000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-29841643/5000000000) (29841643/5000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-121627581/500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-594946213/2500000000) := imul_px (-121627581/500000000) (-594946213/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (17744133/500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (7828579/200000000) := imul_nn (17744133/500000000) (7828579/200000000) hp13 hs13 (by norm_num)
  have hS13 : (-1071469921/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-3664163737/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (124818481/40000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1272845991/400000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_nx (815848957/5000000000) (30344363/156250000) hM hS13 (by norm_num)
  have e2 := imul_nn (226721069/62500000) (18570624127/5000000000) hT hI13 (by norm_num)
  have e3 := icmul (-1581158553/500000000) (-7734300769/2500000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (3141948947/5000000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (814608441/1000000000) := iadd (3141948947/5000000000) (814608441/1000000000) (iadd (18953534477/5000000000) (19541643743/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-2501212597/5000000000) (-532448793/1250000000) hT hS13 (by norm_num)
  have f2 := imul_py (-3604739623/2500000000) (-2779161491/2000000000) hM hI13 (by norm_num)
  have f3 := icmul (230673729/500000000) (101771527/200000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (3804805911/10000000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (86654587/156250000) := isub (3804805911/10000000000) (86654587/156250000) (isub (8893382261/10000000000) (2539842037/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3141948947/5000000000)^2 ≤ PRe 13 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3804805911/10000000000)^2 ≤ PIm 13 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 13 σ t (35/64) (71/128) (747/640) (2063015/8388608) (3141948947/5000000000) (3804805911/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx1 (σ t : ℝ) (h1 : (35/64) ≤ σ) (h2 : σ ≤ (71/128)) (h3 : (747/640) ≤ t) (h4 : t ≤ (75/64)) : ZC σ t := by
  refine ⟨13, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (747/640) ≤ t ∧ t ≤ (75/64) := ⟨h3, h4⟩
  have hM : (-29/64) ≤ σ - 1 ∧ σ - 1 ≤ (-57/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5711001/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11484027/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (212025/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (212935/262144) := imul_nn (212025/262144) (212935/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (415/512) (455/262144) (by norm_num) hx2
  have hc2 : (6878434069/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3451800129/5000000000) := cos_encl2 _ (415/512) (isub (6878434069/10000000000) (3451800129/5000000000) (imul_nn (6891011973/10000000000) (3445511177/5000000000) pt36.1 hd2.1 (by norm_num)) (imul_px (-786119/625000000) (786119/625000000) pt36.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3617334889/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1451720403/2000000000) := sin_encl2 _ (415/512) (iadd (3617334889/5000000000) (1451720403/2000000000) (imul_nn (3623315219/5000000000) (1449328271/2000000000) pt36.2 hd2.1 (by norm_num)) (imul_px (-598033/500000000) (598033/500000000) pt36.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (936573597/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (295345231/625000000) := imul_nn (936573597/2000000000) (295345231/625000000) hp2 hc2 (by norm_num)
  have hi2 : (4925394813/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2484261439/5000000000) := imul_nn (4925394813/10000000000) (2484261439/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (2936573597/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (920345231/625000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4925394813/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2484261439/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9121507/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4600069/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1344169/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1349975/1048576) := imul_nn (1344169/1048576) (1349975/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2631/2048) (2903/1048576) (by norm_num) hx3
  have hc3 : (2795830731/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2848960733/10000000000) := cos_encl2 _ (2631/2048) (isub (2795830731/10000000000) (2848960733/10000000000) (imul_nn (2822390323/10000000000) (2822401141/10000000000) pt37.1 hd3.1 (by norm_num)) (imul_px (-3319949/1250000000) (3319949/1250000000) pt37.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (2396396831/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9601251821/10000000000) := sin_encl2 _ (2631/2048) (iadd (2396396831/2500000000) (9601251821/10000000000) (imul_nn (9593401189/10000000000) (2398359489/2500000000) pt37.2 hd3.1 (by norm_num)) (imul_px (-1562773/2000000000) (1562773/2000000000) pt37.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1520048951/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (62491493/400000000) := imul_nn (1520048951/10000000000) (62491493/400000000) hp3 hc3 (by norm_num)
  have hi3 : (5211532227/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2632523827/5000000000) := imul_nn (5211532227/10000000000) (2632523827/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (2025364617/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16287811021/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (31677897/31250000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2558392633/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3888075/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7860831/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1696201/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1703479/1048576) := imul_nn (1696201/1048576) (1703479/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (415/256) (3639/1048576) (by norm_num) hx4
  have hc4 : (-268711253/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-468098837/10000000000) := cos_encl2 _ (415/256) (isub (-268711253/5000000000) (-468098837/10000000000) (imul_py (-251381093/5000000000) (-502759157/10000000000) pt38.1 hd4.1 (by norm_num)) (imul_px (-216627/62500000) (216627/62500000) pt38.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (2496387143/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (998909831/1000000000) := sin_encl2 _ (415/256) (iadd (2496387143/2500000000) (998909831/1000000000) (imul_nn (9987293369/10000000000) (9987353513/10000000000) pt38.2 hd4.1 (by norm_num)) (imul_nx (-1744797/10000000000) (1744797/10000000000) pt38.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-251805037/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-21696131/1000000000) := imul_px (-251805037/10000000000) (-21696131/1000000000) hp4 hc4 (by norm_num)
  have hi4 : (185129937/400000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2340156247/5000000000) := imul_nn (185129937/400000000) (2340156247/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (15951111899/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (16070849711/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2953035093/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7456941513/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (858855/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3478891/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (984883/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (988877/524288) := imul_nn (984883/524288) (988877/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3855/2048) (1997/524288) (by norm_num) hx5
  have hc5 : (-3101389781/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-3028854837/10000000000) := cos_encl2 _ (3855/2048) (isub (-3101389781/10000000000) (-3028854837/10000000000) (imul_py (-3065133427/10000000000) (-3065111191/10000000000) pt39.1 hd5.1 (by norm_num)) (imul_px (-18128177/5000000000) (18128177/5000000000) pt39.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (190138391/200000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9530338637/10000000000) := sin_encl2 _ (3855/2048) (iadd (190138391/200000000) (9530338637/10000000000) (imul_nn (1189824321/1250000000) (9518663619/10000000000) pt39.2 hd5.1 (by norm_num)) (imul_nx (-5837509/5000000000) (5837509/5000000000) pt39.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-1286196351/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-155052371/1250000000) := imul_px (-1286196351/10000000000) (-155052371/1250000000) hp5 hc5 (by norm_num)
  have hi5 : (3893406577/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1976192553/5000000000) := imul_nn (3893406577/10000000000) (1976192553/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (3666228887/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (14830430743/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (9329291021/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (4716567033/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3104981/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3148753/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (2192907/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2202101/1048576) := imul_nn (2192907/1048576) (2202101/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1073/512) (4597/1048576) (by norm_num) hx6
  have hc6 : (-5049261731/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-994667433/2000000000) := cos_encl2 _ (1073/512) (isub (-5049261731/10000000000) (-994667433/2000000000) (imul_py (-626415441/1250000000) (-626409421/1250000000) pt40.1 hd6.1 (by norm_num)) (imul_px (-37938203/10000000000) (37938203/10000000000) pt40.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (8631653509/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4337838183/5000000000) := sin_encl2 _ (1073/512) (iadd (8631653509/10000000000) (4337838183/5000000000) (imul_nn (2163405839/2500000000) (8653706519/10000000000) pt40.2 hd6.1 (by norm_num)) (imul_nx (-21969847/10000000000) (21969847/10000000000) pt40.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-947646977/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-460210961/2500000000) := imul_px (-947646977/5000000000) (-460210961/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (3194942491/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3256507157/10000000000) := imul_nn (3194942491/10000000000) (3256507157/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (6384810797/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (12989586899/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (21853524533/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22122775289/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1425261/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5788381/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (2381569/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2391295/1048576) := imul_nn (2381569/1048576) (2391295/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4661/2048) (4863/1048576) (by norm_num) hx7
  have hc7 : (-1629071531/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-6445578593/10000000000) := cos_encl2 _ (4661/2048) (isub (-1629071531/2500000000) (-6445578593/10000000000) (imul_py (-810120901/1250000000) (-6480897509/10000000000) pt41.1 hd7.1 (by norm_num)) (imul_px (-8829729/2500000000) (8829729/2500000000) pt41.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (1896360387/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (7645637249/10000000000) := sin_encl2 _ (4661/2048) (iadd (1896360387/2500000000) (7645637249/10000000000) (imul_nn (475968653/625000000) (7615580349/10000000000) pt41.2 hd7.1 (by norm_num)) (imul_nx (-300569/100000000) (300569/100000000) pt41.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-281026563/1250000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1095131849/5000000000) := imul_px (-281026563/1250000000) (-1095131849/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (51551981/200000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1318927449/5000000000) := imul_nn (51551981/200000000) (1318927449/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (1052140909/1000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (10799323201/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (24431123583/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (24760630187/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5294037/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5380749/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (636249/262144) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (638887/262144) := imul_nn (636249/262144) (638887/262144) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4981/2048) (1319/262144) (by norm_num) hx8
  have hc8 : (-3809945127/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1888559999/2500000000) := cos_encl2 _ (4981/2048) (isub (-3809945127/5000000000) (-1888559999/2500000000) (imul_py (-3793556573/5000000000) (-474188569/625000000) pt42.1 hd8.1 (by norm_num)) (imul_px (-8194277/2500000000) (8194277/2500000000) pt42.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3238006183/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (102381957/156250000) := sin_encl2 _ (4981/2048) (iadd (3238006183/5000000000) (102381957/156250000) (imul_nn (814273447/1250000000) (3257135019/5000000000) pt42.2 hd8.1 (by norm_num)) (imul_nx (-3817521/1000000000) (3817521/1000000000) pt42.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-488766633/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-595933587/2500000000) := imul_px (-488766633/2000000000) (-595933587/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (2043500487/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2101484729/10000000000) := imul_nn (2043500487/10000000000) (2101484729/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (323103037/400000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (8415588853/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2647462407/1000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (6715528729/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4959219/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (157659/524288) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (2689149/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2700163/1048576) := imul_nn (2689149/1048576) (2700163/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5263/2048) (5507/1048576) (by norm_num) hx9
  have hc9 : (-8437872551/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4190459287/5000000000) := cos_encl2 _ (5263/2048) (isub (-8437872551/10000000000) (-4190459287/5000000000) (imul_py (-8409453551/10000000000) (-4204668787/5000000000) pt43.1 hd9.1 (by norm_num)) (imul_px (-28419/10000000) (28419/10000000) pt43.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (1073392081/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (5455365991/10000000000) := sin_encl2 _ (5263/2048) (iadd (1073392081/2000000000) (5455365991/10000000000) (imul_nn (1352781471/2500000000) (10568751/19531250) pt43.2 hd9.1 (by norm_num)) (imul_nx (-44165479/10000000000) (44165479/10000000000) pt43.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2537358377/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2477336563/10000000000) := imul_px (-2537358377/10000000000) (-2477336563/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (396608293/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1640486807/10000000000) := imul_nn (396608293/2500000000) (1640486807/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (1385054387/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (593825229/1000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (14030528621/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (28502601723/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2338849/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4762611/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (2817943/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2829417/1048576) := imul_nn (2817943/1048576) (2829417/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5515/2048) (5737/1048576) (by norm_num) hx10
  have hc10 : (-9033759399/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8986154621/10000000000) := cos_encl2 _ (5515/2048) (isub (-9033759399/10000000000) (-8986154621/10000000000) (imul_py (-4505012219/5000000000) (-4504944791/5000000000) pt44.1 hd10.1 (by norm_num)) (imul_px (-23734961/10000000000) (23734961/10000000000) pt44.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (428877927/1000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (175497441/400000000) := sin_encl2 _ (5515/2048) (iadd (428877927/1000000000) (175497441/400000000) (imul_nn (2169037591/5000000000) (4338140113/10000000000) pt44.2 hd10.1 (by norm_num)) (imul_nx (-6161989/1250000000) (6161989/1250000000) pt44.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2564447039/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2505452483/10000000000) := imul_px (-2564447039/10000000000) (-2505452483/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (298941347/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (62273893/500000000) := imul_nn (298941347/2500000000) (62273893/500000000) hp10 hs10 (by norm_num)
  have hS10 : (2975770509/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3432799807/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (2925682263/1000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (29748079583/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4436823/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4520729/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (1467149/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1473267/524288) := imul_nn (1467149/524288) (1473267/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5743/2048) (3059/524288) (by norm_num) hx11
  have hc11 : (-4727760653/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-9416732433/10000000000) := cos_encl2 _ (5743/2048) (isub (-4727760653/5000000000) (-9416732433/10000000000) (imul_py (-4718103589/5000000000) (-9436046561/10000000000) pt45.1 hd11.1 (by norm_num)) (imul_px (-1207133/625000000) (1207133/625000000) pt45.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (3255173459/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (3365342407/10000000000) := sin_encl2 _ (5743/2048) (iadd (3255173459/10000000000) (3365342407/10000000000) (imul_nn (2586117/7812500) (1655143053/5000000000) pt45.2 hd11.1 (by norm_num)) (imul_nx (-55056301/10000000000) (55056301/10000000000) pt45.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-79620349/312500000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2490304413/10000000000) := imul_px (-79620349/312500000) (-2490304413/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (860847739/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (453406603/5000000000) := imul_nn (860847739/10000000000) (453406603/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (427919341/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (471247697/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (30117670369/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (30654892789/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4227769/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4310651/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (3041239/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (3053609/1048576) := imul_nn (3041239/1048576) (3053609/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (93/32) (6185/1048576) (by norm_num) hx12
  have hc12 : (-243452471/250000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-971042199/1000000000) := cos_encl2 _ (93/32) (isub (-243452471/250000000) (-971042199/1000000000) (imul_py (-4862172499/5000000000) (-1215521979/1250000000) pt46.1 hd12.1 (by norm_num)) (imul_px (-6876921/5000000000) (6876921/5000000000) pt46.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (284295337/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (2389120887/10000000000) := sin_encl2 _ (93/32) (iadd (284295337/1250000000) (2389120887/10000000000) (imul_nn (2331721509/10000000000) (1165881037/5000000000) pt46.2 hd12.1 (by norm_num)) (imul_nx (-57358813/10000000000) (57358813/10000000000) pt46.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2502056689/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2446974579/10000000000) := imul_px (-2502056689/10000000000) (-2446974579/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (22925091/400000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (613848349/10000000000) := imul_nn (22925091/400000000) (613848349/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-518534337/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-300895837/2000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (7672699411/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (15634370569/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (505521/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2063015/8388608) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (1569601/524288) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1576127/524288) := imul_nn (1569601/524288) (1576127/524288) hT hL13 (by norm_num)
  have hd13 := dtrig _ (3) (3263/524288) (by norm_num) hx13
  have hc13 : (-9908707823/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9890950377/10000000000) := cos_encl2 _ (3) (isub (-9908707823/10000000000) (-9890950377/10000000000) (imul_py (-9899924967/10000000000) (-9899733233/10000000000) pt47.1 hd13.1 (by norm_num)) (imul_px (-1097857/1250000000) (1097857/1250000000) pt47.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (1349558797/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (1472814033/10000000000) := sin_encl2 _ (3) (iadd (1349558797/10000000000) (1472814033/10000000000) (imul_nn (1411172749/10000000000) (1411200081/10000000000) pt47.2 hd13.1 (by norm_num)) (imul_nx (-481359/78125000) (481359/78125000) pt47.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-243685399/1000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-596056357/2500000000) := imul_px (-243685399/1000000000) (-596056357/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (325312763/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (362209969/10000000000) := imul_nn (325312763/10000000000) (362209969/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-2255495669/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-3888704613/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (31016110407/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (31630951107/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_nx (432922193/2500000000) (2044042951/10000000000) hM hS13 (by norm_num)
  have e2 := imul_nn (7240323273/2000000000) (37067520829/10000000000) hT hI13 (by norm_num)
  have e3 := icmul (-3167910187/1000000000) (-7748732641/2500000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (6254203267/10000000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (63411197/78125000) := iadd (6254203267/10000000000) (63411197/78125000) (iadd (37933305137/10000000000) (1955578189/500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-211452719/400000000) (-907769483/2000000000) hT hS13 (by norm_num)
  have f2 := imul_py (-14332774721/10000000000) (-2762372333/2000000000) hM hI13 (by norm_num)
  have f3 := icmul (4229065919/10000000000) (4708729597/10000000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (3816814093/10000000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (5564861387/10000000000) := isub (3816814093/10000000000) (5564861387/10000000000) (isub (852554369/1000000000) (4896963653/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6254203267/10000000000)^2 ≤ PRe 13 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3816814093/10000000000)^2 ≤ PIm 13 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 13 σ t (35/64) (71/128) (75/64) (2063015/8388608) (6254203267/10000000000) (3816814093/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx2 (σ t : ℝ) (h1 : (71/128) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (93/80) ≤ t) (h4 : t ≤ (75/64)) : ZC σ t := by
  refine ⟨15, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (93/80) ≤ t ∧ t ≤ (75/64) := ⟨h3, h4⟩
  have hM : (-57/128) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11422007/16777216) := rpow_mid 2 (by norm_num) rp49 rp50 h1 h2
  have hx2 : (844925/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (851843/1048576) := imul_nn (844925/1048576) (851843/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1657/2048) (3459/1048576) (by norm_num) hx2
  have hc2 : (3438860499/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (6925501757/10000000000) := cos_encl2 _ (1657/2048) (isub (3438860499/5000000000) (6925501757/10000000000) (imul_nn (6901592601/10000000000) (3450815077/5000000000) pt48.1 hd2.1 (by norm_num)) (imul_px (-23871603/10000000000) (23871603/10000000000) pt48.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (5635729/7812500) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (7259306131/10000000000) := sin_encl2 _ (1657/2048) (iadd (5635729/7812500) (7259306131/10000000000) (imul_nn (3618249969/5000000000) (7236539313/10000000000) pt48.2 hd2.1 (by norm_num)) (imul_px (-11383409/5000000000) (11383409/5000000000) pt48.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (465709471/1000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2357456969/5000000000) := imul_nn (465709471/1000000000) (2357456969/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (76322153/156250000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2471084757/5000000000) := imul_nn (76322153/156250000) (2471084757/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (1465709471/1000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7357456969/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (76322153/156250000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2471084757/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (1140189/2097152) := rpow_mid 3 (by norm_num) rp52 rp53 h1 h2
  have hx3 : (1339049/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1349975/1048576) := imul_nn (1339049/1048576) (1349975/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1313/1024) (5463/1048576) (by norm_num) hx3
  have hc3 : (1397915269/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (361969901/1250000000) := cos_encl2 _ (1313/1024) (isub (1397915269/5000000000) (361969901/1250000000) (imul_nn (2845775561/10000000000) (569162837/2000000000) pt51.1 hd3.1 (by norm_num)) (imul_px (-49945023/10000000000) (49945023/10000000000) pt51.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1914312433/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9601345217/10000000000) := sin_encl2 _ (1313/1024) (iadd (1914312433/2000000000) (9601345217/10000000000) (imul_nn (4793194319/5000000000) (1198314843/1250000000) pt51.2 hd3.1 (by norm_num)) (imul_px (-14826473/10000000000) (14826473/10000000000) pt51.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1507058241/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1574379347/10000000000) := imul_nn (1507058241/10000000000) (1574379347/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1289858367/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5220102407/10000000000) := imul_nn (1289858367/2500000000) (5220102407/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (16164152951/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (3257858657/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (502202563/500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10162271921/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7776155/16777216) := rpow_mid 4 (by norm_num) rp55 rp56 h1 h2
  have hx4 : (844925/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (851843/524288) := imul_nn (844925/524288) (851843/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1657/1024) (3459/524288) (by norm_num) hx4
  have hc4 : (-107880287/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-326071/8000000) := cos_encl2 _ (1657/1024) (isub (-107880287/2000000000) (-326071/8000000) (imul_py (-236750123/5000000000) (-473489939/10000000000) pt54.1 hd4.1 (by norm_num)) (imul_px (-65901189/10000000000) (65901189/10000000000) pt54.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (1997088453/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9991907513/10000000000) := sin_encl2 _ (1657/1024) (iadd (1997088453/2000000000) (9991907513/10000000000) (imul_nn (624285387/625000000) (4994391793/5000000000) pt54.2 hd4.1 (by norm_num)) (imul_nx (-3123927/10000000000) (3123927/10000000000) pt54.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-50001969/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-93440103/5000000000) := imul_px (-50001969/2000000000) (-93440103/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (915668801/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4631198739/10000000000) := imul_nn (915668801/2000000000) (4631198739/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (7957071553/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (16102413079/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2924479053/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (739673533/500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6870845/16777216) := rpow_mid 5 (by norm_num) rp58 rp59 h1 h2
  have hx5 : (980825/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (988839/524288) := imul_nn (980825/524288) (988839/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3847/2048) (4007/524288) (by norm_num) hx5
  have hc5 : (-3100767537/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-147749987/500000000) := cos_encl2 _ (3847/2048) (isub (-3100767537/10000000000) (-147749987/500000000) (imul_py (-189245491/625000000) (-3027839421/10000000000) pt57.1 hd5.1 (by norm_num)) (imul_px (-72839681/10000000000) (72839681/10000000000) pt57.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9507144111/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2388426457/2500000000) := sin_encl2 _ (3847/2048) (iadd (9507144111/10000000000) (2388426457/2500000000) (imul_nn (1906057159/2000000000) (595660259/625000000) pt57.2 hd5.1 (by norm_num)) (imul_nx (-5785421/2500000000) (5785421/2500000000) pt57.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-1269870587/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1195051537/10000000000) := imul_px (-1269870587/10000000000) (-1195051537/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (1922424397/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (782513999/2000000000) := imul_nn (1922424397/5000000000) (782513999/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (14644272519/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (7453680771/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (18467244059/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (3741208131/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6209967/16777216) := rpow_mid 6 (by norm_num) rp61 rp62 h1 h2
  have hx6 : (2184077/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2201715/1048576) := imul_nn (2184077/1048576) (2201715/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4283/2048) (8819/1048576) (by norm_num) hx6
  have hc6 : (-630776549/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4900104269/10000000000) := cos_encl2 _ (4283/2048) (isub (-630776549/1250000000) (-4900104269/10000000000) (imul_py (-2486623139/5000000000) (-4973070383/10000000000) pt60.1 hd6.1 (by norm_num)) (imul_px (-36483057/5000000000) (36483057/5000000000) pt60.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4316755603/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (1743494513/2000000000) := sin_encl2 _ (4283/2048) (iadd (4316755603/5000000000) (1743494513/2000000000) (imul_nn (1735067693/2000000000) (4337822653/5000000000) pt60.2 hd6.1 (by norm_num)) (imul_nx (-41827259/10000000000) (41827259/10000000000) pt60.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-933909787/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1788525253/10000000000) := imul_px (-933909787/5000000000) (-1788525253/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (315120903/1000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3226710377/10000000000) := imul_nn (315120903/1000000000) (3226710377/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2555290589/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (13118836289/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (21618453089/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (2741593879/1250000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5701049/16777216) := rpow_mid 7 (by norm_num) rp64 rp65 h1 h2
  have hx7 : (2372005/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2391643/1048576) := imul_nn (2372005/1048576) (2391643/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (1163/512) (9819/1048576) (by norm_num) hx7
  have hc7 : (-651901711/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-6375575873/10000000000) := cos_encl2 _ (1163/512) (isub (-651901711/1000000000) (-6375575873/10000000000) (imul_py (-6447437831/10000000000) (-402947197/625000000) pt63.1 hd7.1 (by norm_num)) (imul_px (-71579279/10000000000) (71579279/10000000000) pt63.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (7583277761/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (7704362169/10000000000) := sin_encl2 _ (1163/512) (iadd (7583277761/10000000000) (7704362169/10000000000) (imul_nn (1528730479/2000000000) (1528797507/2000000000) pt63.2 hd7.1 (by norm_num)) (imul_nx (-30187317/5000000000) (30187317/5000000000) pt63.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-2215220689/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1066894823/5000000000) := imul_px (-2215220689/10000000000) (-1066894823/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (253798557/1000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2618011609/10000000000) := imul_nn (253798557/1000000000) (2618011609/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (82509627/78125000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (10985046643/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (24156438659/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (24550762641/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2647021/8388608) := rpow_mid 8 (by norm_num) rp67 rp68 h1 h2
  have hx8 : (316847/131072) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (319441/131072) := imul_nn (316847/131072) (319441/131072) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4971/2048) (1297/131072) (by norm_num) hx8
  have hc8 : (-7620041503/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3745009169/5000000000) := cos_encl2 _ (4971/2048) (isub (-7620041503/10000000000) (-3745009169/5000000000) (imul_py (-1888803717/2500000000) (-7554844973/10000000000) pt66.1 hd8.1 (by norm_num)) (imul_px (-12965327/2000000000) (12965327/2000000000) pt66.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (6476156639/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (6625999991/10000000000) := sin_encl2 _ (4971/2048) (iadd (6476156639/10000000000) (6625999991/10000000000) (imul_nn (818864743/1250000000) (3275619343/5000000000) pt66.2 hd8.1 (by norm_num)) (imul_nx (-14952261/2000000000) (14952261/2000000000) pt66.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-300562529/1250000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2325383469/10000000000) := imul_px (-300562529/1250000000) (-2325383469/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (2010615583/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2090830937/10000000000) := imul_nn (2010615583/10000000000) (2090830937/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (1019591503/1250000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (4329831587/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (13083527121/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (13320796789/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (619903/2097152) := rpow_mid 9 (by norm_num) rp70 rp71 h1 h2
  have hx9 : (1339049/524288) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1349975/524288) := imul_nn (1339049/524288) (1349975/524288) hT hL9 (by norm_num)
  have hd9 := dtrig _ (1313/512) (5463/524288) (by norm_num) hx9
  have hc9 : (-8437122027/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1664591937/2000000000) := cos_encl2 _ (1313/512) (isub (-8437122027/10000000000) (-1664591937/2000000000) (imul_py (-335210733/400000000) (-8379813387/10000000000) pt69.1 hd9.1 (by norm_num)) (imul_px (-28426851/5000000000) (28426851/5000000000) pt69.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (5368672899/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (1385902827/2500000000) := sin_encl2 _ (1313/512) (iadd (5368672899/10000000000) (1385902827/2500000000) (imul_nn (5455994001/10000000000) (2728145103/5000000000) pt69.2 hd9.1 (by norm_num)) (imul_nx (-43660551/5000000000) (43660551/5000000000) pt69.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2493952397/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-483666623/2000000000) := imul_px (-2493952397/10000000000) (-483666623/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (311986119/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (327730301/2000000000) := imul_nn (311986119/2000000000) (327730301/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (5662779627/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (6241330059/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (27726984837/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (28280245083/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4677703/16777216) := rpow_mid 10 (by norm_num) rp73 rp74 h1 h2
  have hx10 : (2806679/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2829417/1048576) := imul_nn (2806679/1048576) (2829417/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (43/16) (11369/1048576) (by norm_num) hx10
  have hc10 : (-9034153567/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-4469253139/5000000000) := cos_encl2 _ (43/16) (isub (-9034153567/10000000000) (-4469253139/5000000000) (imul_py (-898659403/1000000000) (-1797213163/2000000000) pt72.1 hd10.1 (by norm_num)) (imul_px (-47559537/10000000000) (47559537/10000000000) pt72.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (1072194401/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (4483906549/10000000000) := sin_encl2 _ (43/16) (iadd (1072194401/2500000000) (4483906549/10000000000) (imul_nn (2193106581/5000000000) (4386470991/10000000000) pt72.2 hd10.1 (by norm_num)) (imul_nx (-48717779/5000000000) (48717779/5000000000) pt72.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-629709471/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2447736633/10000000000) := imul_px (-629709471/2500000000) (-2447736633/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1174446571/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (39067833/312500000) := imul_nn (1174446571/10000000000) (39067833/312500000) hp10 hs10 (by norm_num)
  have hS10 : (3143941743/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1896796713/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (1806339463/625000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (29530415739/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (1109207/4194304) := rpow_mid 11 (by norm_num) rp76 rp77 h1 h2
  have hx11 : (2922961/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2946607/1048576) := imul_nn (2922961/1048576) (2946607/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (1433/512) (11823/1048576) (by norm_num) hx11
  have hc11 : (-9456186659/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-9379797247/10000000000) := cos_encl2 _ (1433/512) (isub (-9456186659/10000000000) (-9379797247/10000000000) (imul_py (-294321603/312500000) (-941769261/1000000000) pt75.1 hd11.1 (by norm_num)) (imul_px (-37895363/10000000000) (37895363/10000000000) pt75.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (650902649/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (3467114847/10000000000) := sin_encl2 _ (1433/512) (iadd (650902649/2000000000) (3467114847/10000000000) (imul_nn (134428289/400000000) (3360920867/10000000000) pt75.2 hd11.1 (by norm_num)) (imul_nx (-5309699/500000000) (5309699/500000000) pt75.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2500741109/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2434500427/10000000000) := imul_px (-2500741109/10000000000) (-2434500427/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (844699909/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (229224447/2500000000) := imul_nn (844699909/10000000000) (229224447/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (321600317/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1359092999/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (29746131317/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (30447313527/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2113887/8388608) := rpow_mid 12 (by norm_num) rp79 rp80 h1 h2
  have hx12 : (3029025/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (3053535/1048576) := imul_nn (3029025/1048576) (3053535/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (1485/512) (12255/1048576) (by norm_num) hx12
  have hc12 : (-4869216443/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9681934879/10000000000) := cos_encl2 _ (1485/512) (isub (-4869216443/5000000000) (-9681934879/10000000000) (imul_py (-9710515479/10000000000) (-4854926143/5000000000) pt78.1 hd12.1 (by norm_num)) (imul_px (-27917407/10000000000) (27917407/10000000000) pt78.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (1137523831/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (2502189807/10000000000) := sin_encl2 _ (1485/512) (iadd (1137523831/5000000000) (2502189807/10000000000) (imul_nn (597134291/2500000000) (477740061/2000000000) pt78.2 hd12.1 (by norm_num)) (imul_nx (-56744751/5000000000) (56744751/5000000000) pt78.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2454036079/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2392888511/10000000000) := imul_px (-2454036079/10000000000) (-2392888511/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (562277631/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (630539239/10000000000) := imul_nn (562277631/10000000000) (630539239/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-362167089/2000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-129224439/1250000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (7577102237/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (15538926383/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4044173/16777216) := rpow_mid 13 (by norm_num) rp82 rp83 h1 h2
  have hx13 : (1563167/524288) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1575905/524288) := imul_nn (1563167/524288) (1575905/524288) hT hL13 (by norm_num)
  have hd13 := dtrig _ (6131/2048) (6369/524288) (by norm_num) hx13
  have hc13 : (-990867393/1000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2468032951/2500000000) := cos_encl2 _ (6131/2048) (isub (-990867393/1000000000) (-2468032951/2500000000) (imul_py (-9890767767/10000000000) (-9890037967/10000000000) pt81.1 hd13.1 (by norm_num)) (imul_px (-17906163/10000000000) (17906163/10000000000) pt81.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (676875847/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (1594164641/10000000000) := sin_encl2 _ (6131/2048) (iadd (676875847/5000000000) (1594164641/10000000000) (imul_nn (736951893/5000000000) (1474012549/10000000000) pt81.2 hd13.1 (by norm_num)) (imul_nx (-30038023/2500000000) (30038023/2500000000) pt81.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-1194250333/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2332478093/10000000000) := imul_px (-1194250333/5000000000) (-2332478093/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (159924737/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (384275771/10000000000) := imul_nn (159924737/5000000000) (384275771/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-4199336111/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-673254721/2000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (15314129211/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (31462128537/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (950523/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3881301/16777216) := rpow_mid 14 (by norm_num) rp85 rp86 h1 h2
  have hx14 : (1608259/524288) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1621437/524288) := imul_nn (1608259/524288) (1621437/524288) hT hL14 (by norm_num)
  have hd14 := dtrig _ (1577/512) (6589/524288) (by norm_num) hx14
  have hc14 : (-9988811757/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-4986285791/5000000000) := cos_encl2 _ (1577/512) (isub (-9988811757/10000000000) (-4986285791/5000000000) (imul_py (-499054289/500000000) (-9980297559/10000000000) pt84.1 hd14.1 (by norm_num)) (imul_px (-7725977/10000000000) (7725977/10000000000) pt84.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (489271357/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (740194901/10000000000) := sin_encl2 _ (1577/512) (iadd (489271357/10000000000) (740194901/10000000000) (imul_nn (307354427/5000000000) (153689351/2500000000) pt84.2 hd14.1 (by norm_num)) (imul_nx (-125437497/10000000000) (125437497/10000000000) pt84.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-1155423673/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-1130003769/5000000000) := imul_px (-1155423673/5000000000) (-1130003769/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (110879821/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (171239329/10000000000) := imul_nn (110879821/10000000000) (171239329/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-6510183457/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-5626281143/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (30739138243/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (15816683933/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3657365/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (933893/4194304) := rpow_mid 15 (by norm_num) rp88 rp89 h1 h2
  have hx15 : (3300699/1048576) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (3327653/1048576) := imul_nn (3300699/1048576) (3327653/1048576) hT hL15 (by norm_num)
  have hd15 := dtrig _ (6473/2048) (13477/1048576) (by norm_num) hx15
  have hc15 : (-625039607/625000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-9994910851/10000000000) := cos_encl2 _ (6473/2048) (isub (-625039607/625000000) (-9994910851/10000000000) (imul_py (-1999637037/2000000000) (-4998679689/5000000000) pt87.1 hd15.1 (by norm_num)) (imul_nx (-2448527/10000000000) (2448527/10000000000) pt87.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (-63802123/2000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-7748519/1250000000) := sin_encl2 _ (6473/2048) (iadd (-63802123/2000000000) (-7748519/1250000000) (imul_py (-47626813/2500000000) (-38098303/2000000000) pt87.2 hd15.1 (by norm_num)) (imul_nx (-128503363/10000000000) (128503363/10000000000) pt87.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-1113357761/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-1089425001/5000000000) := imul_px (-1113357761/5000000000) (-1089425001/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (-8878761/1250000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-2702633/2000000000) := imul_px (-8878761/1250000000) (-2702633/2000000000) hp15 hs15 (by norm_num)
  have hS15 : (-8736898979/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-1561026229/2000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (6133621631/2000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (31619854701/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have e1 := imul_nx (27317959/80000000) (3890650327/10000000000) hM hS15 (by norm_num)
  have e2 := imul_nn (3565167573/1000000000) (9263629307/2500000000) hT hI15 (by norm_num)
  have e3 := icmul (-3340073283/1000000000) (-3268275003/1000000000) (((15:ℕ)):ℝ) (by positivity) hr15 (by norm_num)
  have hPR : (226627511/400000000) ≤ PRe 15 σ t ∧ PRe 15 σ t ≤ (330496701/400000000) := iadd (226627511/400000000) (330496701/400000000) (iadd (7813284121/2000000000) (8189033511/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-2559638373/2500000000) (-2268366239/2500000000) hT hS15 (by norm_num)
  have f2 := imul_py (-14080716547/10000000000) (-13417297317/10000000000) hM hI15 (by norm_num)
  have f3 := icmul (-26636283/250000000) (-8107899/400000000) (((15:ℕ)):ℝ) (by positivity) hi15 (by norm_num)
  have hPI : (33814413/100000000) ≤ PIm 15 σ t ∧ PIm 15 σ t ≤ (6072702911/10000000000) := isub (33814413/100000000) (6072702911/10000000000) (isub (127149753/400000000) (5007251591/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (226627511/400000000)^2 ≤ PRe 15 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (33814413/100000000)^2 ≤ PIm 15 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 15 σ t (71/128) (9/16) (75/64) (933893/4194304) (226627511/400000000) (33814413/100000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp15.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx3 (σ t : ℝ) (h1 : (35/64) ≤ σ) (h2 : σ ≤ (71/128)) (h3 : (75/64) ≤ t) (h4 : t ≤ (753/640)) : ZC σ t := by
  refine ⟨14, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (75/64) ≤ t ∧ t ≤ (753/640) := ⟨h3, h4⟩
  have hM : (-29/64) ≤ σ - 1 ∧ σ - 1 ≤ (-57/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5711001/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11484027/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (851739/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (855269/1048576) := imul_nn (851739/1048576) (855269/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1667/2048) (1765/1048576) (by norm_num) hx2
  have hc2 : (1713491563/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1719612683/2500000000) := cos_encl2 _ (1667/2048) (isub (1713491563/2500000000) (1719612683/2500000000) (imul_nn (1716550907/2500000000) (1716553339/2500000000) pt90.1 hd2.1 (by norm_num)) (imul_px (-191209/156250000) (191209/156250000) pt90.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3629292263/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (7281709731/10000000000) := sin_encl2 _ (1667/2048) (iadd (3629292263/5000000000) (7281709731/10000000000) (imul_nn (3635070989/5000000000) (7270152279/10000000000) pt90.2 hd2.1 (by norm_num)) (imul_px (-2889363/2500000000) (2889363/2500000000) pt90.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1166552547/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1177077203/2500000000) := imul_nn (1166552547/2500000000) (1177077203/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (2470838039/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4984340141/10000000000) := imul_nn (2470838039/5000000000) (4984340141/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3666552547/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3677077203/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2470838039/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4984340141/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9121507/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4600069/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (674987/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (677717/524288) := imul_nn (674987/524288) (677717/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1321/1024) (1365/524288) (by norm_num) hx3
  have hc3 : (2745808111/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2795849343/10000000000) := cos_encl2 _ (1321/1024) (isub (2745808111/10000000000) (2795849343/10000000000) (imul_nn (2770824031/10000000000) (2770833423/10000000000) pt91.1 hd3.1 (by norm_num)) (imul_px (-312699/125000000) (312699/125000000) pt91.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9601212369/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9615672837/10000000000) := sin_encl2 _ (1321/1024) (iadd (9601212369/10000000000) (9615672837/10000000000) (imul_nn (120105329/125000000) (4804229443/5000000000) pt91.2 hd3.1 (by norm_num)) (imul_px (-7213951/10000000000) (7213951/10000000000) pt91.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1492852443/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1533162581/10000000000) := imul_nn (1492852443/10000000000) (1533162581/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (5220027317/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (131823893/250000000) := imul_nn (5220027317/10000000000) (131823893/250000000) hp3 hs3 (by norm_num)
  have hS3 : (16159062631/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16241471393/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2032340679/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10257295861/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3888075/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7860831/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (851739/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (855269/524288) := imul_nn (851739/524288) (855269/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1667/1024) (1765/524288) (by norm_num) hx4
  have hc4 : (-302316303/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-537409821/10000000000) := cos_encl2 _ (1667/1024) (isub (-302316303/5000000000) (-537409821/10000000000) (imul_py (-35688927/625000000) (-114203919/2000000000) pt92.1 hd4.1 (by norm_num)) (imul_px (-16804887/5000000000) (16804887/5000000000) pt92.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (2495426107/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9985605667/10000000000) := sin_encl2 _ (1667/1024) (iadd (2495426107/2500000000) (9985605667/10000000000) (imul_nn (249590669/250000000) (1996736667/2000000000) pt92.2 hd4.1 (by norm_num)) (imul_nx (-480583/2500000000) (480583/2500000000) pt92.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-56659159/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-249086581/10000000000) := imul_px (-56659159/2000000000) (-249086581/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1156616671/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1169669011/2500000000) := imul_nn (1156616671/2500000000) (1169669011/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (3968941709/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3998096203/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14788170079/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2987194381/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (858855/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3478891/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1977291/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1985589/1048576) := imul_nn (1977291/1048576) (1985589/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1935/1024) (4149/1048576) (by norm_num) hx5
  have hc5 : (-126893637/400000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-193573079/625000000) := cos_encl2 _ (1935/1024) (isub (-126893637/400000000) (-193573079/625000000) (imul_py (-626953473/2000000000) (-391842853/1250000000) pt93.1 hd5.1 (by norm_num)) (imul_px (-939339/250000000) (939339/250000000) pt93.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4741740417/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1901672487/2000000000) := sin_encl2 _ (1935/1024) (iadd (4741740417/5000000000) (1901672487/2000000000) (imul_nn (4747942233/5000000000) (9495958803/10000000000) pt93.2 hd5.1 (by norm_num)) (imul_nx (-775227/625000000) (775227/625000000) pt93.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-263124187/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1268396047/10000000000) := imul_px (-263124187/2000000000) (-1268396047/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (1941903813/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (197163561/500000000) := imul_nn (1941903813/5000000000) (197163561/500000000) hp5 hs5 (by norm_num)
  have hS5 : (14560145901/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (2944797753/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (3734395541/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (30206789/16000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3104981/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3148753/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (1100857/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1105351/524288) := imul_nn (1100857/524288) (1105351/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4309/2048) (2247/524288) (by norm_num) hx6
  have hc6 : (-1279972797/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-504602729/1000000000) := cos_encl2 _ (4309/2048) (isub (-1279972797/2500000000) (-504602729/1000000000) (imul_py (-5082982581/10000000000) (-5082935897/10000000000) pt94.1 hd6.1 (by norm_num)) (imul_px (-36908607/10000000000) (36908607/10000000000) pt94.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4294973581/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (345343827/400000000) := sin_encl2 _ (4309/2048) (iadd (4294973581/5000000000) (345343827/400000000) (imul_nn (269116621/312500000) (1722362193/2000000000) pt94.2 hd6.1 (by norm_num)) (imul_nx (-2178471/1000000000) (2178471/1000000000) pt94.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-192180547/1000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-373549911/2000000000) := imul_px (-192180547/1000000000) (-373549911/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (794876299/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3240711723/10000000000) := imul_nn (794876299/2500000000) (3240711723/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (12638340431/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1285623921/1000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (21851482901/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (691248589/312500000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1425261/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5788381/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (1195567/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1200593/524288) := imul_nn (1195567/524288) (1200593/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (585/256) (2513/524288) (by norm_num) hx7
  have hc7 : (-1646888159/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-3257525701/5000000000) := cos_encl2 _ (585/256) (isub (-1646888159/2500000000) (-3257525701/5000000000) (imul_py (-51182341/78125000) (-655126439/1000000000) pt95.1 hd7.1 (by norm_num)) (imul_px (-9053247/2500000000) (9053247/2500000000) pt95.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (1504727773/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (3793264493/5000000000) := sin_encl2 _ (585/256) (iadd (1504727773/2000000000) (3793264493/5000000000) (imul_nn (7555040531/10000000000) (188878183/250000000) pt95.2 hd7.1 (by norm_num)) (imul_nx (-15700833/5000000000) (15700833/5000000000) pt95.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-2272800477/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-2213871163/10000000000) := imul_px (-2272800477/10000000000) (-2213871163/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (63914949/250000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (40897839/156250000) := imul_nn (63914949/250000000) (40897839/156250000) hp7 hs7 (by norm_num)
  have hS7 : (5182769977/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (10642368047/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (24408080861/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (773044267/312500000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5294037/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5380749/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (2555217/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2565807/1048576) := imul_nn (2555217/1048576) (2565807/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (5001/2048) (5295/1048576) (by norm_num) hx8
  have hc8 : (-768288571/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-476109331/625000000) := cos_encl2 _ (5001/2048) (isub (-768288571/1000000000) (-476109331/625000000) (imul_py (-3825183137/5000000000) (-1912567183/2500000000) pt96.1 hd8.1 (by norm_num)) (imul_px (-8129859/2500000000) (8129859/2500000000) pt96.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (6401153487/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (6478499789/10000000000) := sin_encl2 _ (5001/2048) (iadd (6401153487/10000000000) (6478499789/10000000000) (imul_nn (402486599/625000000) (1609966923/2500000000) pt96.2 hd8.1 (by norm_num)) (imul_nx (-38632097/10000000000) (38632097/10000000000) pt96.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1232018459/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-37558979/156250000) := imul_px (-1232018459/5000000000) (-37558979/156250000) hp8 hc8 (by norm_num)
  have hi8 : (504969707/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2077769117/10000000000) := imul_nn (504969707/2500000000) (2077769117/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (1975375759/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (8238593391/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (26427959689/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (26815185661/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4959219/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (157659/524288) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (2699949/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2710867/1048576) := imul_nn (2699949/1048576) (2710867/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (1321/512) (5459/1048576) (by norm_num) hx9
  have hc9 : (-8492217331/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8436660819/10000000000) := cos_encl2 _ (1321/512) (isub (-8492217331/10000000000) (-8436660819/10000000000) (imul_py (-846449643/1000000000) (-211609543/250000000) pt97.1 hd9.1 (by norm_num)) (imul_px (-27720901/10000000000) (27720901/10000000000) pt97.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (5280548559/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (671094361/1250000000) := sin_encl2 _ (1321/512) (iadd (5280548559/10000000000) (671094361/1250000000) (imul_nn (5324615643/10000000000) (1331171951/2500000000) pt97.2 hd9.1 (by norm_num)) (imul_nx (-11016771/2500000000) (11016771/2500000000) pt97.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2553700433/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-155863347/625000000) := imul_px (-2553700433/10000000000) (-155863347/625000000) hp9 hc9 (by norm_num)
  have hi9 : (19511131/125000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1614441923/10000000000) := imul_nn (19511131/125000000) (1614441923/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (5347802603/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (5744779839/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (27988850169/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (444212931/156250000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2338849/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4762611/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (2829153/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2840735/1048576) := imul_nn (2829153/1048576) (2840735/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5537/2048) (5791/1048576) (by norm_num) hx10
  have hc10 : (-9079527273/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-1129068029/1250000000) := cos_encl2 _ (5537/2048) (isub (-9079527273/10000000000) (-1129068029/1250000000) (imul_py (-9056104807/10000000000) (-4527983349/5000000000) pt98.1 hd10.1 (by norm_num)) (imul_px (-11711233/5000000000) (11711233/5000000000) pt98.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (4191025223/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (429111871/1000000000) := sin_encl2 _ (5537/2048) (iadd (4191025223/10000000000) (429111871/1000000000) (imul_nn (4241039627/10000000000) (2120552153/5000000000) pt98.2 hd10.1 (by norm_num)) (imul_nx (-12503601/2500000000) (12503601/2500000000) pt98.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-322179917/1250000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-314798311/1250000000) := imul_px (-322179917/1250000000) (-314798311/1250000000) hp10 hc10 (by norm_num)
  have hi10 : (233702067/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (38066747/312500000) := imul_nn (233702067/2000000000) (38066747/312500000) hp10 hs10 (by norm_num)
  have hS10 : (2770363267/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3226393351/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (3644670063/1250000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (926492609/312500000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4436823/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4520729/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (184129/65536) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (184895/65536) := imul_nn (184129/65536) (184895/65536) hT hL11 (by norm_num)
  have hd11 := dtrig _ (2883/1024) (383/65536) (by norm_num) hx11
  have hc11 : (-37076221/39062500) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1890780093/2000000000) := cos_encl2 _ (2883/1024) (isub (-37076221/39062500) (-1890780093/2000000000) (imul_py (-2368196851/2500000000) (-9472625637/10000000000) pt99.1 hd11.1 (by norm_num)) (imul_px (-4681293/2500000000) (4681293/2500000000) pt99.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (629738353/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (26075733/80000000) := sin_encl2 _ (2883/1024) (iadd (629738353/2000000000) (26075733/80000000) (imul_nn (801012959/2500000000) (1602053277/5000000000) pt99.2 hd11.1 (by norm_num)) (imul_nx (-55360071/10000000000) (55360071/10000000000) pt99.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-39961707/156250000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1250066847/5000000000) := imul_px (-39961707/156250000) (-1250066847/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (166537619/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (439142147/5000000000) := imul_nn (166537619/2000000000) (439142147/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (212814019/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (726259657/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (29990048599/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (15263023891/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4227769/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4310651/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (3053453/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (3065971/1048576) := imul_nn (3053453/1048576) (3065971/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (747/256) (6259/1048576) (by norm_num) hx12
  have hc12 : (-4882119621/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9737591043/10000000000) := cos_encl2 _ (747/256) (isub (-4882119621/5000000000) (-9737591043/10000000000) (imul_py (-9751001999/10000000000) (-4875414143/5000000000) pt100.1 hd12.1 (by norm_num)) (imul_px (-13237243/10000000000) (13237243/10000000000) pt100.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (269925463/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1137925801/5000000000) := sin_encl2 _ (747/256) (iadd (269925463/1250000000) (1137925801/5000000000) (imul_nn (2217607899/10000000000) (2217647407/10000000000) pt100.2 hd12.1 (by norm_num)) (imul_nx (-11640839/2000000000) (11640839/2000000000) pt100.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-627193267/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-490764207/2000000000) := imul_px (-627193267/2500000000) (-490764207/2000000000) hp12 hc12 (by norm_num)
  have hi12 : (272079111/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (292372763/5000000000) := imul_nn (272079111/5000000000) (292372763/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-2295959049/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-863780689/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (30534206821/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (7777698327/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (505521/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2063015/8388608) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (1575807/524288) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1582209/524288) := imul_nn (1575807/524288) (1582209/524288) hT hL13 (by norm_num)
  have hd13 := dtrig _ (771/256) (3201/524288) (by norm_num) hx13
  have hc13 : (-4961844701/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9907690431/10000000000) := cos_encl2 _ (771/256) (isub (-4961844701/5000000000) (-9907690431/10000000000) (imul_py (-9915782323/10000000000) (-991559751/1000000000) pt101.1 hd13.1 (by norm_num)) (imul_px (-7907079/10000000000) (7907079/10000000000) pt101.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (617263453/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (677815569/5000000000) := sin_encl2 _ (771/256) (iadd (617263453/5000000000) (677815569/5000000000) (imul_nn (161883369/1250000000) (323772773/2500000000) pt101.2 hd13.1 (by norm_num)) (imul_nx (-30270023/5000000000) (30270023/5000000000) pt101.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-1220269209/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1194130319/5000000000) := imul_px (-1220269209/5000000000) (-1194130319/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (74396047/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (66678223/2000000000) := imul_nn (74396047/2500000000) (66678223/2000000000) hp13 hs13 (by norm_num)
  have hS13 : (-4736497467/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-64309719/156250000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (30831791009/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (31444184423/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (242581/1048576) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1981077/8388608) := rpow_mid 14 (by norm_num) rp103 rp104 h1 h2
  have hx14 : (1621229/524288) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1627923/524288) := imul_nn (1621229/524288) (1627923/524288) hT hL14 (by norm_num)
  have hd14 := dtrig _ (3173/1024) (3347/524288) (by norm_num) hx14
  have hc14 : (-9993515349/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9987828427/10000000000) := cos_encl2 _ (3173/1024) (isub (-9993515349/10000000000) (-9987828427/10000000000) (imul_py (-124884671/125000000) (-624410631/625000000) pt102.1 hd14.1 (by norm_num)) (imul_px (-2741669/10000000000) (2741669/10000000000) pt102.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (365677471/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (246623171/5000000000) := sin_encl2 _ (3173/1024) (iadd (365677471/10000000000) (246623171/5000000000) (imul_nn (42945753/1000000000) (429466283/10000000000) pt102.2 hd14.1 (by norm_num)) (imul_nx (-63780059/10000000000) (63780059/10000000000) pt102.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-18438253/78125000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-2310616881/10000000000) := imul_px (-18438253/78125000) (-2310616881/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (84597021/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (116486429/10000000000) := imul_nn (84597021/10000000000) (116486429/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-7096593851/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-6426438897/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (3091638803/1000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (7890167713/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_nx (2861773571/10000000000) (3215644089/10000000000) hM hS14 (by norm_num)
  have e2 := imul_nn (18115071111/5000000000) (185665509/50000000) hT hI14 (by norm_num)
  have e3 := icmul (-129067771/39062500) (-16174318167/5000000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (6050566417/10000000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (1600021911/2000000000) := iadd (6050566417/10000000000) (1600021911/2000000000) (iadd (39091915793/10000000000) (40348745889/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-8349586203/10000000000) (-3765491541/5000000000) hT hS14 (by norm_num)
  have f2 := imul_py (-715046449/500000000) (-3441863511/2500000000) hM hI14 (by norm_num)
  have f3 := icmul (592179147/5000000000) (815405003/5000000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (757411567/2000000000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (1396396901/2500000000) := isub (757411567/2000000000) (1396396901/2500000000) (isub (5417867841/10000000000) (3384972949/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6050566417/10000000000)^2 ≤ PRe 14 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (757411567/2000000000)^2 ≤ PIm 14 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 14 σ t (35/64) (71/128) (753/640) (1981077/8388608) (6050566417/10000000000) (757411567/2000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx4 (σ t : ℝ) (h1 : (35/64) ≤ σ) (h2 : σ ≤ (71/128)) (h3 : (753/640) ≤ t) (h4 : t ≤ (189/160)) : ZC σ t := by
  refine ⟨14, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (753/640) ≤ t ∧ t ≤ (189/160) := ⟨h3, h4⟩
  have hM : (-29/64) ≤ σ - 1 ∧ σ - 1 ≤ (-57/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5711001/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11484027/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (427573/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (429515/524288) := imul_nn (427573/524288) (429515/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (837/1024) (971/524288) (by norm_num) hx2
  have hc2 : (6827804443/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (6854832111/10000000000) := cos_encl2 _ (837/1024) (isub (6827804443/10000000000) (6854832111/10000000000) (imul_nn (684131241/1000000000) (427582759/625000000) pt105.1 hd2.1 (by norm_num)) (imul_px (-13507967/10000000000) (13507967/10000000000) pt105.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (7280895383/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1461249729/2000000000) := sin_encl2 _ (837/1024) (iadd (7280895383/10000000000) (1461249729/2000000000) (imul_nn (7293565759/10000000000) (7293578269/10000000000) pt105.2 hd2.1 (by norm_num)) (imul_px (-1583797/1250000000) (1583797/1250000000) pt105.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2324199557/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2346070917/5000000000) := imul_nn (2324199557/5000000000) (2346070917/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (4956865407/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (5001137061/10000000000) := imul_nn (4956865407/10000000000) (5001137061/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (7324199557/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7346070917/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4956865407/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (5001137061/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9121507/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4600069/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1354873/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1360775/1048576) := imul_nn (1354873/1048576) (1360775/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (663/512) (2951/1048576) (by norm_num) hx3
  have hc3 : (539358943/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2750963047/10000000000) := cos_encl2 _ (663/512) (isub (539358943/2000000000) (2750963047/10000000000) (imul_nn (2723873487/10000000000) (108955371/400000000) pt106.1 hd3.1 (by norm_num)) (imul_px (-6769693/2500000000) (6769693/2500000000) pt106.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (2403542459/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9629539559/10000000000) := sin_encl2 _ (663/512) (iadd (2403542459/2500000000) (9629539559/10000000000) (imul_nn (1924367129/2000000000) (7697499/8000000) pt106.2 hd3.1 (by norm_num)) (imul_px (-7665809/10000000000) (7665809/10000000000) pt106.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (293240927/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (18856853/125000000) := imul_nn (293240927/2000000000) (18856853/125000000) hp3 hc3 (by norm_num)
  have hi3 : (5227072087/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1320139957/2500000000) := imul_nn (5227072087/10000000000) (1320139957/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (16114603749/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8100345037/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (5091968747/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10281696889/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3888075/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7860831/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1710221/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1717107/1048576) := imul_nn (1710221/1048576) (1717107/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3347/2048) (3443/1048576) (by norm_num) hx4
  have hc4 : (-333576381/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-601611601/10000000000) := cos_encl2 _ (3347/2048) (isub (-333576381/5000000000) (-601611601/10000000000) (imul_py (-158595973/2500000000) (-634380471/10000000000) pt107.1 hd4.1 (by norm_num)) (imul_px (-3276887/1000000000) (3276887/1000000000) pt107.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9977720769/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9981940569/10000000000) := sin_encl2 _ (3347/2048) (iadd (9977720769/10000000000) (9981940569/10000000000) (imul_nn (9979803769/10000000000) (9979857569/10000000000) pt107.2 hd4.1 (by norm_num)) (imul_nx (-2083/10000000) (2083/10000000) pt107.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-78147279/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-278843763/10000000000) := imul_px (-78147279/2500000000) (-278843763/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (115615507/250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (584619849/1250000000) := imul_nn (115615507/250000000) (584619849/1250000000) hp4 hs4 (by norm_num)
  have hS4 : (15802014633/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (15921846311/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (7404278887/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14958655681/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (858855/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3478891/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (496397/262144) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (498419/262144) := imul_nn (496397/262144) (498419/262144) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1943/1024) (1011/262144) (by norm_num) hx5
  have hc5 : (-324538523/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-3172307151/10000000000) := cos_encl2 _ (1943/1024) (isub (-324538523/1000000000) (-3172307151/10000000000) (imul_py (-3208858123/10000000000) (-1604417129/5000000000) pt108.1 hd5.1 (by norm_num)) (imul_px (-36527107/10000000000) (36527107/10000000000) pt108.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (472936649/500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4741777181/5000000000) := sin_encl2 _ (1943/1024) (iadd (472936649/500000000) (4741777181/5000000000) (imul_nn (2367777113/2500000000) (947117889/1000000000) pt108.2 hd5.1 (by norm_num)) (imul_nx (-773467/625000000) (773467/625000000) pt108.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-672956793/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-259833513/2000000000) := imul_px (-672956793/5000000000) (-259833513/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (3873672539/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (30726429/78125000) := imul_nn (3873672539/10000000000) (30726429/78125000) hp5 hs5 (by norm_num)
  have hS5 : (14456101047/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (7311339373/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (18682230313/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (18891638593/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3104981/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3148753/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (34539/16384) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (34677/16384) := imul_nn (34539/16384) (34677/16384) hT hL6 (by norm_num)
  have hd6 := dtrig _ (2163/1024) (69/16384) (by norm_num) hx6
  have hc6 : (-1297595117/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-511815663/1000000000) := cos_encl2 _ (2163/1024) (isub (-1297595117/2500000000) (-511815663/1000000000) (imul_py (-1288572851/2500000000) (-2577122847/5000000000) pt109.1 hd6.1 (by norm_num)) (imul_px (-4511133/1250000000) (4511133/1250000000) pt109.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (2136884781/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (8591028951/10000000000) := sin_encl2 _ (2163/1024) (iadd (2136884781/2500000000) (8591028951/10000000000) (imul_nn (214231151/250000000) (1713864407/2000000000) pt109.2 hd6.1 (by norm_num)) (imul_nx (-5426729/2500000000) (5426729/2500000000) pt109.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1948264369/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-378889539/2000000000) := imul_px (-1948264369/10000000000) (-378889539/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (197738011/625000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (806183463/2500000000) := imul_nn (197738011/625000000) (806183463/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (6253918339/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (12728231051/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (21846038489/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (4423274489/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1425261/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5788381/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (300061/131072) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (301283/131072) := imul_nn (300061/131072) (301283/131072) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2349/1024) (611/131072) (by norm_num) hx7
  have hc7 : (-6652437153/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-822808429/1250000000) := cos_encl2 _ (2349/1024) (isub (-6652437153/10000000000) (-822808429/1250000000) (imul_py (-6617488243/10000000000) (-3308708171/5000000000) pt110.1 hd7.1 (by norm_num)) (imul_px (-3494891/1000000000) (3494891/1000000000) pt110.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (7466326843/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (7528103941/10000000000) := sin_encl2 _ (2349/1024) (iadd (7466326843/10000000000) (7528103941/10000000000) (imul_nn (3748587331/5000000000) (3748628061/5000000000) pt110.2 hd7.1 (by norm_num)) (imul_nx (-30847819/10000000000) (30847819/10000000000) pt110.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-2295186569/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-2236779717/10000000000) := imul_px (-2295186569/10000000000) (-2236779717/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (634280709/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (519460843/2000000000) := imul_nn (634280709/2500000000) (519460843/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (10212650109/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (5245725667/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (975326453/400000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1235683833/500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5294037/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5380749/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (1282719/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1288033/524288) := imul_nn (1282719/524288) (1288033/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (5021/2048) (2657/524288) (by norm_num) hx8
  have hc8 : (-7745145767/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7680534811/10000000000) := cos_encl2 _ (5021/2048) (isub (-7745145767/10000000000) (-7680534811/10000000000) (imul_py (-1928222453/2500000000) (-3856395383/5000000000) pt111.1 hd8.1 (by norm_num)) (imul_px (-6451191/2000000000) (6451191/2000000000) pt111.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (6325681883/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (800492347/1250000000) := sin_encl2 _ (5021/2048) (iadd (6325681883/10000000000) (800492347/1250000000) (imul_nn (3182384731/5000000000) (6364851197/10000000000) pt111.2 hd8.1 (by norm_num)) (imul_nx (-39087579/10000000000) (39087579/10000000000) pt111.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-155250301/625000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-96943463/400000000) := imul_px (-155250301/625000000) (-96943463/400000000) hp8 hc8 (by norm_num)
  have hi8 : (124753989/625000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (410771217/2000000000) := imul_nn (124753989/625000000) (410771217/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (7728645293/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (8067864759/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (26379225149/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (5353506549/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4959219/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (157659/524288) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (2710749/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2721571/1048576) := imul_nn (2710749/1048576) (2721571/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5305/2048) (5411/1048576) (by norm_num) hx9
  have hc9 : (-854567717/1000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8491508081/10000000000) := cos_encl2 _ (5305/2048) (isub (-854567717/1000000000) (-8491508081/10000000000) (imul_py (-8518649337/10000000000) (-4259267957/5000000000) pt112.1 hd9.1 (by norm_num)) (imul_px (-27027833/10000000000) (27027833/10000000000) pt112.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (5193586453/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (1056314861/2000000000) := sin_encl2 _ (5305/2048) (iadd (5193586453/10000000000) (1056314861/2000000000) (imul_nn (523754551/1000000000) (327350953/625000000) pt112.2 hd9.1 (by norm_num)) (imul_nx (-43959057/10000000000) (43959057/10000000000) pt112.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2569776377/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-251002599/1000000000) := imul_px (-2569776377/10000000000) (-251002599/1000000000) hp9 hc9 (by norm_num)
  have hi9 : (307037027/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1588225791/10000000000) := imul_nn (307037027/2000000000) (1588225791/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (1289717229/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (5557838769/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (6978602571/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (3544469817/1250000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2338849/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4762611/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (710091/262144) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (713013/262144) := imul_nn (710091/262144) (713013/262144) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5559/2048) (1461/262144) (by norm_num) hx10
  have hc10 : (-4562116729/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-2269476379/2500000000) := cos_encl2 _ (5559/2048) (isub (-4562116729/5000000000) (-2269476379/2500000000) (imul_py (-9101140161/10000000000) (-9100998813/10000000000) pt113.1 hd10.1 (by norm_num)) (imul_px (-23093297/10000000000) (23093297/10000000000) pt113.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (1023197903/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (26214389/62500000) := sin_encl2 _ (5559/2048) (iadd (1023197903/2500000000) (26214389/62500000) (imul_nn (4143514749/10000000000) (4143579103/10000000000) pt113.2 hd10.1 (by norm_num)) (imul_nx (-50723137/10000000000) (50723137/10000000000) pt113.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-323766281/1250000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-1265516891/5000000000) := imul_px (-323766281/1250000000) (-1265516891/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (570560787/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1190652251/10000000000) := imul_nn (570560787/5000000000) (1190652251/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (642184667/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3026804987/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (14527765929/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (29546410787/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4436823/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4520729/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (1478915/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1485053/524288) := imul_nn (1478915/524288) (1485053/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5789/2048) (3069/524288) (by norm_num) hx11
  have hc11 : (-9526304727/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-296558693/312500000) := cos_encl2 _ (5789/2048) (isub (-9526304727/10000000000) (-296558693/312500000) (imul_py (-4754086451/5000000000) (-9508010001/10000000000) pt114.1 hd11.1 (by norm_num)) (imul_px (-725273/400000000) (725273/400000000) pt114.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (1520906139/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1576590219/5000000000) := sin_encl2 _ (5789/2048) (iadd (1520906139/5000000000) (1576590219/5000000000) (imul_nn (3097469823/10000000000) (3097522893/10000000000) pt114.2 hd11.1 (by norm_num)) (imul_nx (-11131509/2000000000) (11131509/2000000000) pt114.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2566924217/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2509648189/10000000000) := imul_px (-2566924217/10000000000) (-2509648189/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (804423253/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (169928959/2000000000) := imul_nn (804423253/10000000000) (169928959/2000000000) hp11 hs11 (by norm_num)
  have hS11 : (1814451/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (258578399/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (29859955111/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (15198027791/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4227769/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4310651/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (3065667/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (3078333/1048576) := imul_nn (3065667/1048576) (3078333/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (375/128) (6333/1048576) (by norm_num) hx12
  have hc12 : (-4894511309/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1952687783/2000000000) := cos_encl2 _ (375/128) (isub (-4894511309/5000000000) (-1952687783/2000000000) (imul_py (-122203999/125000000) (-9776141613/10000000000) pt115.1 hd12.1 (by norm_num)) (imul_px (-6351349/5000000000) (6351349/5000000000) pt115.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (2044144583/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (270284181/1250000000) := sin_encl2 _ (375/128) (iadd (2044144583/10000000000) (270284181/1250000000) (imul_nn (420637967/2000000000) (525807049/2500000000) pt115.2 hd12.1 (by norm_num)) (imul_nx (-14761313/2500000000) (14761313/2500000000) pt115.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2515140781/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2460334561/10000000000) := imul_px (-2515140781/10000000000) (-2460334561/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (257556769/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (555563343/10000000000) := imul_nn (257556769/5000000000) (555563343/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-251332633/1000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-1943177763/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (30375068649/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1238064757/400000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (505521/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2063015/8388608) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (3164417/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3177215/1048576) := imul_nn (3164417/1048576) (3177215/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (6193/2048) (6399/1048576) (by norm_num) hx13
  have hc13 : (-9938016509/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9923503317/10000000000) := cos_encl2 _ (6193/2048) (isub (-9938016509/10000000000) (-9923503317/10000000000) (imul_py (-9930852373/10000000000) (-9930667453/10000000000) pt116.1 hd13.1 (by norm_num)) (imul_px (-895517/1250000000) (895517/1250000000) pt116.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (13916623/125000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (246911797/2000000000) := sin_encl2 _ (6193/2048) (iadd (13916623/125000000) (246911797/2000000000) (imul_nn (586966741/5000000000) (1173955343/10000000000) pt116.2 hd13.1 (by norm_num)) (imul_nx (-30301821/5000000000) (30301821/5000000000) pt116.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2444061891/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2392072353/10000000000) := imul_px (-2444061891/10000000000) (-2392072353/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (26836949/1000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (151807887/5000000000) := imul_nn (26836949/1000000000) (151807887/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-4957388221/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1083812529/2500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (30643438139/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (31255234699/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (242581/1048576) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1981077/8388608) := rpow_mid 14 (by norm_num) rp103 rp104 h1 h2
  have hx14 : (3255845/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3269083/1048576) := imul_nn (3255845/1048576) (3269083/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (1593/512) (6619/1048576) (by norm_num) hx14
  have hc14 : (-249933269/250000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1249163923/1250000000) := cos_encl2 _ (1593/512) (isub (-249933269/250000000) (-1249163923/1250000000) (imul_py (-4997710321/5000000000) (-4997610751/5000000000) pt117.1 hd14.1 (by norm_num)) (imul_px (-955059/5000000000) (955059/5000000000) pt117.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (239498261/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (73138777/2000000000) := sin_encl2 _ (1593/512) (iadd (239498261/10000000000) (73138777/2000000000) (imul_nn (151296529/5000000000) (18912443/625000000) pt117.2 hd14.1 (by norm_num)) (imul_nx (-63094797/10000000000) (63094797/10000000000) pt117.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-2360997443/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-2311885327/10000000000) := imul_px (-2360997443/10000000000) (-2311885327/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (5540631/1000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (43181643/5000000000) := imul_nn (5540631/1000000000) (43181643/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-7146861/9765625) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-6647135443/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (30698844449/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (6268319597/2000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_nx (2960052501/10000000000) (207258969/625000000) hM hS14 (by norm_num)
  have e2 := imul_nn (9029777293/2500000000) (1851113131/500000000) hT hI14 (by norm_num)
  have e3 := icmul (-16526982101/5000000000) (-16183197289/5000000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (6025197471/10000000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (3986005773/5000000000) := iadd (6025197471/10000000000) (3986005773/5000000000) (iadd (39079161673/10000000000) (10084601531/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-4322421533/5000000000) (-3910385147/5000000000) hT hS14 (by norm_num)
  have f2 := imul_py (-14201661587/10000000000) (-427205599/312500000) hM hI14 (by norm_num)
  have f3 := icmul (38784417/500000000) (302271501/2500000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (1908325049/5000000000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (5605202953/10000000000) := isub (1908325049/5000000000) (5605202953/10000000000) (isub (2512868051/5000000000) (6380891293/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6025197471/10000000000)^2 ≤ PRe 14 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1908325049/5000000000)^2 ≤ PIm 14 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 14 σ t (35/64) (71/128) (189/160) (1981077/8388608) (6025197471/10000000000) (1908325049/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx5 (σ t : ℝ) (h1 : (71/128) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (75/64) ≤ t) (h4 : t ≤ (753/640)) : ZC σ t := by
  refine ⟨12, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (75/64) ≤ t ∧ t ≤ (753/640) := ⟨h3, h4⟩
  have hM : (-57/128) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11422007/16777216) := rpow_mid 2 (by norm_num) rp49 rp50 h1 h2
  have hx2 : (851739/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (855269/1048576) := imul_nn (851739/1048576) (855269/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1667/2048) (1765/1048576) (by norm_num) hx2
  have hc2 : (1713491563/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1719612683/2500000000) := cos_encl2 _ (1667/2048) (isub (1713491563/2500000000) (1719612683/2500000000) (imul_nn (1716550907/2500000000) (1716553339/2500000000) pt90.1 hd2.1 (by norm_num)) (imul_px (-191209/156250000) (191209/156250000) pt90.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3629292263/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (7281709731/10000000000) := sin_encl2 _ (1667/2048) (iadd (3629292263/5000000000) (7281709731/10000000000) (imul_nn (3635070989/5000000000) (7270152279/10000000000) pt90.2 hd2.1 (by norm_num)) (imul_px (-2889363/2500000000) (2889363/2500000000) pt90.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1160252429/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (234144069/500000000) := imul_nn (1160252429/2500000000) (234144069/500000000) hp2 hc2 (by norm_num)
  have hi2 : (4914987917/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (495742199/1000000000) := imul_nn (4914987917/10000000000) (495742199/1000000000) hp2 hs2 (by norm_num)
  have hS2 : (3660252429/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (734144069/500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4914987917/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (495742199/1000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (1140189/2097152) := rpow_mid 3 (by norm_num) rp52 rp53 h1 h2
  have hx3 : (674987/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (677717/524288) := imul_nn (674987/524288) (677717/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1321/1024) (1365/524288) (by norm_num) hx3
  have hc3 : (2745808111/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2795849343/10000000000) := cos_encl2 _ (1321/1024) (isub (2745808111/10000000000) (2795849343/10000000000) (imul_nn (2770824031/10000000000) (2770833423/10000000000) pt91.1 hd3.1 (by norm_num)) (imul_px (-312699/125000000) (312699/125000000) pt91.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9601212369/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9615672837/10000000000) := sin_encl2 _ (1321/1024) (iadd (9601212369/10000000000) (9615672837/10000000000) (imul_nn (120105329/125000000) (4804229443/5000000000) pt91.2 hd3.1 (by norm_num)) (imul_px (-7213951/10000000000) (7213951/10000000000) pt91.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (185011783/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2968867/19531250) := imul_nn (185011783/1250000000) (2968867/19531250) hp3 hc3 (by norm_num)
  have hi3 : (5175416047/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5227892111/10000000000) := imul_nn (5175416047/10000000000) (5227892111/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (806055199/500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (4050735321/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2522600991/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10185314101/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7776155/16777216) := rpow_mid 4 (by norm_num) rp55 rp56 h1 h2
  have hx4 : (851739/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (855269/524288) := imul_nn (851739/524288) (855269/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1667/1024) (1765/524288) (by norm_num) hx4
  have hc4 : (-302316303/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-537409821/10000000000) := cos_encl2 _ (1667/1024) (isub (-302316303/5000000000) (-537409821/10000000000) (imul_py (-35688927/625000000) (-114203919/2000000000) pt92.1 hd4.1 (by norm_num)) (imul_px (-16804887/5000000000) (16804887/5000000000) pt92.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (2495426107/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9985605667/10000000000) := sin_encl2 _ (1667/1024) (iadd (2495426107/2500000000) (9985605667/10000000000) (imul_nn (249590669/250000000) (1996736667/2000000000) pt92.2 hd4.1 (by norm_num)) (imul_nx (-480583/2500000000) (480583/2500000000) pt92.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-70061041/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-24640341/1000000000) := imul_px (-70061041/2500000000) (-24640341/1000000000) hp4 hc4 (by norm_num)
  have hi4 : (4576630199/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (925655573/2000000000) := imul_nn (4576630199/10000000000) (925655573/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (1980107477/1250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (7978268937/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14667034163/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7406795983/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6870845/16777216) := rpow_mid 5 (by norm_num) rp58 rp59 h1 h2
  have hx5 : (1977291/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1985589/1048576) := imul_nn (1977291/1048576) (1985589/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1935/1024) (4149/1048576) (by norm_num) hx5
  have hc5 : (-126893637/400000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-193573079/625000000) := cos_encl2 _ (1935/1024) (isub (-126893637/400000000) (-193573079/625000000) (imul_py (-626953473/2000000000) (-391842853/1250000000) pt93.1 hd5.1 (by norm_num)) (imul_px (-939339/250000000) (939339/250000000) pt93.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4741740417/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1901672487/2000000000) := sin_encl2 _ (1935/1024) (iadd (4741740417/5000000000) (1901672487/2000000000) (imul_nn (4747942233/5000000000) (9495958803/10000000000) pt93.2 hd5.1 (by norm_num)) (imul_nx (-775227/625000000) (775227/625000000) pt93.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-1299182343/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1252547281/10000000000) := imul_px (-1299182343/10000000000) (-1252547281/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (3835278967/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1947000161/5000000000) := imul_nn (3835278967/10000000000) (1947000161/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (14541677473/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (14703990593/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1850231313/1000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (584612259/312500000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6209967/16777216) := rpow_mid 6 (by norm_num) rp61 rp62 h1 h2
  have hx6 : (1100857/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1105351/524288) := imul_nn (1100857/524288) (1105351/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4309/2048) (2247/524288) (by norm_num) hx6
  have hc6 : (-1279972797/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-504602729/1000000000) := cos_encl2 _ (4309/2048) (isub (-1279972797/2500000000) (-504602729/1000000000) (imul_py (-5082982581/10000000000) (-5082935897/10000000000) pt94.1 hd6.1 (by norm_num)) (imul_px (-36908607/10000000000) (36908607/10000000000) pt94.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4294973581/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (345343827/400000000) := sin_encl2 _ (4309/2048) (iadd (4294973581/5000000000) (345343827/400000000) (imul_nn (269116621/312500000) (1722362193/2000000000) pt94.2 hd6.1 (by norm_num)) (imul_nx (-2178471/1000000000) (2178471/1000000000) pt94.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-379018251/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-73671471/400000000) := imul_px (-379018251/2000000000) (-73671471/400000000) hp6 hc6 (by norm_num)
  have hi6 : (783827067/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3195663943/10000000000) := imul_nn (783827067/2500000000) (3195663943/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (6323293109/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (6431101909/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (10818810699/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (21903256231/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5701049/16777216) := rpow_mid 7 (by norm_num) rp64 rp65 h1 h2
  have hx7 : (1195567/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1200593/524288) := imul_nn (1195567/524288) (1200593/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (585/256) (2513/524288) (by norm_num) hx7
  have hc7 : (-1646888159/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-3257525701/5000000000) := cos_encl2 _ (585/256) (isub (-1646888159/2500000000) (-3257525701/5000000000) (imul_py (-51182341/78125000) (-655126439/1000000000) pt95.1 hd7.1 (by norm_num)) (imul_px (-9053247/2500000000) (9053247/2500000000) pt95.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (1504727773/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (3793264493/5000000000) := sin_encl2 _ (585/256) (iadd (1504727773/2000000000) (3793264493/5000000000) (imul_nn (7555040531/10000000000) (188878183/250000000) pt95.2 hd7.1 (by norm_num)) (imul_nx (-15700833/5000000000) (15700833/5000000000) pt95.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-2238509677/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-272558697/1250000000) := imul_px (-2238509677/10000000000) (-272558697/1250000000) hp7 hc7 (by norm_num)
  have hi7 : (2518025513/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (161123177/625000000) := imul_nn (2518025513/10000000000) (161123177/625000000) hp7 hs7 (by norm_num)
  have hS7 : (10408076541/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (5340867121/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (24155646911/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (24481227063/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2647021/8388608) := rpow_mid 8 (by norm_num) rp67 rp68 h1 h2
  have hx8 : (2555217/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2565807/1048576) := imul_nn (2555217/1048576) (2565807/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (5001/2048) (5295/1048576) (by norm_num) hx8
  have hc8 : (-768288571/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-476109331/625000000) := cos_encl2 _ (5001/2048) (isub (-768288571/1000000000) (-476109331/625000000) (imul_py (-3825183137/5000000000) (-1912567183/2500000000) pt96.1 hd8.1 (by norm_num)) (imul_px (-8129859/2500000000) (8129859/2500000000) pt96.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (6401153487/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (6478499789/10000000000) := sin_encl2 _ (5001/2048) (iadd (6401153487/10000000000) (6478499789/10000000000) (imul_nn (402486599/625000000) (1609966923/2500000000) pt96.2 hd8.1 (by norm_num)) (imul_nx (-38632097/10000000000) (38632097/10000000000) pt96.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-242433069/1000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1182519687/5000000000) := imul_px (-242433069/1000000000) (-1182519687/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (99366489/500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2044287323/10000000000) := imul_nn (99366489/500000000) (2044287323/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (7983745851/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (2079173717/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (26142976691/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (13262757193/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (619903/2097152) := rpow_mid 9 (by norm_num) rp70 rp71 h1 h2
  have hx9 : (2699949/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2710867/1048576) := imul_nn (2699949/1048576) (2710867/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (1321/512) (5459/1048576) (by norm_num) hx9
  have hc9 : (-8492217331/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8436660819/10000000000) := cos_encl2 _ (1321/512) (isub (-8492217331/10000000000) (-8436660819/10000000000) (imul_py (-846449643/1000000000) (-211609543/250000000) pt97.1 hd9.1 (by norm_num)) (imul_px (-27720901/10000000000) (27720901/10000000000) pt97.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (5280548559/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (671094361/1250000000) := sin_encl2 _ (1321/512) (iadd (5280548559/10000000000) (671094361/1250000000) (imul_nn (5324615643/10000000000) (1331171951/2500000000) pt97.2 hd9.1 (by norm_num)) (imul_nx (-11016771/2500000000) (11016771/2500000000) pt97.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2510238171/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2451370307/10000000000) := imul_px (-2510238171/10000000000) (-2451370307/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (1534325039/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1586965209/10000000000) := imul_nn (1534325039/10000000000) (1586965209/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (34209423/62500000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (5865324561/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (2767730173/1000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (5622495919/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4677703/16777216) := rpow_mid 10 (by norm_num) rp73 rp74 h1 h2
  have hx10 : (2829153/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2840735/1048576) := imul_nn (2829153/1048576) (2840735/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5537/2048) (5791/1048576) (by norm_num) hx10
  have hc10 : (-9079527273/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-1129068029/1250000000) := cos_encl2 _ (5537/2048) (isub (-9079527273/10000000000) (-1129068029/1250000000) (imul_py (-9056104807/10000000000) (-4527983349/5000000000) pt98.1 hd10.1 (by norm_num)) (imul_px (-11711233/5000000000) (11711233/5000000000) pt98.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (4191025223/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (429111871/1000000000) := sin_encl2 _ (5537/2048) (iadd (4191025223/10000000000) (429111871/1000000000) (imul_nn (4241039627/10000000000) (2120552153/5000000000) pt98.2 hd10.1 (by norm_num)) (imul_nx (-12503601/2500000000) (12503601/2500000000) pt98.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-506297731/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-494697631/2000000000) := imul_px (-506297731/2000000000) (-494697631/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (1147677883/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1196418933/10000000000) := imul_nn (1147677883/10000000000) (1196418933/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (117680761/400000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1695918203/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (28824979613/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (915903079/312500000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (1109207/4194304) := rpow_mid 11 (by norm_num) rp76 rp77 h1 h2
  have hx11 : (184129/65536) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (184895/65536) := imul_nn (184129/65536) (184895/65536) hT hL11 (by norm_num)
  have hd11 := dtrig _ (2883/1024) (383/65536) (by norm_num) hx11
  have hc11 : (-37076221/39062500) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1890780093/2000000000) := cos_encl2 _ (2883/1024) (isub (-37076221/39062500) (-1890780093/2000000000) (imul_py (-2368196851/2500000000) (-9472625637/10000000000) pt99.1 hd11.1 (by norm_num)) (imul_px (-4681293/2500000000) (4681293/2500000000) pt99.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (629738353/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (26075733/80000000) := sin_encl2 _ (2883/1024) (iadd (629738353/2000000000) (26075733/80000000) (imul_nn (801012959/2500000000) (1602053277/5000000000) pt99.2 hd11.1 (by norm_num)) (imul_nx (-55360071/10000000000) (55360071/10000000000) pt99.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-627520811/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-153358357/625000000) := imul_px (-627520811/2500000000) (-153358357/625000000) hp11 hc11 (by norm_num)
  have hi11 : (817234237/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (430992031/5000000000) := imul_nn (817234237/10000000000) (430992031/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (431935781/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (469051347/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (592844277/200000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3017088259/1000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2113887/8388608) := rpow_mid 12 (by norm_num) rp79 rp80 h1 h2
  have hx12 : (3053453/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (3065971/1048576) := imul_nn (3053453/1048576) (3065971/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (747/256) (6259/1048576) (by norm_num) hx12
  have hc12 : (-4882119621/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9737591043/10000000000) := cos_encl2 _ (747/256) (isub (-4882119621/5000000000) (-9737591043/10000000000) (imul_py (-9751001999/10000000000) (-4875414143/5000000000) pt100.1 hd12.1 (by norm_num)) (imul_px (-13237243/10000000000) (13237243/10000000000) pt100.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (269925463/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1137925801/5000000000) := sin_encl2 _ (747/256) (iadd (269925463/1250000000) (1137925801/5000000000) (imul_nn (2217607899/10000000000) (2217647407/10000000000) pt100.2 hd12.1 (by norm_num)) (imul_nx (-11640839/2000000000) (11640839/2000000000) pt100.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2460539151/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2406643923/10000000000) := imul_px (-2460539151/10000000000) (-2406643923/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (533696247/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (573503151/10000000000) := imul_nn (533696247/10000000000) (573503151/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-202860337/1000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-1468541229/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (30175910097/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (30744385741/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have e1 := imul_nx (642486787/10000000000) (903362439/10000000000) hM hS12 (by norm_num)
  have e2 := imul_nn (8840598661/2500000000) (36172691349/10000000000) hT hI12 (by norm_num)
  have e3 := icmul (-7381617453/2500000000) (-7219931769/2500000000) (((12:ℕ)):ℝ) (by positivity) hr12 (by norm_num)
  have hPR : (6478411619/10000000000) ≤ PRe 12 σ t ∧ PRe 12 σ t ≤ (1024540839/1250000000) := iadd (6478411619/10000000000) (1024540839/1250000000) (iadd (36004881431/10000000000) (9269013447/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-2386778653/10000000000) (-26889793/156250000) hT hS12 (by norm_num)
  have f2 := imul_py (-3422714819/2500000000) (-13201960667/10000000000) hM hI12 (by norm_num)
  have f3 := icmul (1601088741/2500000000) (1720509453/2500000000) (((12:ℕ)):ℝ) (by positivity) hi12 (by norm_num)
  have hPI : (1966572101/5000000000) ≤ PIm 12 σ t ∧ PIm 12 σ t ≤ (139138939/250000000) := isub (1966572101/5000000000) (139138939/250000000) (isub (5407591007/5000000000) (2992478131/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6478411619/10000000000)^2 ≤ PRe 12 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1966572101/5000000000)^2 ≤ PIm 12 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 12 σ t (71/128) (9/16) (753/640) (2113887/8388608) (6478411619/10000000000) (1966572101/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp12.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx6 (σ t : ℝ) (h1 : (71/128) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (753/640) ≤ t) (h4 : t ≤ (189/160)) : ZC σ t := by
  refine ⟨12, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (753/640) ≤ t ∧ t ≤ (189/160) := ⟨h3, h4⟩
  have hM : (-57/128) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11422007/16777216) := rpow_mid 2 (by norm_num) rp49 rp50 h1 h2
  have hx2 : (427573/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (429515/524288) := imul_nn (427573/524288) (429515/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (837/1024) (971/524288) (by norm_num) hx2
  have hc2 : (6827804443/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (6854832111/10000000000) := cos_encl2 _ (837/1024) (isub (6827804443/10000000000) (6854832111/10000000000) (imul_nn (684131241/1000000000) (427582759/625000000) pt105.1 hd2.1 (by norm_num)) (imul_px (-13507967/10000000000) (13507967/10000000000) pt105.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (7280895383/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1461249729/2000000000) := sin_encl2 _ (837/1024) (iadd (7280895383/10000000000) (1461249729/2000000000) (imul_nn (7293565759/10000000000) (7293578269/10000000000) pt105.2 hd2.1 (by norm_num)) (imul_px (-1583797/1250000000) (1583797/1250000000) pt105.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4623294833/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4666801713/10000000000) := imul_nn (4623294833/10000000000) (4666801713/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (2465047607/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4974128197/10000000000) := imul_nn (2465047607/5000000000) (4974128197/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (14623294833/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14666801713/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2465047607/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4974128197/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (1140189/2097152) := rpow_mid 3 (by norm_num) rp52 rp53 h1 h2
  have hx3 : (1354873/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1360775/1048576) := imul_nn (1354873/1048576) (1360775/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (663/512) (2951/1048576) (by norm_num) hx3
  have hc3 : (539358943/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2750963047/10000000000) := cos_encl2 _ (663/512) (isub (539358943/2000000000) (2750963047/10000000000) (imul_nn (2723873487/10000000000) (108955371/400000000) pt106.1 hd3.1 (by norm_num)) (imul_px (-6769693/2500000000) (6769693/2500000000) pt106.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (2403542459/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9629539559/10000000000) := sin_encl2 _ (663/512) (iadd (2403542459/2500000000) (9629539559/10000000000) (imul_nn (1924367129/2000000000) (7697499/8000000) pt106.2 hd3.1 (by norm_num)) (imul_px (-7665809/10000000000) (7665809/10000000000) pt106.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1453674193/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1495655921/10000000000) := imul_nn (1453674193/10000000000) (1495655921/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (5182400611/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5235431233/10000000000) := imul_nn (5182400611/10000000000) (5235431233/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (8038484513/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8081228817/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (404499833/400000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1020955943/1000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7776155/16777216) := rpow_mid 4 (by norm_num) rp55 rp56 h1 h2
  have hx4 : (1710221/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1717107/1048576) := imul_nn (1710221/1048576) (1717107/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3347/2048) (3443/1048576) (by norm_num) hx4
  have hc4 : (-333576381/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-601611601/10000000000) := cos_encl2 _ (3347/2048) (isub (-333576381/5000000000) (-601611601/10000000000) (imul_py (-158595973/2500000000) (-634380471/10000000000) pt107.1 hd4.1 (by norm_num)) (imul_px (-3276887/1000000000) (3276887/1000000000) pt107.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9977720769/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9981940569/10000000000) := sin_encl2 _ (3347/2048) (iadd (9977720769/10000000000) (9981940569/10000000000) (imul_nn (9979803769/10000000000) (9979857569/10000000000) pt107.2 hd4.1 (by norm_num)) (imul_nx (-2083/10000000) (2083/10000000) pt107.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-309221941/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-275840047/10000000000) := imul_px (-309221941/10000000000) (-275840047/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1143700921/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (462657911/1000000000) := imul_nn (1143700921/2500000000) (462657911/1000000000) hp4 hs4 (by norm_num)
  have hS4 : (3153549417/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (15886617587/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14687299509/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (741806927/500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6870845/16777216) := rpow_mid 5 (by norm_num) rp58 rp59 h1 h2
  have hx5 : (496397/262144) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (498419/262144) := imul_nn (496397/262144) (498419/262144) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1943/1024) (1011/262144) (by norm_num) hx5
  have hc5 : (-324538523/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-3172307151/10000000000) := cos_encl2 _ (1943/1024) (isub (-324538523/1000000000) (-3172307151/10000000000) (imul_py (-3208858123/10000000000) (-1604417129/5000000000) pt108.1 hd5.1 (by norm_num)) (imul_px (-36527107/10000000000) (36527107/10000000000) pt108.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (472936649/500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4741777181/5000000000) := sin_encl2 _ (1943/1024) (iadd (472936649/500000000) (4741777181/5000000000) (imul_nn (2367777113/2500000000) (947117889/1000000000) pt108.2 hd5.1 (by norm_num)) (imul_nx (-773467/625000000) (773467/625000000) pt108.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-1329096489/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-256586861/2000000000) := imul_px (-1329096489/10000000000) (-256586861/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (3825270519/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1941920283/5000000000) := imul_nn (3825270519/10000000000) (1941920283/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (3609662649/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (7301841641/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (4628142507/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9359989553/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6209967/16777216) := rpow_mid 6 (by norm_num) rp61 rp62 h1 h2
  have hx6 : (34539/16384) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (34677/16384) := imul_nn (34539/16384) (34677/16384) hT hL6 (by norm_num)
  have hd6 := dtrig _ (2163/1024) (69/16384) (by norm_num) hx6
  have hc6 : (-1297595117/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-511815663/1000000000) := cos_encl2 _ (2163/1024) (isub (-1297595117/2500000000) (-511815663/1000000000) (imul_py (-1288572851/2500000000) (-2577122847/5000000000) pt109.1 hd6.1 (by norm_num)) (imul_px (-4511133/1250000000) (4511133/1250000000) pt109.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (2136884781/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (8591028951/10000000000) := sin_encl2 _ (2163/1024) (iadd (2136884781/2500000000) (8591028951/10000000000) (imul_nn (214231151/250000000) (1713864407/2000000000) pt109.2 hd6.1 (by norm_num)) (imul_nx (-5426729/2500000000) (5426729/2500000000) pt109.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-48029559/250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-373622759/2000000000) := imul_px (-48029559/250000000) (-373622759/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (779957361/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1589954087/5000000000) := imul_nn (779957361/2500000000) (1589954087/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (3129367059/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (12735569487/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (1352024967/625000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (273748591/125000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5701049/16777216) := rpow_mid 7 (by norm_num) rp64 rp65 h1 h2
  have hx7 : (300061/131072) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (301283/131072) := imul_nn (300061/131072) (301283/131072) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2349/1024) (611/131072) (by norm_num) hx7
  have hc7 : (-6652437153/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-822808429/1250000000) := cos_encl2 _ (2349/1024) (isub (-6652437153/10000000000) (-822808429/1250000000) (imul_py (-6617488243/10000000000) (-3308708171/5000000000) pt110.1 hd7.1 (by norm_num)) (imul_px (-3494891/1000000000) (3494891/1000000000) pt110.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (7466326843/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (7528103941/10000000000) := sin_encl2 _ (2349/1024) (iadd (7466326843/10000000000) (7528103941/10000000000) (imul_nn (3748587331/5000000000) (3748628061/5000000000) pt110.2 hd7.1 (by norm_num)) (imul_nx (-30847819/10000000000) (30847819/10000000000) pt110.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-113027901/500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-2203032499/10000000000) := imul_px (-113027901/500000000) (-2203032499/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2498844219/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (639529369/2500000000) := imul_nn (2498844219/10000000000) (639529369/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (1282113777/1250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2633134247/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (24131243691/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (6114501189/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2647021/8388608) := rpow_mid 8 (by norm_num) rp67 rp68 h1 h2
  have hx8 : (1282719/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1288033/524288) := imul_nn (1282719/524288) (1288033/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (5021/2048) (2657/524288) (by norm_num) hx8
  have hc8 : (-7745145767/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7680534811/10000000000) := cos_encl2 _ (5021/2048) (isub (-7745145767/10000000000) (-7680534811/10000000000) (imul_py (-1928222453/2500000000) (-3856395383/5000000000) pt111.1 hd8.1 (by norm_num)) (imul_px (-6451191/2000000000) (6451191/2000000000) pt111.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (6325681883/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (800492347/1250000000) := sin_encl2 _ (5021/2048) (iadd (6325681883/10000000000) (800492347/1250000000) (imul_nn (3182384731/5000000000) (6364851197/10000000000) pt111.2 hd8.1 (by norm_num)) (imul_nx (-39087579/10000000000) (39087579/10000000000) pt111.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2443976819/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2384532037/10000000000) := imul_px (-2443976819/10000000000) (-2384532037/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (98194927/500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2020759633/10000000000) := imul_nn (98194927/500000000) (2020759633/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (7812933397/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (8148004951/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (26095142231/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (26478764389/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (619903/2097152) := rpow_mid 9 (by norm_num) rp70 rp71 h1 h2
  have hx9 : (2710749/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2721571/1048576) := imul_nn (2710749/1048576) (2721571/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5305/2048) (5411/1048576) (by norm_num) hx9
  have hc9 : (-854567717/1000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8491508081/10000000000) := cos_encl2 _ (5305/2048) (isub (-854567717/1000000000) (-8491508081/10000000000) (imul_py (-8518649337/10000000000) (-4259267957/5000000000) pt112.1 hd9.1 (by norm_num)) (imul_px (-27027833/10000000000) (27027833/10000000000) pt112.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (5193586453/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (1056314861/2000000000) := sin_encl2 _ (5305/2048) (iadd (5193586453/10000000000) (1056314861/2000000000) (imul_nn (523754551/1000000000) (327350953/625000000) pt112.2 hd9.1 (by norm_num)) (imul_nx (-43959057/10000000000) (43959057/10000000000) pt112.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-1263020257/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2467306819/10000000000) := imul_px (-1263020257/5000000000) (-2467306819/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (47158037/312500000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (780597629/5000000000) := imul_nn (47158037/312500000) (780597629/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (5286892883/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1420174533/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (5520839883/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (28039959647/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4677703/16777216) := rpow_mid 10 (by norm_num) rp73 rp74 h1 h2
  have hx10 : (710091/262144) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (713013/262144) := imul_nn (710091/262144) (713013/262144) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5559/2048) (1461/262144) (by norm_num) hx10
  have hc10 : (-4562116729/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-2269476379/2500000000) := cos_encl2 _ (5559/2048) (isub (-4562116729/5000000000) (-2269476379/2500000000) (imul_py (-9101140161/10000000000) (-9100998813/10000000000) pt113.1 hd10.1 (by norm_num)) (imul_px (-23093297/10000000000) (23093297/10000000000) pt113.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (1023197903/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (26214389/62500000) := sin_encl2 _ (5559/2048) (iadd (1023197903/2500000000) (26214389/62500000) (imul_nn (4143514749/10000000000) (4143579103/10000000000) pt113.2 hd10.1 (by norm_num)) (imul_nx (-50723137/10000000000) (50723137/10000000000) pt113.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2543953313/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2485909971/10000000000) := imul_px (-2543953313/10000000000) (-2485909971/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (224155483/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (58471263/500000000) := imul_nn (224155483/2000000000) (58471263/500000000) hp10 hs10 (by norm_num)
  have hS10 : (274293957/1000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3194788161/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (2872497683/1000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (29209384907/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (1109207/4194304) := rpow_mid 11 (by norm_num) rp76 rp77 h1 h2
  have hx11 : (1478915/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1485053/524288) := imul_nn (1478915/524288) (1485053/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5789/2048) (3069/524288) (by norm_num) hx11
  have hc11 : (-9526304727/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-296558693/312500000) := cos_encl2 _ (5789/2048) (isub (-9526304727/10000000000) (-296558693/312500000) (imul_py (-4754086451/5000000000) (-9508010001/10000000000) pt114.1 hd11.1 (by norm_num)) (imul_px (-725273/400000000) (725273/400000000) pt114.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (1520906139/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1576590219/5000000000) := sin_encl2 _ (5789/2048) (iadd (1520906139/5000000000) (1576590219/5000000000) (imul_nn (3097469823/10000000000) (3097522893/10000000000) pt114.2 hd11.1 (by norm_num)) (imul_nx (-11131509/2000000000) (11131509/2000000000) pt114.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-1259642111/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2463071627/10000000000) := imul_px (-1259642111/5000000000) (-2463071627/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (789493961/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (833876089/10000000000) := imul_nn (789493961/10000000000) (833876089/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (55913837/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (365858267/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (29514470791/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (7510815249/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2113887/8388608) := rpow_mid 12 (by norm_num) rp79 rp80 h1 h2
  have hx12 : (3065667/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (3078333/1048576) := imul_nn (3065667/1048576) (3078333/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (375/128) (6333/1048576) (by norm_num) hx12
  have hc12 : (-4894511309/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1952687783/2000000000) := cos_encl2 _ (375/128) (isub (-4894511309/5000000000) (-1952687783/2000000000) (imul_py (-122203999/125000000) (-9776141613/10000000000) pt115.1 hd12.1 (by norm_num)) (imul_px (-6351349/5000000000) (6351349/5000000000) pt115.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (2044144583/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (270284181/1250000000) := sin_encl2 _ (375/128) (iadd (2044144583/10000000000) (270284181/1250000000) (imul_nn (420637967/2000000000) (525807049/2500000000) pt115.2 hd12.1 (by norm_num)) (imul_nx (-14761313/2500000000) (14761313/2500000000) pt115.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2466784437/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-120651611/500000000) := imul_px (-2466784437/10000000000) (-120651611/500000000) hp12 hc12 (by norm_num)
  have hi12 : (63151247/1250000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (136220507/2500000000) := imul_nn (63151247/1250000000) (136220507/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (-2243129089/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-840657843/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (30019680767/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1911758939/625000000) := SI_step 11 hI11 hi12 (by norm_num)
  have e1 := imul_nx (183893903/2500000000) (998893423/10000000000) hM hS12 (by norm_num)
  have e2 := imul_nn (8830007663/2500000000) (9033060987/2500000000) hT hI12 (by norm_num)
  have e3 := icmul (-7400353311/2500000000) (-361954833/125000000) (((12:ℕ)):ℝ) (by positivity) hr12 (by norm_num)
  have hPR : (322709651/500000000) ≤ PRe 12 σ t ∧ PRe 12 σ t ≤ (8174750731/10000000000) := iadd (322709651/500000000) (8174750731/10000000000) (iadd (4506950783/1250000000) (37131137371/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-2649696237/10000000000) (-989086493/5000000000) hT hS12 (by norm_num)
  have f2 := imul_py (-13621282441/10000000000) (-2626722067/2000000000) hM hI12 (by norm_num)
  have f3 := icmul (189453741/312500000) (408661521/625000000) (((12:ℕ)):ℝ) (by positivity) hi12 (by norm_num)
  have hPI : (1972664881/5000000000) ≤ PIm 12 σ t ∧ PIm 12 σ t ≤ (5580589743/10000000000) := isub (1972664881/5000000000) (5580589743/10000000000) (isub (5241957049/5000000000) (2328621891/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (322709651/500000000)^2 ≤ PRe 12 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1972664881/5000000000)^2 ≤ PIm 12 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 12 σ t (71/128) (9/16) (189/160) (2113887/8388608) (322709651/500000000) (1972664881/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp12.2 hdR hdI (by norm_num)

theorem cover (σ t : ℝ) (h1 : (35/64) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (93/80) ≤ t) (h4 : t ≤ (189/160)) : ZC σ t := by
  rcases le_total t (75/64) with g1 | g1
  · 
    rcases le_total σ (71/128) with g2 | g2
    · 
      rcases le_total t (747/640) with g3 | g3
      · 
        exact bx0 σ t h1 g2 h3 g3
      · 
        exact bx1 σ t h1 g2 g3 g1
    · 
      exact bx2 σ t g2 h2 h3 g1
  · 
    rcases le_total σ (71/128) with g4 | g4
    · 
      rcases le_total t (753/640) with g5 | g5
      · 
        exact bx3 σ t h1 g4 g1 g5
      · 
        exact bx4 σ t h1 g4 g5 h4
    · 
      rcases le_total t (753/640) with g6 | g6
      · 
        exact bx5 σ t g4 h2 g1 g6
      · 
        exact bx6 σ t g4 h2 g6 h4

theorem zeta_ne_zero_rect (s : ℂ) : (35/64) ≤ s.re → s.re ≤ (9/16) → (93/80) ≤ |s.im| → |s.im| ≤ (189/160) → riemannZeta s ≠ 0 := by
  intro h1 h2 h0 h3
  exact zeta_of_ZC s (by linarith) (by linarith) (cover s.re |s.im| h1 h2 h0 h3)

end RB_T120_c83
end EM

#print axioms EM.RB_T120_c83.zeta_ne_zero_rect
