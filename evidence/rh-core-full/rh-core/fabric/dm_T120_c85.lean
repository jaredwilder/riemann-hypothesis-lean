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

namespace RB_T120_c85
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

theorem pt0 : ((6819926909/10000000000) ≤ Real.cos (105/128) ∧ Real.cos (105/128) ≤ (681992691/1000000000)) ∧ ((7313589881/10000000000) ≤ Real.sin (105/128) ∧ Real.sin (105/128) ≤ (3656794941/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (5711001/8388608) ≤ (((2:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (71/128) 71 128 (5711001/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (11484027/16777216) :=
  rpow_hi 2 (by norm_num) (35/64) 70 128 (11484027/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((2672165247/10000000000) ≤ Real.cos (2663/2048) ∧ Real.cos (2663/2048) ≤ (20876291/78125000)) ∧ ((1204545641/1250000000) ≤ Real.sin (2663/2048) ∧ Real.sin (2663/2048) ≤ (9636365129/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (9121507/16777216) ≤ (((3:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (71/128) 71 128 (9121507/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4600069/8388608) :=
  rpow_hi 3 (by norm_num) (35/64) 70 128 (4600069/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((-697719391/10000000000) ≤ Real.cos (105/64) ∧ Real.cos (105/64) ≤ (-69771939/1000000000)) ∧ ((4987814843/5000000000) ≤ Real.sin (105/64) ∧ Real.sin (105/64) ≤ (9975629687/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (3888075/8388608) ≤ (((4:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (71/128) 71 128 (3888075/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (7860831/16777216) :=
  rpow_hi 4 (by norm_num) (35/64) 70 128 (7860831/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-3278140421/10000000000) ≤ Real.cos (3901/2048) ∧ Real.cos (3901/2048) ≤ (-163907021/500000000)) ∧ ((2361855671/2500000000) ≤ Real.sin (3901/2048) ∧ Real.sin (3901/2048) ≤ (1889484537/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (858855/2097152) ≤ (((5:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (71/128) 71 128 (858855/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (3478891/8388608) :=
  rpow_hi 5 (by norm_num) (35/64) 70 128 (3478891/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((-5225245083/10000000000) ≤ Real.cos (4343/2048) ∧ Real.cos (4343/2048) ≤ (-2612622541/5000000000)) ∧ ((1705248531/2000000000) ≤ Real.sin (4343/2048) ∧ Real.sin (4343/2048) ≤ (266445083/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (3104981/8388608) ≤ (((6:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (71/128) 71 128 (3104981/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (3148753/8388608) :=
  rpow_hi 6 (by norm_num) (35/64) 70 128 (3148753/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-6686757089/10000000000) ≤ Real.cos (4717/2048) ∧ Real.cos (4717/2048) ≤ (-208961159/312500000)) ∧ ((148710833/200000000) ≤ Real.sin (4717/2048) ∧ Real.sin (4717/2048) ≤ (7435541651/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (1425261/4194304) ≤ (((7:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (71/128) 71 128 (1425261/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (5788381/16777216) :=
  rpow_hi 7 (by norm_num) (35/64) 70 128 (5788381/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-3887338899/5000000000) ≤ Real.cos (5041/2048) ∧ Real.cos (5041/2048) ≤ (-7774677797/10000000000)) ∧ ((3144613853/5000000000) ≤ Real.sin (5041/2048) ∧ Real.sin (5041/2048) ≤ (6289227707/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (5294037/16777216) ≤ (((8:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (71/128) 71 128 (5294037/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (5380749/16777216) :=
  rpow_hi 8 (by norm_num) (35/64) 70 128 (5380749/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((-8571906579/10000000000) ≤ Real.cos (2663/1024) ∧ Real.cos (2663/1024) ≤ (-4285953289/5000000000)) ∧ ((5149992001/10000000000) ≤ Real.sin (2663/1024) ∧ Real.sin (2663/1024) ≤ (2574996001/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (4959219/16777216) ≤ (((9:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (71/128) 71 128 (4959219/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (157659/524288) :=
  rpow_hi 9 (by norm_num) (35/64) 70 128 (157659/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((-4572562651/5000000000) ≤ Real.cos (5581/2048) ∧ Real.cos (5581/2048) ≤ (-9145125301/10000000000)) ∧ ((4045575757/10000000000) ≤ Real.sin (5581/2048) ∧ Real.sin (5581/2048) ≤ (2022787879/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (2338849/8388608) ≤ (((10:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (71/128) 71 128 (2338849/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4762611/16777216) :=
  rpow_hi 10 (by norm_num) (35/64) 70 128 (4762611/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-954235921/1000000000) ≤ Real.cos (1453/512) ∧ Real.cos (1453/512) ≤ (-9542359209/10000000000)) ∧ ((598109713/2000000000) ≤ Real.sin (1453/512) ∧ Real.sin (1453/512) ≤ (1495274283/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (4436823/16777216) ≤ (((11:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (71/128) 71 128 (4436823/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4520729/16777216) :=
  rpow_hi 11 (by norm_num) (35/64) 70 128 (4520729/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-9799323157/10000000000) ≤ Real.cos (6023/2048) ∧ Real.cos (6023/2048) ≤ (-2449830789/2500000000)) ∧ ((398661043/2000000000) ≤ Real.sin (6023/2048) ∧ Real.sin (6023/2048) ≤ (15572697/78125000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (4227769/16777216) ≤ (((12:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (71/128) 71 128 (4227769/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4310651/16777216) :=
  rpow_hi 12 (by norm_num) (35/64) 70 128 (4310651/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-4971963729/5000000000) ≤ Real.cos (6217/2048) ∧ Real.cos (6217/2048) ≤ (-9943927457/10000000000)) ∧ ((1057500221/10000000000) ≤ Real.sin (6217/2048) ∧ Real.sin (6217/2048) ≤ (528750111/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (505521/2097152) ≤ (((13:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (71/128) 71 128 (505521/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (2063015/8388608) :=
  rpow_hi 13 (by norm_num) (35/64) 70 128 (2063015/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((-9998369679/10000000000) ≤ Real.cos (6397/2048) ∧ Real.cos (6397/2048) ≤ (-4999184839/5000000000)) ∧ ((4514129/250000000) ≤ Real.sin (6397/2048) ∧ Real.sin (6397/2048) ≤ (180565161/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (242581/1048576) ≤ (((14:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (71/128) 71 128 (242581/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1981077/8388608) :=
  rpow_hi 14 (by norm_num) (35/64) 70 128 (1981077/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((-9979854743/10000000000) ≤ Real.cos (1641/512) ∧ Real.cos (1641/512) ≤ (-4989927371/5000000000)) ∧ ((-634428347/10000000000) ≤ Real.sin (1641/512) ∧ Real.sin (1641/512) ≤ (-317214173/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (3735567/16777216) ≤ (((15:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (71/128) 71 128 (3735567/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1907723/8388608) :=
  rpow_hi 15 (by norm_num) (35/64) 70 128 (1907723/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((6794889499/10000000000) ≤ Real.cos (1687/2048) ∧ Real.cos (1687/2048) ≤ (13589779/20000000)) ∧ ((1834214353/2500000000) ≤ Real.sin (1687/2048) ∧ Real.sin (1687/2048) ≤ (7336857413/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt43 : ((2620369131/10000000000) ≤ Real.cos (1337/1024) ∧ Real.cos (1337/1024) ≤ (655092283/2500000000)) ∧ ((9650578511/10000000000) ≤ Real.sin (1337/1024) ∧ Real.sin (1337/1024) ≤ (603161157/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt44 : ((-765895339/10000000000) ≤ Real.cos (1687/1024) ∧ Real.cos (1687/1024) ≤ (-382947669/5000000000)) ∧ ((4985313539/5000000000) ≤ Real.sin (1687/1024) ∧ Real.sin (1687/1024) ≤ (9970627079/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt45 : ((-167592381/500000000) ≤ Real.cos (3917/2048) ∧ Real.cos (3917/2048) ≤ (-3351847619/10000000000)) ∧ ((4710762081/5000000000) ≤ Real.sin (3917/2048) ∧ Real.sin (3917/2048) ≤ (9421524163/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt46 : ((-5295838729/10000000000) ≤ Real.cos (545/256) ∧ Real.cos (545/256) ≤ (-661979841/1250000000)) ∧ ((8482575797/10000000000) ≤ Real.sin (545/256) ∧ Real.sin (545/256) ≤ (4241287899/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt47 : ((-422215651/625000000) ≤ Real.cos (37/16) ∧ Real.cos (37/16) ≤ (-1351090083/2000000000)) ∧ ((7373187213/10000000000) ≤ Real.sin (37/16) ∧ Real.sin (37/16) ≤ (3686593607/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt48 : ((-7835724339/10000000000) ≤ Real.cos (5061/2048) ∧ Real.cos (5061/2048) ≤ (-3917862169/5000000000)) ∧ ((6213004433/10000000000) ≤ Real.sin (5061/2048) ∧ Real.sin (5061/2048) ≤ (3106502217/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt49 : ((-2156065639/2500000000) ≤ Real.cos (5347/2048) ∧ Real.cos (5347/2048) ≤ (-1724852511/2000000000)) ∧ ((202473091/400000000) ≤ Real.sin (5347/2048) ∧ Real.sin (5347/2048) ≤ (1265456819/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt50 : ((-4594990679/5000000000) ≤ Real.cos (1401/512) ∧ Real.cos (1401/512) ≤ (-9189981357/10000000000)) ∧ ((1971309377/5000000000) ≤ Real.sin (1401/512) ∧ Real.sin (1401/512) ≤ (788523751/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt51 : ((-2394187171/2500000000) ≤ Real.cos (1459/512) ∧ Real.cos (1459/512) ≤ (-9576748683/10000000000)) ∧ ((143926063/500000000) ≤ Real.sin (1459/512) ∧ Real.sin (1459/512) ≤ (2878521261/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt52 : ((-9822008809/10000000000) ≤ Real.cos (6047/2048) ∧ Real.cos (6047/2048) ≤ (-1227751101/1250000000)) ∧ ((939167579/5000000000) ≤ Real.sin (6047/2048) ∧ Real.sin (6047/2048) ≤ (1878335159/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt53 : ((-1991219041/2000000000) ≤ Real.cos (3121/1024) ∧ Real.cos (3121/1024) ≤ (-2489023801/2500000000)) ∧ ((468019307/5000000000) ≤ Real.sin (3121/1024) ∧ Real.sin (3121/1024) ≤ (187207723/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt54 : ((-9999828861/10000000000) ≤ Real.cos (3211/1024) ∧ Real.cos (3211/1024) ≤ (-499991443/500000000)) ∧ ((58504327/10000000000) ≤ Real.sin (3211/1024) ∧ Real.sin (3211/1024) ≤ (7313041/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt55 : ((-1246374559/1250000000) ≤ Real.cos (3295/1024) ∧ Real.cos (3295/1024) ≤ (-9970996471/10000000000)) ∧ ((-761071193/10000000000) ≤ Real.sin (3295/1024) ∧ Real.sin (3295/1024) ≤ (-95133899/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt56 : ((-2470856359/2500000000) ≤ Real.cos (6747/2048) ∧ Real.cos (6747/2048) ≤ (-1976685087/2000000000)) ∧ ((-380616413/2500000000) ≤ Real.sin (6747/2048) ∧ Real.sin (6747/2048) ≤ (-1522465651/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp57 : (3604203/16777216) ≤ (((16:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (71/128) 71 128 (3604203/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp58 : (((16:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1841565/8388608) :=
  rpow_hi 16 (by norm_num) (35/64) 70 128 (1841565/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt59 : ((-4873851631/5000000000) ≤ Real.cos (6895/2048) ∧ Real.cos (6895/2048) ≤ (-9747703261/10000000000)) ∧ ((-174383/781250) ≤ Real.sin (6895/2048) ∧ Real.sin (6895/2048) ≤ (-2232102399/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp60 : (3485017/16777216) ≤ (((17:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (71/128) 71 128 (3485017/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp61 : (((17:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1781511/8388608) :=
  rpow_hi 17 (by norm_num) (35/64) 70 128 (1781511/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (9/16) 72 128 (2840079/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp63 : (((2:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (11422007/16777216) :=
  rpow_hi 2 (by norm_num) (71/128) 71 128 (11422007/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp64 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (9/16) 72 128 (9043553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((3:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (1140189/2097152) :=
  rpow_hi 3 (by norm_num) (71/128) 71 128 (1140189/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp66 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (9/16) 72 128 (7692385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp67 : (((4:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (7776155/16777216) :=
  rpow_hi 4 (by norm_num) (71/128) 71 128 (7776155/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (9/16) 72 128 (1696247/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp69 : (((5:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (6870845/16777216) :=
  rpow_hi 5 (by norm_num) (71/128) 71 128 (6870845/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp70 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (9/16) 72 128 (765455/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (((6:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (6209967/16777216) :=
  rpow_hi 6 (by norm_num) (71/128) 71 128 (6209967/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp72 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (9/16) 72 128 (2807515/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp73 : (((7:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (5701049/16777216) :=
  rpow_hi 7 (by norm_num) (71/128) 71 128 (5701049/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 8 (by norm_num) (9/16) 72 128 (5208727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp75 : (((8:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (2647021/8388608) :=
  rpow_hi 8 (by norm_num) (71/128) 71 128 (2647021/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp76 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 9 (by norm_num) (9/16) 72 128 (76169/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (((9:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (619903/2097152) :=
  rpow_hi 9 (by norm_num) (71/128) 71 128 (619903/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp78 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 10 (by norm_num) (9/16) 72 128 (4594303/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp79 : (((10:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (4677703/16777216) :=
  rpow_hi 10 (by norm_num) (71/128) 71 128 (4677703/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 11 (by norm_num) (9/16) 72 128 (272155/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp81 : (((11:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (1109207/4194304) :=
  rpow_hi 11 (by norm_num) (71/128) 71 128 (1109207/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp82 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 12 (by norm_num) (9/16) 72 128 (2073243/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (((12:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (2113887/8388608) :=
  rpow_hi 12 (by norm_num) (71/128) 71 128 (2113887/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp84 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 13 (by norm_num) (9/16) 72 128 (3963935/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp85 : (((13:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (4044173/16777216) :=
  rpow_hi 13 (by norm_num) (71/128) 71 128 (4044173/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt86 : ((677336567/1000000000) ≤ Real.cos (1693/2048) ∧ Real.cos (1693/2048) ≤ (6773365671/10000000000)) ∧ ((2298979/3125000) ≤ Real.sin (1693/2048) ∧ Real.sin (1693/2048) ≤ (7356732801/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt87 : ((643304029/2500000000) ≤ Real.cos (671/512) ∧ Real.cos (671/512) ≤ (2573216117/10000000000)) ∧ ((2415814547/2500000000) ≤ Real.sin (671/512) ∧ Real.sin (671/512) ≤ (9663258189/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt88 : ((-414584799/5000000000) ≤ Real.cos (3387/2048) ∧ Real.cos (3387/2048) ≤ (-829169597/10000000000)) ∧ ((9965564599/10000000000) ≤ Real.sin (3387/2048) ∧ Real.sin (3387/2048) ≤ (49827823/50000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt89 : ((-855190601/2500000000) ≤ Real.cos (983/512) ∧ Real.cos (983/512) ≤ (-3420762403/10000000000)) ∧ ((2349180503/2500000000) ≤ Real.sin (983/512) ∧ Real.sin (983/512) ≤ (9396722013/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt90 : ((-2685093557/5000000000) ≤ Real.cos (2189/1024) ∧ Real.cos (2189/1024) ≤ (-5370187113/10000000000)) ∧ ((8435703311/10000000000) ≤ Real.sin (2189/1024) ∧ Real.sin (2189/1024) ≤ (527231457/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt91 : ((-1363998413/2000000000) ≤ Real.cos (2377/1024) ∧ Real.cos (2377/1024) ≤ (-13320297/19531250)) ∧ ((7313529123/10000000000) ≤ Real.sin (2377/1024) ∧ Real.sin (2377/1024) ≤ (1828382281/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt92 : ((-1578605297/2000000000) ≤ Real.cos (635/256) ∧ Real.cos (635/256) ≤ (-1973256621/2500000000)) ∧ ((1535010849/2500000000) ≤ Real.sin (635/256) ∧ Real.sin (635/256) ≤ (6140043397/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt93 : ((-1735142353/2000000000) ≤ Real.cos (671/256) ∧ Real.cos (671/256) ≤ (-2168927941/2500000000)) ∧ ((248656517/500000000) ≤ Real.sin (671/256) ∧ Real.sin (671/256) ≤ (4973130341/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt94 : ((-4615901331/5000000000) ≤ Real.cos (2813/1024) ∧ Real.cos (2813/1024) ≤ (-9231802661/10000000000)) ∧ ((3843672673/10000000000) ≤ Real.sin (2813/1024) ∧ Real.sin (2813/1024) ≤ (1921836337/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt95 : ((-2402117807/2500000000) ≤ Real.cos (5859/2048) ∧ Real.cos (5859/2048) ≤ (-9608471227/10000000000)) ∧ ((2770790621/10000000000) ≤ Real.sin (5859/2048) ∧ Real.sin (5859/2048) ≤ (1385395311/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt96 : ((-9843345629/10000000000) ≤ Real.cos (6071/2048) ∧ Real.cos (6071/2048) ≤ (-2460836407/2500000000)) ∧ ((1763107153/10000000000) ≤ Real.sin (6071/2048) ∧ Real.sin (6071/2048) ≤ (881553577/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt97 : ((-2491694849/2500000000) ≤ Real.cos (6267/2048) ∧ Real.cos (6267/2048) ≤ (-1993355879/2000000000)) ∧ ((101804691/1250000000) ≤ Real.sin (6267/2048) ∧ Real.sin (6267/2048) ≤ (814437529/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt98 : ((-4999882871/5000000000) ≤ Real.cos (403/128) ∧ Real.cos (403/128) ≤ (-9999765741/10000000000)) ∧ ((-6844793/1000000000) ≤ Real.sin (403/128) ∧ Real.sin (403/128) ≤ (-68447929/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt99 : ((-2490132797/2500000000) ≤ Real.cos (827/256) ∧ Real.cos (827/256) ≤ (-9960531187/10000000000)) ∧ ((-887591379/10000000000) ≤ Real.sin (827/256) ∧ Real.sin (827/256) ≤ (-443795689/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt100 : ((-2465623889/2500000000) ≤ Real.cos (3387/1024) ∧ Real.cos (3387/1024) ≤ (-1972499111/2000000000)) ∧ ((-1652628637/10000000000) ≤ Real.sin (3387/1024) ∧ Real.sin (3387/1024) ≤ (-413157159/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt101 : ((-1943485977/2000000000) ≤ Real.cos (3461/1024) ∧ Real.cos (3461/1024) ≤ (-2429357471/2500000000)) ∧ ((-1180207231/5000000000) ≤ Real.sin (3461/1024) ∧ Real.sin (3461/1024) ≤ (-2360414461/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt102 : ((-4766751557/5000000000) ≤ Real.cos (3531/1024) ∧ Real.cos (3531/1024) ≤ (-9533503113/10000000000)) ∧ ((-3018661689/10000000000) ≤ Real.sin (3531/1024) ∧ Real.sin (3531/1024) ≤ (-377332711/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp103 : (1688129/8388608) ≤ (((18:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 18 (by norm_num) (71/128) 71 128 (1688129/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (((18:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1726685/8388608) :=
  rpow_hi 18 (by norm_num) (35/64) 70 128 (1726685/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt105 : ((6748181071/10000000000) ≤ Real.cos (425/512) ∧ Real.cos (425/512) ≤ (421761317/625000000)) ∧ ((1475968187/2000000000) ≤ Real.sin (425/512) ∧ Real.sin (425/512) ≤ (922480117/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt106 : ((2521276983/10000000000) ≤ Real.cos (2695/2048) ∧ Real.cos (2695/2048) ≤ (315159623/1250000000)) ∧ ((9676939721/10000000000) ≤ Real.sin (2695/2048) ∧ Real.sin (2695/2048) ≤ (4838469861/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt107 : ((-446205223/5000000000) ≤ Real.cos (425/256) ∧ Real.cos (425/256) ≤ (-178482089/2000000000)) ∧ ((9960100581/10000000000) ≤ Real.sin (425/256) ∧ Real.sin (425/256) ≤ (4980050291/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt108 : ((-698813831/2000000000) ≤ Real.cos (987/512) ∧ Real.cos (987/512) ≤ (-1747034577/5000000000)) ∧ ((4684855407/5000000000) ≤ Real.sin (987/512) ∧ Real.sin (987/512) ≤ (1873942163/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt109 : ((-1360006057/2500000000) ≤ Real.cos (4395/2048) ∧ Real.cos (4395/2048) ≤ (-5440024227/10000000000)) ∧ ((4195418227/5000000000) ≤ Real.sin (4395/2048) ∧ Real.sin (4395/2048) ≤ (1678167291/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt110 : ((-6887547723/10000000000) ≤ Real.cos (4773/2048) ∧ Real.cos (4773/2048) ≤ (-3443773861/5000000000)) ∧ ((7249943887/10000000000) ≤ Real.sin (4773/2048) ∧ Real.sin (4773/2048) ≤ (453121493/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt111 : ((-248519079/312500000) ≤ Real.cos (1275/512) ∧ Real.cos (1275/512) ≤ (-7952610527/10000000000)) ∧ ((6062671507/10000000000) ≤ Real.sin (1275/512) ∧ Real.sin (1275/512) ≤ (1515667877/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt112 : ((-4363124397/5000000000) ≤ Real.cos (5389/2048) ∧ Real.cos (5389/2048) ≤ (-8726248793/10000000000)) ∧ ((4883910523/10000000000) ≤ Real.sin (5389/2048) ∧ Real.sin (5389/2048) ≤ (1220977631/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt113 : ((-370902347/400000000) ≤ Real.cos (353/128) ∧ Real.cos (353/128) ≤ (-4636279337/5000000000)) ∧ ((1872141529/5000000000) ≤ Real.sin (353/128) ∧ Real.sin (353/128) ≤ (3744283059/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt114 : ((-9638981931/10000000000) ≤ Real.cos (2941/1024) ∧ Real.cos (2941/1024) ≤ (-963898193/1000000000)) ∧ ((106508421/400000000) ≤ Real.sin (2941/1024) ∧ Real.sin (2941/1024) ≤ (1331355263/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt115 : ((-9863330687/10000000000) ≤ Real.cos (6095/2048) ∧ Real.cos (6095/2048) ≤ (-4931665343/5000000000)) ∧ ((65905481/400000000) ≤ Real.sin (6095/2048) ∧ Real.sin (6095/2048) ≤ (823818513/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt116 : ((-997563901/1000000000) ≤ Real.cos (6291/2048) ∧ Real.cos (6291/2048) ≤ (-9975639009/10000000000)) ∧ ((348793041/5000000000) ≤ Real.sin (6291/2048) ∧ Real.sin (6291/2048) ≤ (697586083/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt117 : ((-1999637037/2000000000) ≤ Real.cos (6473/2048) ∧ Real.cos (6473/2048) ≤ (-312443287/312500000)) ∧ ((-47626813/2500000000) ≤ Real.sin (6473/2048) ∧ Real.sin (6473/2048) ≤ (-190507251/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt118 : ((-4974230289/5000000000) ≤ Real.cos (3321/1024) ∧ Real.cos (3321/1024) ≤ (-9948460577/10000000000)) ∧ ((-7921629/78125000) ≤ Real.sin (3321/1024) ∧ Real.sin (3321/1024) ≤ (-1013968511/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt119 : ((-9839851529/10000000000) ≤ Real.cos (6801/2048) ∧ Real.cos (6801/2048) ≤ (-1229981441/1250000000)) ∧ ((-445626097/2500000000) ≤ Real.sin (6801/2048) ∧ Real.sin (6801/2048) ≤ (-1782504387/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt120 : ((-4842733787/5000000000) ≤ Real.cos (6949/2048) ∧ Real.cos (6949/2048) ≤ (-9685467573/10000000000)) ∧ ((-1244158137/5000000000) ≤ Real.sin (6949/2048) ∧ Real.sin (6949/2048) ≤ (-2488316273/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt121 : ((-4745671323/5000000000) ≤ Real.cos (3545/1024) ∧ Real.cos (3545/1024) ≤ (-1898268529/2000000000)) ∧ ((-3148716371/10000000000) ≤ Real.sin (3545/1024) ∧ Real.sin (3545/1024) ≤ (-314871637/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt122 : ((-185376617/200000000) ≤ Real.cos (3611/1024) ∧ Real.cos (3611/1024) ≤ (-9268830849/10000000000)) ∧ ((-469187707/1250000000) ≤ Real.sin (3611/1024) ∧ Real.sin (3611/1024) ≤ (-750700331/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp123 : (1638253/8388608) ≤ (((19:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 19 (by norm_num) (71/128) 71 128 (1638253/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp124 : (((19:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (3352755/16777216) :=
  rpow_hi 19 (by norm_num) (35/64) 70 128 (3352755/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt125 : ((-9020511833/10000000000) ≤ Real.cos (1837/512) ∧ Real.cos (1837/512) ≤ (-1127563979/1250000000)) ∧ ((-4316290803/10000000000) ≤ Real.sin (1837/512) ∧ Real.sin (1837/512) ≤ (-2158145401/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp126 : (3184597/16777216) ≤ (((20:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 20 (by norm_num) (71/128) 71 128 (3184597/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp127 : (((20:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1630007/8388608) :=
  rpow_hi 20 (by norm_num) (35/64) 70 128 (1630007/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp128 : (950523/4194304) ≤ (((14:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 14 (by norm_num) (9/16) 72 128 (950523/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp129 : (((14:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (3881301/16777216) :=
  rpow_hi 14 (by norm_num) (71/128) 71 128 (3881301/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (35/64) ≤ σ) (h2 : σ ≤ (71/128)) (h3 : (189/160) ≤ t) (h4 : t ≤ (759/640)) : ZC σ t := by
  refine ⟨15, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (189/160) ≤ t ∧ t ≤ (759/640) := ⟨h3, h4⟩
  have hM : (-29/64) ≤ σ - 1 ∧ σ - 1 ≤ (-57/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5711001/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11484027/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (858359/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (861961/1048576) := imul_nn (858359/1048576) (861961/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (105/128) (1801/1048576) (by norm_num) hx2
  have hc2 : (1361471053/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3416244247/5000000000) := cos_encl2 _ (105/128) (isub (1361471053/2000000000) (3416244247/5000000000) (imul_nn (6819916849/10000000000) (681992691/1000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-785099/625000000) (785099/625000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (114091647/156250000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (7325303567/10000000000) := sin_encl2 _ (105/128) (iadd (114091647/156250000) (7325303567/10000000000) (imul_nn (7313579093/10000000000) (3656794941/5000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-2342737/2000000000) (2342737/2000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (185379089/400000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2338423799/5000000000) := imul_nn (185379089/400000000) (2338423799/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (1242785473/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (5014180181/10000000000) := imul_nn (1242785473/2500000000) (5014180181/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (585379089/400000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7338423799/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1242785473/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (5014180181/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9121507/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4600069/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1360737/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1366175/1048576) := imul_nn (1360737/1048576) (1366175/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2663/2048) (2719/1048576) (by norm_num) hx3
  have hc3 : (1323584389/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2697152733/10000000000) := cos_encl2 _ (2663/2048) (isub (1323584389/5000000000) (2697152733/10000000000) (imul_nn (2672156263/10000000000) (20876291/78125000) pt3.1 hd3.1 (by norm_num)) (imul_px (-4997497/2000000000) (4997497/2000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4814701849/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4821647081/5000000000) := sin_encl2 _ (2663/2048) (iadd (4814701849/5000000000) (4821647081/5000000000) (imul_nn (9636332731/10000000000) (9636365129/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-6929033/10000000000) (6929033/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (719611899/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1479040227/10000000000) := imul_nn (719611899/5000000000) (1479040227/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (5235354497/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1322025613/2500000000) := imul_nn (5235354497/10000000000) (1322025613/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (16073701023/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (646235513/400000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (10206496389/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10302282633/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3888075/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7860831/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1716719/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1723921/1048576) := imul_nn (1716719/1048576) (1723921/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (105/64) (3601/1048576) (by norm_num) hx4
  have hc4 : (-91497189/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-331728577/5000000000) := cos_encl2 _ (105/64) (isub (-91497189/1250000000) (-331728577/5000000000) (imul_py (-697719391/10000000000) (-27908611/400000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-34258121/10000000000) (34258121/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4986587383/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4989012891/5000000000) := sin_encl2 _ (105/64) (iadd (4986587383/5000000000) (4989012891/5000000000) (imul_nn (9975570861/10000000000) (9975629687/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_nx (-479219/2000000000) (479219/2000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-342962237/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-307508847/10000000000) := imul_px (-342962237/10000000000) (-307508847/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (288907077/625000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (93502491/200000000) := imul_nn (288907077/625000000) (93502491/200000000) hp4 hs4 (by norm_num)
  have hS4 : (7865369393/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (7924189489/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14829009621/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14977407183/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (858855/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3478891/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (996607/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1000705/524288) := imul_nn (996607/524288) (1000705/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3901/2048) (2049/524288) (by norm_num) hx5
  have hc5 : (-828765609/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-324119337/1000000000) := cos_encl2 _ (3901/2048) (isub (-828765609/2500000000) (-324119337/1000000000) (imul_py (-3278140421/10000000000) (-655623077/2000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-7384403/2000000000) (7384403/2000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4717269523/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4730117087/5000000000) := sin_encl2 _ (3901/2048) (iadd (4717269523/5000000000) (4730117087/5000000000) (imul_nn (1889470107/2000000000) (1889484537/2000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-12811489/10000000000) (12811489/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-1374809847/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-331844703/2500000000) := imul_px (-1374809847/10000000000) (-331844703/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (3863764301/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1961655827/5000000000) := imul_nn (3863764301/10000000000) (1961655827/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (14355928939/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (7260500083/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (9346386961/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (18900718837/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3104981/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3148753/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (2219097/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2228135/1048576) := imul_nn (2219097/1048576) (2228135/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4343/2048) (4519/1048576) (by norm_num) hx6
  have hc6 : (-5261990241/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-5188451399/10000000000) := cos_encl2 _ (4343/2048) (isub (-5261990241/10000000000) (-5188451399/10000000000) (imul_py (-5225245083/10000000000) (-5225196557/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-18372579/5000000000) (18372579/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (340145779/400000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (1068595207/1250000000) := sin_encl2 _ (4343/2048) (iadd (340145779/400000000) (1068595207/1250000000) (imul_nn (341046539/400000000) (266445083/312500000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-22519/10000000) (22519/10000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1975143857/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-960233391/5000000000) := imul_px (-1975143857/10000000000) (-960233391/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (3147560897/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1604434187/5000000000) := imul_nn (3147560897/10000000000) (1604434187/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (6190392541/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1575066673/1250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (21840334819/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22109587211/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1425261/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5788381/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (2410263/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2419945/1048576) := imul_nn (2410263/1048576) (2419945/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4717/2048) (4841/1048576) (by norm_num) hx7
  have hc7 : (-840135629/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-6652357883/10000000000) := cos_encl2 _ (4717/2048) (isub (-840135629/1250000000) (-6652357883/10000000000) (imul_py (-6686757089/10000000000) (-3343342913/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-34327943/10000000000) (34327943/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (3702295703/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (7466412653/10000000000) := sin_encl2 _ (4717/2048) (iadd (3702295703/5000000000) (7466412653/10000000000) (imul_nn (929432801/1250000000) (7435541651/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-15435501/5000000000) (15435501/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-92754843/400000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-22605291/100000000) := imul_px (-92754843/400000000) (-22605291/100000000) hp7 hc7 (by norm_num)
  have hi7 : (2516144597/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (322002479/1250000000) := imul_nn (2516144597/10000000000) (322002479/1250000000) hp7 hs7 (by norm_num)
  have hS7 : (10061914007/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2585001071/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3044559927/1250000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (24685607043/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5294037/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5380749/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (2575659/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2586325/1048576) := imul_nn (2575659/1048576) (2586325/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (5041/2048) (5333/1048576) (by norm_num) hx8
  have hc8 : (-3903332233/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-309703623/400000000) := cos_encl2 _ (5041/2048) (isub (-3903332233/5000000000) (-309703623/400000000) (imul_py (-3887338899/5000000000) (-7774577243/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-7996667/2500000000) (7996667/2500000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (6249604779/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (1582192323/2500000000) := sin_encl2 _ (5041/2048) (iadd (6249604779/10000000000) (1582192323/2500000000) (imul_nn (1572286591/2500000000) (6289227707/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-7908317/2000000000) (7908317/2000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-625933737/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2443168221/10000000000) := imul_px (-625933737/2500000000) (-2443168221/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (394411551/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1014873953/5000000000) := imul_nn (394411551/2000000000) (1014873953/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (7558179059/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (7896836063/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (26328537171/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (26715354949/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4959219/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (157659/524288) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (2721475/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2732349/1048576) := imul_nn (2721475/1048576) (2732349/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (2663/1024) (5437/1048576) (by norm_num) hx9
  have hc9 : (-8598609943/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8545087983/10000000000) := cos_encl2 _ (2663/1024) (isub (-8598609943/10000000000) (-8545087983/10000000000) (imul_py (-8571906579/10000000000) (-8571791347/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-6675841/2500000000) (6675841/2500000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (5105476343/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (5194438429/10000000000) := sin_encl2 _ (2663/1024) (iadd (5105476343/10000000000) (5194438429/10000000000) (imul_nn (514992277/1000000000) (2574996001/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-44446427/10000000000) (44446427/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2585693827/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2525863807/10000000000) := imul_px (-2585693827/10000000000) (-2525863807/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (47160639/312500000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1562023103/10000000000) := imul_nn (47160639/312500000) (1562023103/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (310780327/625000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (167842883/312500000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (27837677619/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (7069344513/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2338849/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4762611/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (1425787/524288) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (1431685/524288) := imul_nn (1425787/524288) (1431685/524288) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5581/2048) (2949/524288) (by norm_num) hx10
  have hc10 : (-458394037/500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-2280556299/2500000000) := cos_encl2 _ (5581/2048) (isub (-458394037/500000000) (-2280556299/2500000000) (imul_py (-4572562651/5000000000) (-4572490317/5000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-11377719/5000000000) (11377719/5000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (1997036261/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (819402999/2000000000) := sin_encl2 _ (5581/2048) (iadd (1997036261/5000000000) (819402999/2000000000) (imul_nn (4045511759/10000000000) (2022787879/5000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-51439237/10000000000) (51439237/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-520504113/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-317923833/1250000000) := imul_px (-520504113/2000000000) (-317923833/1250000000) hp10 hc10 (by norm_num)
  have hi10 : (222719491/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1163034957/10000000000) := imul_nn (222719491/2000000000) (1163034957/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2369964667/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (353447699/1250000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (14475637537/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (29440413009/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4436823/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4520729/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (2969595/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2981893/1048576) := imul_nn (2969595/1048576) (2981893/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (1453/512) (6149/1048576) (by norm_num) hx11
  have hc11 : (-1194987027/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-952465813/1000000000) := cos_encl2 _ (1453/512) (isub (-1194987027/1250000000) (-952465813/1000000000) (imul_py (-954235921/1000000000) (-149096799/156250000) pt27.1 hd11.1 (by norm_num)) (imul_px (-8768503/5000000000) (8768503/5000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (1467269691/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (3046506329/10000000000) := sin_encl2 _ (1453/512) (iadd (1467269691/5000000000) (3046506329/10000000000) (imul_nn (598099429/2000000000) (1495274283/5000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-55957763/10000000000) (55957763/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2575975661/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2518845931/10000000000) := imul_px (-2575975661/10000000000) (-2518845931/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (776054371/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (820900769/10000000000) := imul_nn (776054371/10000000000) (820900769/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (-103005497/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (308735661/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (5945465889/2000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (15130656889/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4227769/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4310651/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (3077457/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (3090095/1048576) := imul_nn (3077457/1048576) (3090095/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (6023/2048) (6319/1048576) (by norm_num) hx12
  have hc12 : (-9811335349/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2446783257/2500000000) := cos_encl2 _ (6023/2048) (isub (-9811335349/10000000000) (-2446783257/2500000000) (imul_py (-9799323157/10000000000) (-489957261/500000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-375381/312500000) (375381/312500000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (241776959/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (513089641/2500000000) := sin_encl2 _ (6023/2048) (iadd (241776959/1250000000) (513089641/2500000000) (imul_nn (99663451/500000000) (15572697/78125000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-14763337/2500000000) (14763337/2500000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-1260436849/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-308288169/1250000000) := imul_px (-1260436849/5000000000) (-308288169/1250000000) hp12 hc12 (by norm_num)
  have hi12 : (243706019/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (263661191/5000000000) := imul_nn (243706019/5000000000) (263661191/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-681721173/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-2157569691/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (30214741483/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (12026811/3906250) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (505521/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2063015/8388608) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (24817/8192) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (24919/8192) := imul_nn (24817/8192) (24919/8192) hT hL13 (by norm_num)
  have hd13 := dtrig _ (6217/2048) (51/8192) (by norm_num) hx13
  have hc13 : (-9950511017/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1987430239/2000000000) := cos_encl2 _ (6217/2048) (isub (-9950511017/10000000000) (-1987430239/2000000000) (imul_py (-4971963729/5000000000) (-4971867377/5000000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-6583559/10000000000) (6583559/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (124446619/1250000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (1119406997/10000000000) := sin_encl2 _ (6217/2048) (iadd (124446619/1250000000) (1119406997/10000000000) (imul_nn (1057479727/10000000000) (528750111/5000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-2476271/400000000) (2476271/400000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-152945917/625000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-239536219/1000000000) := imul_px (-152945917/625000000) (-239536219/1000000000) hp13 hc13 (by norm_num)
  have hi13 : (239984051/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (137648191/5000000000) := imul_nn (239984051/10000000000) (137648191/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1293504841/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-4552931881/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (15227362767/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (15531966271/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (242581/1048576) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1981077/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14 : (3268739/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3281789/1048576) := imul_nn (3268739/1048576) (3281789/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (6397/2048) (6525/1048576) (by norm_num) hx14
  have hc14 : (-9999493287/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-999705249/1000000000) := cos_encl2 _ (6397/2048) (isub (-9999493287/10000000000) (-999705249/1000000000) (imul_py (-9998369679/10000000000) (-4999088049/5000000000) pt36.1 hd14.1 (by norm_num)) (imul_px (-140451/1250000000) (140451/1250000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (118344559/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (121391133/5000000000) := sin_encl2 _ (6397/2048) (iadd (118344559/10000000000) (121391133/5000000000) (imul_nn (705319/39062500) (180565161/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-12443421/2000000000) (12443421/2000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-2361508151/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-1156375403/5000000000) := imul_px (-2361508151/10000000000) (-1156375403/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (27378217/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (7167017/1250000000) := imul_nn (27378217/10000000000) (7167017/1250000000) hp14 hs14 (by norm_num)
  have hS14 : (-1507105503/2000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-6865682687/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (30482103751/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (15560634339/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3735567/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1907723/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15 : (104811/32768) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (105237/32768) := imul_nn (104811/32768) (105237/32768) hT hL15 (by norm_num)
  have hd15 := dtrig _ (1641/512) (213/32768) (by norm_num) hx15
  have hc15 : (-9983978683/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-9975519961/10000000000) := cos_encl2 _ (1641/512) (isub (-9983978683/10000000000) (-9975519961/10000000000) (imul_py (-9979854743/10000000000) (-9979643901/10000000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-206197/500000000) (206197/500000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (-136582/1953125) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-569543449/10000000000) := sin_encl2 _ (1641/512) (iadd (-136582/1953125) (-569543449/10000000000) (imul_py (-634428347/10000000000) (-317207471/5000000000) pt39.2 hd15.1 (by norm_num)) (imul_nx (-64871493/10000000000) (64871493/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-454107899/2000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-444224157/2000000000) := imul_px (-454107899/2000000000) (-444224157/2000000000) hp15 hc15 (by norm_num)
  have hi15 : (-9939599/625000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-126812917/10000000000) := imul_px (-9939599/625000000) (-126812917/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (-980606701/1000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-567925217/625000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (30323070167/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (30994455761/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have e1 := imul_nx (4046467171/10000000000) (2221687057/5000000000) hM hS15 (by norm_num)
  have e2 := imul_nn (17909563317/5000000000) (1837874369/500000000) hT hI15 (by norm_num)
  have e3 := icmul (-1362323697/400000000) (-1332672471/400000000) (((15:ℕ)):ℝ) (by positivity) hr15 (by norm_num)
  have hPR : (290375069/500000000) ≤ PRe 15 σ t ∧ PRe 15 σ t ≤ (7884049719/10000000000) := iadd (290375069/500000000) (7884049719/10000000000) (iadd (7973118761/2000000000) (20600430747/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-2325876519/2000000000) (-10733786601/10000000000) hT hS15 (by norm_num)
  have f2 := imul_py (-14044362767/10000000000) (-13503242183/10000000000) hM hI15 (by norm_num)
  have f3 := icmul (-29818797/125000000) (-380438751/2000000000) (((15:ℕ)):ℝ) (by positivity) hi15 (by norm_num)
  have hPI : (3776053343/10000000000) ≤ PIm 15 σ t ∧ PIm 15 σ t ≤ (2848039963/5000000000) := isub (3776053343/10000000000) (2848039963/5000000000) (isub (468464897/2500000000) (1655288083/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (290375069/500000000)^2 ≤ PRe 15 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3776053343/10000000000)^2 ≤ PIm 15 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 15 σ t (35/64) (71/128) (759/640) (1907723/8388608) (290375069/500000000) (3776053343/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp15.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx1 (σ t : ℝ) (h1 : (35/64) ≤ σ) (h2 : σ ≤ (71/128)) (h3 : (759/640) ≤ t) (h4 : t ≤ (381/320)) : ZC σ t := by
  refine ⟨17, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (759/640) ≤ t ∧ t ≤ (381/320) := ⟨h3, h4⟩
  have hM : (-29/64) ≤ σ - 1 ∧ σ - 1 ≤ (-57/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5711001/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11484027/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (107745/131072) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (108191/131072) := imul_nn (107745/131072) (108191/131072) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1687/2048) (223/131072) (by norm_num) hx2
  have hc2 : (1356479413/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (6807372099/10000000000) := cos_encl2 _ (1687/2048) (isub (1356479413/2000000000) (6807372099/10000000000) (imul_nn (424679979/625000000) (13589779/20000000) pt42.1 hd2.1 (by norm_num)) (imul_px (-12482599/10000000000) (12482599/10000000000) pt42.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (7325286273/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (7348417933/10000000000) := sin_encl2 _ (1687/2048) (iadd (7325286273/10000000000) (7348417933/10000000000) (imul_nn (7336846793/10000000000) (7336857413/10000000000) pt42.2 hd2.1 (by norm_num)) (imul_px (-289013/250000000) (289013/250000000) pt42.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4617485573/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (145614231/312500000) := imul_nn (4617485573/10000000000) (145614231/312500000) hp2 hc2 (by norm_num)
  have hi2 : (4987086919/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1006000399/2000000000) := imul_nn (4987086919/10000000000) (1006000399/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (14617485573/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (458114231/312500000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4987086919/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1006000399/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9121507/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4600069/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (683087/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (686001/524288) := imul_nn (683087/524288) (686001/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1337/1024) (1457/524288) (by norm_num) hx3
  have hc3 : (2593539987/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2647188157/10000000000) := cos_encl2 _ (1337/1024) (isub (2593539987/10000000000) (2647188157/10000000000) (imul_nn (655089753/2500000000) (655092283/2500000000) pt43.1 hd3.1 (by norm_num)) (imul_px (-1072761/400000000) (1072761/400000000) pt43.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (482162961/500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9657860537/10000000000) := sin_encl2 _ (1337/1024) (iadd (482162961/500000000) (9657860537/10000000000) (imul_nn (1930108249/2000000000) (603161157/625000000) pt43.2 hd3.1 (by norm_num)) (imul_px (-291281/400000000) (291281/400000000) pt43.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (88129167/625000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (290328221/2000000000) := imul_nn (88129167/625000000) (290328221/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (209715501/400000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5296090229/10000000000) := imul_nn (209715501/400000000) (5296090229/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (3205510449/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16111296497/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2557493611/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (161345191/156250000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3888075/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7860831/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (107745/65536) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (108191/65536) := imul_nn (107745/65536) (108191/65536) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1687/1024) (223/65536) (by norm_num) hx4
  have hc4 : (-199955623/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-731963751/10000000000) := cos_encl2 _ (1687/1024) (isub (-199955623/2500000000) (-731963751/10000000000) (imul_py (-765895339/10000000000) (-95736363/1250000000) pt44.1 hd4.1 (by norm_num)) (imul_px (-33927153/10000000000) (33927153/10000000000) pt44.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (1993592647/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9973233199/10000000000) := sin_encl2 _ (1687/1024) (iadd (1993592647/2000000000) (9973233199/10000000000) (imul_nn (1994113871/2000000000) (9970627079/10000000000) pt44.2 hd4.1 (by norm_num)) (imul_nx (-65153/250000000) (65153/250000000) pt44.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-187375231/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-42407661/1250000000) := imul_px (-187375231/5000000000) (-42407661/1250000000) hp4 hc4 (by norm_num)
  have hi4 : (924019543/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4672879023/10000000000) := imul_nn (924019543/2000000000) (4672879023/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (15652801783/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (15772035209/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14850072159/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14998971247/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (858855/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3478891/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (2001409/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2009599/1048576) := imul_nn (2001409/1048576) (2009599/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3917/2048) (4095/1048576) (by norm_num) hx5
  have hc5 : (-423580183/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1657514107/5000000000) := cos_encl2 _ (3917/2048) (isub (-423580183/1250000000) (-1657514107/5000000000) (imul_py (-167592381/500000000) (-1675911029/5000000000) pt45.1 hd5.1 (by norm_num)) (imul_px (-9198461/2500000000) (9198461/2500000000) pt45.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9408362357/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4717307061/5000000000) := sin_encl2 _ (3917/2048) (iadd (9408362357/10000000000) (4717307061/5000000000) (imul_nn (2355363079/2500000000) (9421524163/10000000000) pt45.2 hd5.1 (by norm_num)) (imul_nx (-13089959/10000000000) (13089959/10000000000) pt45.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-43916383/312500000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-135761669/1000000000) := imul_px (-43916383/312500000) (-135761669/1000000000) hp5 hc5 (by norm_num)
  have hi5 : (3853044057/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1956343303/5000000000) := imul_nn (3853044057/10000000000) (1956343303/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (14247477527/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (14414418519/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2337889527/1250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (18911657853/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3104981/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3148753/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (1113849/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1118471/524288) := imul_nn (1113849/524288) (1118471/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (545/256) (2311/524288) (by norm_num) hx6
  have hc6 : (-5333228929/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-131459927/250000000) := cos_encl2 _ (545/256) (isub (-5333228929/10000000000) (-131459927/250000000) (imul_py (-5295838729/10000000000) (-66197341/125000000) pt46.1 hd6.1 (by norm_num)) (imul_px (-186951/50000000) (186951/50000000) pt46.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (1691829991/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4252959617/5000000000) := sin_encl2 _ (545/256) (iadd (1691829991/2000000000) (4252959617/5000000000) (imul_nn (8482493391/10000000000) (4241287899/5000000000) pt46.2 hd6.1 (by norm_num)) (imul_nx (-5835859/2500000000) (5835859/2500000000) pt46.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1000942027/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1946356657/10000000000) := imul_px (-1000942027/5000000000) (-1946356657/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (3131091581/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3192787017/10000000000) := imul_nn (3131091581/10000000000) (3192787017/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (12245593473/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (6234030931/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (21834207797/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (2210444487/1000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1425261/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5788381/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (604957/262144) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (607459/262144) := imul_nn (604957/262144) (607459/262144) hT hL7 (by norm_num)
  have hd7 := dtrig _ (37/16) (1251/262144) (by norm_num) hx7
  have hc7 : (-6790636639/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1680046817/2500000000) := cos_encl2 _ (37/16) (isub (-6790636639/10000000000) (-1680046817/2500000000) (imul_py (-422215651/625000000) (-6755373491/10000000000) pt47.1 hd7.1 (by norm_num)) (imul_px (-35186223/10000000000) (35186223/10000000000) pt47.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (7340864987/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (3702712741/5000000000) := sin_encl2 _ (37/16) (iadd (7340864987/10000000000) (3702712741/5000000000) (imul_nn (1474620651/2000000000) (3686593607/5000000000) pt47.2 hd7.1 (by norm_num)) (imul_nx (-8059567/2500000000) (8059567/2500000000) pt47.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-2342867381/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-456715623/2000000000) := imul_px (-2342867381/10000000000) (-456715623/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (1247244903/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2554978381/10000000000) := imul_nn (1247244903/5000000000) (2554978381/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (2475681523/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (10184483747/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (24328697603/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (24659423251/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5294037/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5380749/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (323235/131072) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (324573/131072) := imul_nn (323235/131072) (324573/131072) hT hL8 (by norm_num)
  have hd8 := dtrig _ (5061/2048) (669/131072) (by norm_num) hx8
  have hc8 : (-3933717959/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1950977673/2500000000) := cos_encl2 _ (5061/2048) (isub (-3933717959/5000000000) (-1950977673/2500000000) (imul_py (-7835724339/10000000000) (-7835622271/10000000000) pt48.1 hd8.1 (by norm_num)) (imul_px (-31711579/10000000000) (31711579/10000000000) pt48.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3086464729/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (78162481/125000000) := sin_encl2 _ (5061/2048) (iadd (3086464729/5000000000) (78162481/125000000) (imul_nn (388307719/625000000) (3106502217/5000000000) pt48.2 hd8.1 (by norm_num)) (imul_nx (-19997023/5000000000) (19997023/5000000000) pt48.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-157701589/625000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-492503547/2000000000) := imul_px (-157701589/625000000) (-492503547/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (48696573/250000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2005446871/10000000000) := imul_nn (48696573/250000000) (2005446871/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (1844875167/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1930491503/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (26276560523/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (13332435061/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4959219/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (157659/524288) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (2732179/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2743149/1048576) := imul_nn (2732179/1048576) (2743149/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5347/2048) (5485/1048576) (by norm_num) hx9
  have hc9 : (-8650740487/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8597666633/10000000000) := cos_encl2 _ (5347/2048) (isub (-8650740487/10000000000) (-8597666633/10000000000) (imul_py (-2156065639/2500000000) (-2156036141/2500000000) pt49.1 hd9.1 (by norm_num)) (imul_px (-26477931/10000000000) (26477931/10000000000) pt49.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (627080667/1250000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (5106939963/10000000000) := sin_encl2 _ (5347/2048) (iadd (627080667/1250000000) (5106939963/10000000000) (imul_nn (5061758023/10000000000) (1265456819/2500000000) pt49.2 hd9.1 (by norm_num)) (imul_nx (-45112687/10000000000) (45112687/10000000000) pt49.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-1300685019/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2541405661/10000000000) := imul_px (-1300685019/5000000000) (-2541405661/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (148288267/1000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (76785569/500000000) := imul_nn (148288267/1000000000) (76785569/500000000) hp9 hs9 (by norm_num)
  have hS9 : (477813063/1000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (5180560351/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (27759443193/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (14100290751/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2338849/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4762611/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (2863369/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2875127/1048576) := imul_nn (2863369/1048576) (2875127/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (1401/512) (5879/1048576) (by norm_num) hx10
  have hc10 : (-9212086247/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-4583866013/5000000000) := cos_encl2 _ (1401/512) (isub (-9212086247/10000000000) (-4583866013/5000000000) (imul_py (-4594990679/5000000000) (-1837967383/2000000000) pt50.1 hd10.1 (by norm_num)) (imul_px (-22104889/10000000000) (22104889/10000000000) pt50.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (778206353/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (124816993/312500000) := sin_encl2 _ (1401/512) (iadd (778206353/2000000000) (124816993/312500000) (imul_nn (1971278393/5000000000) (788523751/2000000000) pt50.2 hd10.1 (by norm_num)) (imul_nx (-51525021/10000000000) (51525021/10000000000) pt50.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-653767337/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2556078539/10000000000) := imul_px (-653767337/2500000000) (-2556078539/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1084868401/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (28345813/250000000) := imul_nn (1084868401/10000000000) (28345813/250000000) hp10 hs10 (by norm_num)
  have hS10 : (1081530641/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (656120453/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (14422155797/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (14667207011/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4436823/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4520729/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (745473/262144) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (748543/262144) := imul_nn (745473/262144) (748543/262144) hT hL11 (by norm_num)
  have hd11 := dtrig _ (1459/512) (1535/262144) (by norm_num) hx11
  have hc11 : (-9593604039/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4779864573/5000000000) := cos_encl2 _ (1459/512) (isub (-9593604039/10000000000) (-4779864573/5000000000) (imul_py (-2394187171/2500000000) (-9576584501/10000000000) pt51.1 hd11.1 (by norm_num)) (imul_px (-3371071/2000000000) (3371071/2000000000) pt51.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (2822394681/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2934598491/10000000000) := sin_encl2 _ (1459/512) (iadd (2822394681/10000000000) (2934598491/10000000000) (imul_nn (2878471911/10000000000) (2878521261/10000000000) pt51.2 hd11.1 (by norm_num)) (imul_nx (-5607723/1000000000) (5607723/1000000000) pt51.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2585058451/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-505624129/2000000000) := imul_px (-2585058451/10000000000) (-505624129/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (149279423/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (790746481/10000000000) := imul_nn (149279423/2000000000) (790746481/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (-421997169/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (96361167/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (29590708709/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (30125160503/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4227769/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4310651/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (3089819/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (3102309/1048576) := imul_nn (3089819/1048576) (3102309/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (6047/2048) (6245/1048576) (by norm_num) hx12
  have hc12 : (-9833195603/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9810647819/10000000000) := cos_encl2 _ (6047/2048) (isub (-9833195603/10000000000) (-9810647819/10000000000) (imul_py (-9822008809/10000000000) (-9821834613/10000000000) pt52.1 hd12.1 (by norm_num)) (imul_px (-5593397/5000000000) (5593397/5000000000) pt52.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (363960989/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1936832059/10000000000) := sin_encl2 _ (6047/2048) (iadd (363960989/2000000000) (1936832059/10000000000) (imul_nn (375660369/2000000000) (1878335159/10000000000) pt52.2 hd12.1 (by norm_num)) (imul_nx (-584969/100000000) (584969/100000000) pt52.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2526490359/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1236115477/5000000000) := imul_px (-2526490359/10000000000) (-1236115477/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (91716229/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (1244099/25000000) := imul_nn (91716229/2000000000) (1244099/25000000) hp12 hs12 (by norm_num)
  have hS12 : (-368560941/1250000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-2375869787/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (15024644927/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (30622800103/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (505521/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2063015/8388608) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (3189569/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3202239/1048576) := imul_nn (3189569/1048576) (3202239/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (3121/1024) (6335/1048576) (by norm_num) hx13
  have hc13 : (-2490437577/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4975129201/5000000000) := cos_encl2 _ (3121/1024) (isub (-2490437577/2500000000) (-4975129201/5000000000) (imul_py (-1991219041/2000000000) (-1991182701/2000000000) pt53.1 hd13.1 (by norm_num)) (imul_px (-5655103/10000000000) (5655103/10000000000) pt53.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (175174303/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (996188631/10000000000) := sin_encl2 _ (3121/1024) (iadd (175174303/2000000000) (996188631/10000000000) (imul_nn (936021531/10000000000) (187207723/2000000000) pt53.2 hd13.1 (by norm_num)) (imul_nx (-234961/39062500) (234961/39062500) pt53.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2449898757/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1199260849/5000000000) := imul_px (-2449898757/10000000000) (-1199260849/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (211129877/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (244993221/10000000000) := imul_nn (211129877/10000000000) (244993221/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1079677257/2000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-954878297/2000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (30260419731/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (7716948331/2500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (242581/1048576) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1981077/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14 : (410171/131072) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (411845/131072) := imul_nn (410171/131072) (411845/131072) hT hL14 (by norm_num)
  have hd14 := dtrig _ (3211/1024) (837/131072) (by norm_num) hx14
  have hc14 : (-10000202459/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9999251373/10000000000) := cos_encl2 _ (3211/1024) (isub (-10000202459/10000000000) (-9999251373/10000000000) (imul_py (-9999828861/10000000000) (-9999624971/10000000000) pt54.1 hd14.1 (by norm_num)) (imul_px (-186799/5000000000) (186799/5000000000) pt54.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (-2676903/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (30590317/2500000000) := sin_encl2 _ (3211/1024) (iadd (-2676903/5000000000) (30590317/2500000000) (imul_nn (29251567/5000000000) (7313041/1250000000) pt54.2 hd14.1 (by norm_num)) (imul_nx (-3192847/500000000) (3192847/500000000) pt54.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-2361675631/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-2313259503/10000000000) := imul_px (-2361675631/10000000000) (-2313259503/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-126437/1000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (14448589/5000000000) := imul_px (-126437/1000000000) (14448589/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-1940015479/2500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-1771912747/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (30259155361/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (15448345251/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3735567/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1907723/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15 : (3367265/1048576) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (3380895/1048576) := imul_nn (3367265/1048576) (3380895/1048576) hT hL15 (by norm_num)
  have hd15 := dtrig _ (3295/1024) (6815/1048576) (by norm_num) hx15
  have hc15 : (-1995188579/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-311432483/312500000) := cos_encl2 _ (3295/1024) (isub (-1995188579/2000000000) (-311432483/312500000) (imul_py (-1246374559/1250000000) (-9970785879/10000000000) pt55.1 hd15.1 (by norm_num)) (imul_nx (-4946423/10000000000) (4946423/10000000000) pt55.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (-206468899/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-348125357/5000000000) := sin_encl2 _ (3295/1024) (iadd (-206468899/2500000000) (-348125357/5000000000) (imul_py (-761071193/10000000000) (-761055117/10000000000) pt55.2 hd15.1 (by norm_num)) (imul_nx (-64804403/10000000000) (64804403/10000000000) pt55.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-2268712009/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-2218965351/10000000000) := imul_px (-2268712009/10000000000) (-2218965351/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-187819227/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-31005039/2000000000) := imul_px (-187819227/10000000000) (-31005039/2000000000) hp15 hs15 (by norm_num)
  have hS15 : (-401150957/400000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-9306616339/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (15035668067/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (30741665307/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3604203/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1841565/8388608) := rpow_mid 16 (by norm_num) rp57 rp58 h1 h2
  have hx16 : (3447459/1048576) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3461469/1048576) := imul_nn (3447459/1048576) (3461469/1048576) hT hL16 (by norm_num)
  have hd16 := dtrig _ (6747/2048) (7005/1048576) (by norm_num) hx16
  have hc16 : (-9893596251/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-2468258519/2500000000) := cos_encl2 _ (6747/2048) (isub (-9893596251/10000000000) (-2468258519/2500000000) (imul_py (-2470856359/2500000000) (-9883204891/10000000000) pt56.1 hd16.1 (by norm_num)) (imul_nx (-2034163/2000000000) (2034163/2000000000) pt56.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-1588491763/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-728202783/5000000000) := sin_encl2 _ (6747/2048) (iadd (-1588491763/10000000000) (-728202783/5000000000) (imul_py (-380616413/2500000000) (-1522431677/10000000000) pt56.2 hd16.1 (by norm_num)) (imul_nx (-66026111/10000000000) (66026111/10000000000) pt56.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-1085978781/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-132562291/625000000) := imul_px (-1085978781/5000000000) (-132562291/625000000) hp16 hc16 (by norm_num)
  have hi16 : (-348724227/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-312875587/10000000000) := imul_px (-348724227/10000000000) (-312875587/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (-12200731487/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-2285522599/2000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (29722611907/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (760719743/250000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3485017/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1781511/8388608) := rpow_mid 17 (by norm_num) rp60 rp61 h1 h2
  have hx17 : (3523229/1048576) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (3537251/1048576) := imul_nn (3523229/1048576) (3537251/1048576) hT hL17 (by norm_num)
  have hd17 := dtrig _ (6895/2048) (7011/1048576) (by norm_num) hx17
  have hc17 : (-9762627569/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-4866280533/5000000000) := cos_encl2 _ (6895/2048) (isub (-9762627569/10000000000) (-4866280533/5000000000) (imul_py (-4873851631/5000000000) (-9747485373/10000000000) pt59.1 hd17.1 (by norm_num)) (imul_nx (-14924307/10000000000) (14924307/10000000000) pt59.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-1148638799/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-2166877307/10000000000) := sin_encl2 _ (6895/2048) (iadd (-1148638799/5000000000) (-2166877307/10000000000) (imul_py (-174383/781250) (-446410501/2000000000) pt59.2 hd17.1 (by norm_num)) (imul_nx (-32587599/5000000000) (32587599/5000000000) pt59.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-259164399/1250000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-2021678731/10000000000) := imul_px (-259164399/1250000000) (-2021678731/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (-121969739/2500000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-14065959/312500000) := imul_px (-121969739/2500000000) (-14065959/312500000) hp17 hs17 (by norm_num)
  have hS17 : (-14274046679/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-6724645863/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (29234732951/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3747334879/1250000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_nx (5989137721/10000000000) (3233963701/5000000000) hM hS17 (by norm_num)
  have e2 := imul_nn (34670566109/10000000000) (35693364723/10000000000) hT hI17 (by norm_num)
  have e3 := icmul (-4405794783/1250000000) (-34368538427/10000000000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (2706672783/5000000000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (3896376849/5000000000) := iadd (2706672783/5000000000) (3896376849/5000000000) (iadd (4065970383/1000000000) (337290337/80000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-4248759207/2500000000) (-7975009703/5000000000) hT hS17 (by norm_num)
  have f2 := imul_py (-13584088937/10000000000) (-13018592017/10000000000) hM hI17 (by norm_num)
  have f3 := icmul (-2073485563/2500000000) (-239121303/312500000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (735087377/2000000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (5928011783/10000000000) := isub (735087377/2000000000) (5928011783/10000000000) (isub (-3976444811/10000000000) (-2365930469/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (2706672783/5000000000)^2 ≤ PRe 17 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (735087377/2000000000)^2 ≤ PIm 17 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 17 σ t (35/64) (71/128) (381/320) (1781511/8388608) (2706672783/5000000000) (735087377/2000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx2 (σ t : ℝ) (h1 : (71/128) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (189/160) ≤ t) (h4 : t ≤ (759/640)) : ZC σ t := by
  refine ⟨13, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (189/160) ≤ t ∧ t ≤ (759/640) := ⟨h3, h4⟩
  have hM : (-57/128) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11422007/16777216) := rpow_mid 2 (by norm_num) rp62 rp63 h1 h2
  have hx2 : (858359/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (861961/1048576) := imul_nn (858359/1048576) (861961/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (105/128) (1801/1048576) (by norm_num) hx2
  have hc2 : (1361471053/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3416244247/5000000000) := cos_encl2 _ (105/128) (isub (1361471053/2000000000) (3416244247/5000000000) (imul_nn (6819916849/10000000000) (681992691/1000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-785099/625000000) (785099/625000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (114091647/156250000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (7325303567/10000000000) := sin_encl2 _ (105/128) (iadd (114091647/156250000) (7325303567/10000000000) (imul_nn (7313579093/10000000000) (3656794941/5000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-2342737/2000000000) (2342737/2000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4609448131/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2325795037/5000000000) := imul_nn (4609448131/10000000000) (2325795037/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (4944294597/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4987100877/10000000000) := imul_nn (4944294597/10000000000) (4987100877/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (14609448131/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7325795037/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4944294597/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4987100877/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (1140189/2097152) := rpow_mid 3 (by norm_num) rp64 rp65 h1 h2
  have hx3 : (1360737/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1366175/1048576) := imul_nn (1360737/1048576) (1366175/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2663/2048) (2719/1048576) (by norm_num) hx3
  have hc3 : (1323584389/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2697152733/10000000000) := cos_encl2 _ (2663/2048) (isub (1323584389/5000000000) (2697152733/10000000000) (imul_nn (2672156263/10000000000) (20876291/78125000) pt3.1 hd3.1 (by norm_num)) (imul_px (-4997497/2000000000) (4997497/2000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4814701849/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4821647081/5000000000) := sin_encl2 _ (2663/2048) (iadd (4814701849/5000000000) (4821647081/5000000000) (imul_nn (9636332731/10000000000) (9636365129/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-6929033/10000000000) (6929033/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1426923939/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1466400089/10000000000) := imul_nn (1426923939/10000000000) (1466400089/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2595306119/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5242909397/10000000000) := imul_nn (2595306119/5000000000) (5242909397/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (1603637207/1000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16117990163/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2026981367/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (5115005137/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7776155/16777216) := rpow_mid 4 (by norm_num) rp66 rp67 h1 h2
  have hx4 : (1716719/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1723921/1048576) := imul_nn (1716719/1048576) (1723921/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (105/64) (3601/1048576) (by norm_num) hx4
  have hc4 : (-91497189/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-331728577/5000000000) := cos_encl2 _ (105/64) (isub (-91497189/1250000000) (-331728577/5000000000) (imul_py (-697719391/10000000000) (-27908611/400000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-34258121/10000000000) (34258121/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4986587383/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4989012891/5000000000) := sin_encl2 _ (105/64) (iadd (4986587383/5000000000) (4989012891/5000000000) (imul_nn (9975570861/10000000000) (9975629687/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_nx (-479219/2000000000) (479219/2000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-169633943/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-304196349/10000000000) := imul_px (-169633943/5000000000) (-304196349/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4572719333/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2312382313/5000000000) := imul_nn (4572719333/10000000000) (2312382313/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (1962138023/1250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (7906896907/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1838453271/1250000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (148547749/100000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6870845/16777216) := rpow_mid 5 (by norm_num) rp68 rp69 h1 h2
  have hx5 : (996607/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1000705/524288) := imul_nn (996607/524288) (1000705/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3901/2048) (2049/524288) (by norm_num) hx5
  have hc5 : (-828765609/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-324119337/1000000000) := cos_encl2 _ (3901/2048) (isub (-828765609/2500000000) (-324119337/1000000000) (imul_py (-3278140421/10000000000) (-655623077/2000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-7384403/2000000000) (7384403/2000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4717269523/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4730117087/5000000000) := sin_encl2 _ (3901/2048) (iadd (4717269523/5000000000) (4730117087/5000000000) (imul_nn (1889470107/2000000000) (1889484537/2000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-12811489/10000000000) (12811489/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-678815847/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1310793049/10000000000) := imul_px (-678815847/5000000000) (-1310793049/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (1907743043/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (3874290149/10000000000) := imul_nn (1907743043/5000000000) (3874290149/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (1433947249/1000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (2900600153/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (9261556127/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (18729065049/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6209967/16777216) := rpow_mid 6 (by norm_num) rp70 rp71 h1 h2
  have hx6 : (2219097/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2228135/1048576) := imul_nn (2219097/1048576) (2228135/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4343/2048) (4519/1048576) (by norm_num) hx6
  have hc6 : (-5261990241/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-5188451399/10000000000) := cos_encl2 _ (4343/2048) (isub (-5261990241/10000000000) (-5188451399/10000000000) (imul_py (-5225245083/10000000000) (-5225196557/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-18372579/5000000000) (18372579/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (340145779/400000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (1068595207/1250000000) := sin_encl2 _ (4343/2048) (iadd (340145779/400000000) (1068595207/1250000000) (imul_nn (341046539/400000000) (266445083/312500000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-22519/10000000) (22519/10000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-121730513/625000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-946885601/5000000000) := imul_px (-121730513/625000000) (-946885601/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (775952003/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (791065809/2500000000) := imul_nn (775952003/2500000000) (791065809/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (6195892141/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (12609229563/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (10813460133/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (4378665657/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5701049/16777216) := rpow_mid 7 (by norm_num) rp72 rp73 h1 h2
  have hx7 : (2410263/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2419945/1048576) := imul_nn (2410263/1048576) (2419945/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4717/2048) (4841/1048576) (by norm_num) hx7
  have hc7 : (-840135629/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-6652357883/10000000000) := cos_encl2 _ (4717/2048) (isub (-840135629/1250000000) (-6652357883/10000000000) (imul_py (-6686757089/10000000000) (-3343342913/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-34327943/10000000000) (34327943/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (3702295703/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (7466412653/10000000000) := sin_encl2 _ (4717/2048) (iadd (3702295703/5000000000) (7466412653/10000000000) (imul_nn (929432801/1250000000) (7435541651/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-15435501/5000000000) (15435501/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-2283885187/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1113211783/5000000000) := imul_px (-2283885187/10000000000) (-1113211783/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (2478182487/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2537154221/10000000000) := imul_nn (2478182487/10000000000) (2537154221/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (2021579819/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (10382805997/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (24105102753/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (12215241253/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2647021/8388608) := rpow_mid 8 (by norm_num) rp74 rp75 h1 h2
  have hx8 : (2575659/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2586325/1048576) := imul_nn (2575659/1048576) (2586325/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (5041/2048) (5333/1048576) (by norm_num) hx8
  have hc8 : (-3903332233/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-309703623/400000000) := cos_encl2 _ (5041/2048) (isub (-3903332233/5000000000) (-309703623/400000000) (imul_py (-3887338899/5000000000) (-7774577243/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-7996667/2500000000) (7996667/2500000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (6249604779/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (1582192323/2500000000) := sin_encl2 _ (5041/2048) (iadd (6249604779/10000000000) (1582192323/2500000000) (imul_nn (1572286591/2500000000) (6289227707/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-7908317/2000000000) (7908317/2000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2463389013/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2403798137/10000000000) := imul_px (-2463389013/10000000000) (-2403798137/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (970139657/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1997039941/10000000000) := imul_nn (970139657/5000000000) (1997039941/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (3822255041/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (398950393/500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (26045382067/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (26427522447/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (619903/2097152) := rpow_mid 9 (by norm_num) rp76 rp77 h1 h2
  have hx9 : (2721475/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2732349/1048576) := imul_nn (2721475/1048576) (2732349/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (2663/1024) (5437/1048576) (by norm_num) hx9
  have hc9 : (-8598609943/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8545087983/10000000000) := cos_encl2 _ (2663/1024) (isub (-8598609943/10000000000) (-8545087983/10000000000) (imul_py (-8571906579/10000000000) (-8571791347/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-6675841/2500000000) (6675841/2500000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (5105476343/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (5194438429/10000000000) := sin_encl2 _ (2663/1024) (iadd (5105476343/10000000000) (5194438429/10000000000) (imul_nn (514992277/1000000000) (2574996001/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-44446427/10000000000) (44446427/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-127084353/500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1241437543/5000000000) := imul_px (-127084353/500000000) (-1241437543/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (1483455763/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (767719261/5000000000) := imul_nn (1483455763/10000000000) (767719261/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (2551411511/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2748066387/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (2752883783/1000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (27962960969/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4677703/16777216) := rpow_mid 10 (by norm_num) rp78 rp79 h1 h2
  have hx10 : (1425787/524288) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (1431685/524288) := imul_nn (1425787/524288) (1431685/524288) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5581/2048) (2949/524288) (by norm_num) hx10
  have hc10 : (-458394037/500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-2280556299/2500000000) := cos_encl2 _ (5581/2048) (isub (-458394037/500000000) (-2280556299/2500000000) (imul_py (-4572562651/5000000000) (-4572490317/5000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-11377719/5000000000) (11377719/5000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (1997036261/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (819402999/2000000000) := sin_encl2 _ (5581/2048) (iadd (1997036261/5000000000) (819402999/2000000000) (imul_nn (4045511759/10000000000) (2022787879/5000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-51439237/10000000000) (51439237/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-511224547/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-312255819/1250000000) := imul_px (-511224547/2000000000) (-312255819/1250000000) hp10 hc10 (by norm_num)
  have hi10 : (1093744001/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (142787541/1250000000) := imul_nn (1093744001/10000000000) (142787541/1250000000) hp10 hs10 (by norm_num)
  have hS10 : (2546700287/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1499043111/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (28622581831/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (29105261297/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (1109207/4194304) := rpow_mid 11 (by norm_num) rp80 rp81 h1 h2
  have hx11 : (2969595/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2981893/1048576) := imul_nn (2969595/1048576) (2981893/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (1453/512) (6149/1048576) (by norm_num) hx11
  have hc11 : (-1194987027/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-952465813/1000000000) := cos_encl2 _ (1453/512) (isub (-1194987027/1250000000) (-952465813/1000000000) (imul_py (-954235921/1000000000) (-149096799/156250000) pt27.1 hd11.1 (by norm_num)) (imul_px (-8768503/5000000000) (8768503/5000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (1467269691/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (3046506329/10000000000) := sin_encl2 _ (1453/512) (iadd (1467269691/5000000000) (3046506329/10000000000) (imul_nn (598099429/2000000000) (1495274283/5000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-55957763/10000000000) (55957763/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-1264083839/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-618024667/2500000000) := imul_px (-1264083839/5000000000) (-618024667/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (380825789/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (100708191/1250000000) := imul_nn (380825789/5000000000) (100708191/1250000000) hp11 hs11 (by norm_num)
  have hS11 : (18532609/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (262993777/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (29384233409/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1196437073/400000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2113887/8388608) := rpow_mid 12 (by norm_num) rp82 rp83 h1 h2
  have hx12 : (3077457/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (3090095/1048576) := imul_nn (3077457/1048576) (3090095/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (6023/2048) (6319/1048576) (by norm_num) hx12
  have hc12 : (-9811335349/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2446783257/2500000000) := cos_encl2 _ (6023/2048) (isub (-9811335349/10000000000) (-2446783257/2500000000) (imul_py (-9799323157/10000000000) (-489957261/500000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-375381/312500000) (375381/312500000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (241776959/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (513089641/2500000000) := sin_encl2 _ (6023/2048) (iadd (241776959/1250000000) (513089641/2500000000) (imul_nn (99663451/500000000) (15572697/78125000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-14763337/2500000000) (14763337/2500000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2472407133/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-302361027/1250000000) := imul_px (-2472407133/10000000000) (-302361027/1250000000) hp12 hc12 (by norm_num)
  have hi12 : (95608213/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (51718403/1000000000) := imul_nn (95608213/2000000000) (51718403/1000000000) hp12 hs12 (by norm_num)
  have hS12 : (-613468631/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-946450331/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (14931137237/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (6085622171/2000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4044173/16777216) := rpow_mid 13 (by norm_num) rp84 rp85 h1 h2
  have hx13 : (24817/8192) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (24919/8192) := imul_nn (24817/8192) (24919/8192) hT hL13 (by norm_num)
  have hd13 := dtrig _ (6217/2048) (51/8192) (by norm_num) hx13
  have hc13 : (-9950511017/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1987430239/2000000000) := cos_encl2 _ (6217/2048) (isub (-9950511017/10000000000) (-1987430239/2000000000) (imul_py (-4971963729/5000000000) (-4971867377/5000000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-6583559/10000000000) (6583559/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (124446619/1250000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (1119406997/10000000000) := sin_encl2 _ (6217/2048) (iadd (124446619/1250000000) (1119406997/10000000000) (imul_nn (1057479727/10000000000) (528750111/5000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-2476271/400000000) (2476271/400000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-1199292779/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-469568031/2000000000) := imul_px (-1199292779/5000000000) (-469568031/2000000000) hp13 hc13 (by norm_num)
  have hi13 : (235222963/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (269834731/10000000000) := imul_nn (235222963/10000000000) (269834731/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-2426230041/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-4240740817/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (30097497437/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (15348972793/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_nx (1855324107/10000000000) (2160861131/10000000000) hM hS13 (by norm_num)
  have e2 := imul_nn (35552668847/10000000000) (9101461211/2500000000) hT hI13 (by norm_num)
  have e3 := icmul (-15590806127/5000000000) (-6104384403/2000000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (62263807/100000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (201119599/250000000) := iadd (62263807/100000000) (201119599/250000000) (iadd (18703996477/5000000000) (1542668239/400000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-5754714379/10000000000) (-500937509/1000000000) hT hS13 (by norm_num)
  have f2 := imul_py (-6835089447/5000000000) (-1645956891/1250000000) hM hI13 (by norm_num)
  have f3 := icmul (3057898519/10000000000) (3507851503/10000000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (1952544623/5000000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (1120581057/2000000000) := isub (1952544623/5000000000) (1120581057/2000000000) (isub (7412940749/10000000000) (2165200951/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (62263807/100000000)^2 ≤ PRe 13 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1952544623/5000000000)^2 ≤ PIm 13 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 13 σ t (71/128) (9/16) (759/640) (4044173/16777216) (62263807/100000000) (1952544623/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx3 (σ t : ℝ) (h1 : (71/128) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (759/640) ≤ t) (h4 : t ≤ (381/320)) : ZC σ t := by
  refine ⟨13, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (759/640) ≤ t ∧ t ≤ (381/320) := ⟨h3, h4⟩
  have hM : (-57/128) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11422007/16777216) := rpow_mid 2 (by norm_num) rp62 rp63 h1 h2
  have hx2 : (107745/131072) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (108191/131072) := imul_nn (107745/131072) (108191/131072) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1687/2048) (223/131072) (by norm_num) hx2
  have hc2 : (1356479413/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (6807372099/10000000000) := cos_encl2 _ (1687/2048) (isub (1356479413/2000000000) (6807372099/10000000000) (imul_nn (424679979/625000000) (13589779/20000000) pt42.1 hd2.1 (by norm_num)) (imul_px (-12482599/10000000000) (12482599/10000000000) pt42.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (7325286273/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (7348417933/10000000000) := sin_encl2 _ (1687/2048) (iadd (7325286273/10000000000) (7348417933/10000000000) (imul_nn (7336846793/10000000000) (7336857413/10000000000) pt42.2 hd2.1 (by norm_num)) (imul_px (-289013/250000000) (289013/250000000) pt42.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1148137061/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (926898143/2000000000) := imul_nn (1148137061/2500000000) (926898143/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (4960153511/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1000567449/2000000000) := imul_nn (4960153511/10000000000) (1000567449/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (3648137061/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (2926898143/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4960153511/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1000567449/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (1140189/2097152) := rpow_mid 3 (by norm_num) rp64 rp65 h1 h2
  have hx3 : (683087/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (686001/524288) := imul_nn (683087/524288) (686001/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1337/1024) (1457/524288) (by norm_num) hx3
  have hc3 : (2593539987/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2647188157/10000000000) := cos_encl2 _ (1337/1024) (isub (2593539987/10000000000) (2647188157/10000000000) (imul_nn (655089753/2500000000) (655092283/2500000000) pt43.1 hd3.1 (by norm_num)) (imul_px (-1072761/400000000) (1072761/400000000) pt43.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (482162961/500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9657860537/10000000000) := sin_encl2 _ (1337/1024) (iadd (482162961/500000000) (9657860537/10000000000) (imul_nn (1930108249/2000000000) (603161157/625000000) pt43.2 hd3.1 (by norm_num)) (imul_px (-291281/400000000) (291281/400000000) pt43.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (279603199/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (359808781/2500000000) := imul_nn (279603199/2000000000) (359808781/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (649760111/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5250828909/10000000000) := imul_nn (649760111/1250000000) (5250828909/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (15990564239/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16073725839/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (10158234399/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (5126833077/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7776155/16777216) := rpow_mid 4 (by norm_num) rp66 rp67 h1 h2
  have hx4 : (107745/65536) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (108191/65536) := imul_nn (107745/65536) (108191/65536) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1687/1024) (223/65536) (by norm_num) hx4
  have hc4 : (-199955623/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-731963751/10000000000) := cos_encl2 _ (1687/1024) (isub (-199955623/2500000000) (-731963751/10000000000) (imul_py (-765895339/10000000000) (-95736363/1250000000) pt44.1 hd4.1 (by norm_num)) (imul_px (-33927153/10000000000) (33927153/10000000000) pt44.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (1993592647/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9973233199/10000000000) := sin_encl2 _ (1687/1024) (iadd (1993592647/2000000000) (9973233199/10000000000) (imul_nn (1994113871/2000000000) (9970627079/10000000000) pt44.2 hd4.1 (by norm_num)) (imul_nx (-65153/250000000) (65153/250000000) pt44.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-92678423/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-10487711/312500000) := imul_px (-92678423/2500000000) (-10487711/312500000) hp4 hc4 (by norm_num)
  have hi4 : (4570329837/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (577817911/1250000000) := imul_nn (4570329837/10000000000) (577817911/1250000000) hp4 hs4 (by norm_num)
  have hS4 : (15619850547/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (15738119087/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3682141059/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7438104721/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6870845/16777216) := rpow_mid 5 (by norm_num) rp68 rp69 h1 h2
  have hx5 : (2001409/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2009599/1048576) := imul_nn (2001409/1048576) (2009599/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3917/2048) (4095/1048576) (by norm_num) hx5
  have hc5 : (-423580183/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1657514107/5000000000) := cos_encl2 _ (3917/2048) (isub (-423580183/1250000000) (-1657514107/5000000000) (imul_py (-167592381/500000000) (-1675911029/5000000000) pt45.1 hd5.1 (by norm_num)) (imul_px (-9198461/2500000000) (9198461/2500000000) pt45.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9408362357/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4717307061/5000000000) := sin_encl2 _ (3917/2048) (iadd (9408362357/10000000000) (4717307061/5000000000) (imul_nn (2355363079/2500000000) (9421524163/10000000000) pt45.2 hd5.1 (by norm_num)) (imul_nx (-13089959/10000000000) (13089959/10000000000) pt45.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-1387764827/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-13406531/100000000) := imul_px (-1387764827/10000000000) (-13406531/100000000) hp5 hc5 (by norm_num)
  have hi5 : (3804899793/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (193189893/500000000) := imul_nn (3804899793/10000000000) (193189893/500000000) hp5 hs5 (by norm_num)
  have hS5 : (355802143/250000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (14397465987/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (18533464029/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9370003651/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6209967/16777216) := rpow_mid 6 (by norm_num) rp70 rp71 h1 h2
  have hx6 : (1113849/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1118471/524288) := imul_nn (1113849/524288) (1118471/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (545/256) (2311/524288) (by norm_num) hx6
  have hc6 : (-5333228929/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-131459927/250000000) := cos_encl2 _ (545/256) (isub (-5333228929/10000000000) (-131459927/250000000) (imul_py (-5295838729/10000000000) (-66197341/125000000) pt46.1 hd6.1 (by norm_num)) (imul_px (-186951/50000000) (186951/50000000) pt46.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (1691829991/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4252959617/5000000000) := sin_encl2 _ (545/256) (iadd (1691829991/2000000000) (4252959617/5000000000) (imul_nn (8482493391/10000000000) (4241287899/5000000000) pt46.2 hd6.1 (by norm_num)) (imul_nx (-5835859/2500000000) (5835859/2500000000) pt46.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1974056701/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1919301193/10000000000) := imul_px (-1974056701/10000000000) (-1919301193/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (3087567629/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1574202709/5000000000) := imul_nn (3087567629/10000000000) (1574202709/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (12258029019/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (6239082397/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (10810515829/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (273605159/125000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5701049/16777216) := rpow_mid 7 (by norm_num) rp72 rp73 h1 h2
  have hx7 : (604957/262144) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (607459/262144) := imul_nn (604957/262144) (607459/262144) hT hL7 (by norm_num)
  have hd7 := dtrig _ (37/16) (1251/262144) (by norm_num) hx7
  have hc7 : (-6790636639/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1680046817/2500000000) := cos_encl2 _ (37/16) (isub (-6790636639/10000000000) (-1680046817/2500000000) (imul_py (-422215651/625000000) (-6755373491/10000000000) pt47.1 hd7.1 (by norm_num)) (imul_px (-35186223/10000000000) (35186223/10000000000) pt47.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (7340864987/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (3702712741/5000000000) := sin_encl2 _ (37/16) (iadd (7340864987/10000000000) (3702712741/5000000000) (imul_nn (1474620651/2000000000) (3686593607/5000000000) pt47.2 hd7.1 (by norm_num)) (imul_nx (-8059567/2500000000) (8059567/2500000000) pt47.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-46150389/200000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-2249124831/10000000000) := imul_px (-46150389/200000000) (-2249124831/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (245685441/1000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (314553779/1250000000) := imul_nn (245685441/1000000000) (314553779/1250000000) hp7 hs7 (by norm_num)
  have hS7 : (9950509569/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (10229039963/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (6019471517/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3050605369/1250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2647021/8388608) := rpow_mid 8 (by norm_num) rp74 rp75 h1 h2
  have hx8 : (323235/131072) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (324573/131072) := imul_nn (323235/131072) (324573/131072) hT hL8 (by norm_num)
  have hd8 := dtrig _ (5061/2048) (669/131072) (by norm_num) hx8
  have hc8 : (-3933717959/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1950977673/2500000000) := cos_encl2 _ (5061/2048) (isub (-3933717959/5000000000) (-1950977673/2500000000) (imul_py (-7835724339/10000000000) (-7835622271/10000000000) pt48.1 hd8.1 (by norm_num)) (imul_px (-31711579/10000000000) (31711579/10000000000) pt48.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3086464729/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (78162481/125000000) := sin_encl2 _ (5061/2048) (iadd (3086464729/5000000000) (78162481/125000000) (imul_nn (388307719/625000000) (3106502217/5000000000) pt48.2 hd8.1 (by norm_num)) (imul_nx (-19997023/5000000000) (19997023/5000000000) pt48.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1241282707/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1211417923/5000000000) := imul_px (-1241282707/5000000000) (-1211417923/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (958237181/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (3946261/20000000) := imul_nn (958237181/5000000000) (3946261/20000000) hp8 hs8 (by norm_num)
  have hS8 : (1493588831/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (7806204117/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2599436043/1000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (6594493363/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (619903/2097152) := rpow_mid 9 (by norm_num) rp76 rp77 h1 h2
  have hx9 : (2732179/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2743149/1048576) := imul_nn (2732179/1048576) (2743149/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5347/2048) (5485/1048576) (by norm_num) hx9
  have hc9 : (-8650740487/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8597666633/10000000000) := cos_encl2 _ (5347/2048) (isub (-8650740487/10000000000) (-8597666633/10000000000) (imul_py (-2156065639/2500000000) (-2156036141/2500000000) pt49.1 hd9.1 (by norm_num)) (imul_px (-26477931/10000000000) (26477931/10000000000) pt49.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (627080667/1250000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (5106939963/10000000000) := sin_encl2 _ (5347/2048) (iadd (627080667/1250000000) (5106939963/10000000000) (imul_nn (5061758023/10000000000) (1265456819/2500000000) pt49.2 hd9.1 (by norm_num)) (imul_nx (-45112687/10000000000) (45112687/10000000000) pt49.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-319637059/1250000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1249076213/5000000000) := imul_px (-319637059/1250000000) (-1249076213/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (364411219/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (754787303/5000000000) := imul_nn (364411219/2500000000) (754787303/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (4910847683/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (5308051691/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (13726002653/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (13943774029/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4677703/16777216) := rpow_mid 10 (by norm_num) rp78 rp79 h1 h2
  have hx10 : (2863369/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2875127/1048576) := imul_nn (2863369/1048576) (2875127/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (1401/512) (5879/1048576) (by norm_num) hx10
  have hc10 : (-9212086247/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-4583866013/5000000000) := cos_encl2 _ (1401/512) (isub (-9212086247/10000000000) (-4583866013/5000000000) (imul_py (-4594990679/5000000000) (-1837967383/2000000000) pt50.1 hd10.1 (by norm_num)) (imul_px (-22104889/10000000000) (22104889/10000000000) pt50.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (778206353/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (124816993/312500000) := sin_encl2 _ (1401/512) (iadd (778206353/2000000000) (124816993/312500000) (imul_nn (1971278393/5000000000) (788523751/2000000000) pt50.2 hd10.1 (by norm_num)) (imul_nx (-51525021/10000000000) (51525021/10000000000) pt50.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2568447797/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-39226691/156250000) := imul_px (-2568447797/10000000000) (-39226691/156250000) hp10 hc10 (by norm_num)
  have hi10 : (213105427/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1113618513/10000000000) := imul_nn (213105427/2000000000) (1113618513/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (1171199943/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2797543467/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (28517532441/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (29001166571/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (1109207/4194304) := rpow_mid 11 (by norm_num) rp80 rp81 h1 h2
  have hx11 : (745473/262144) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (748543/262144) := imul_nn (745473/262144) (748543/262144) hT hL11 (by norm_num)
  have hd11 := dtrig _ (1459/512) (1535/262144) (by norm_num) hx11
  have hc11 : (-9593604039/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4779864573/5000000000) := cos_encl2 _ (1459/512) (isub (-9593604039/10000000000) (-4779864573/5000000000) (imul_py (-2394187171/2500000000) (-9576584501/10000000000) pt51.1 hd11.1 (by norm_num)) (imul_px (-3371071/2000000000) (3371071/2000000000) pt51.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (2822394681/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2934598491/10000000000) := sin_encl2 _ (1459/512) (iadd (2822394681/10000000000) (2934598491/10000000000) (imul_nn (2878471911/10000000000) (2878521261/10000000000) pt51.2 hd11.1 (by norm_num)) (imul_nx (-5607723/1000000000) (5607723/1000000000) pt51.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2537081899/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2481201253/10000000000) := imul_px (-2537081899/10000000000) (-2481201253/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (732544731/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (776070879/10000000000) := imul_nn (732544731/10000000000) (776070879/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (-194682013/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (158171107/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (7312519293/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (595544749/200000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2113887/8388608) := rpow_mid 12 (by norm_num) rp82 rp83 h1 h2
  have hx12 : (3089819/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (3102309/1048576) := imul_nn (3089819/1048576) (3102309/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (6047/2048) (6245/1048576) (by norm_num) hx12
  have hc12 : (-9833195603/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9810647819/10000000000) := cos_encl2 _ (6047/2048) (isub (-9833195603/10000000000) (-9810647819/10000000000) (imul_py (-9822008809/10000000000) (-9821834613/10000000000) pt52.1 hd12.1 (by norm_num)) (imul_px (-5593397/5000000000) (5593397/5000000000) pt52.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (363960989/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1936832059/10000000000) := sin_encl2 _ (6047/2048) (iadd (363960989/2000000000) (1936832059/10000000000) (imul_nn (375660369/2000000000) (1878335159/10000000000) pt52.2 hd12.1 (by norm_num)) (imul_nx (-584969/100000000) (584969/100000000) pt52.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2477915807/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-606174973/2500000000) := imul_px (-2477915807/10000000000) (-606174973/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (449764473/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (122017983/2500000000) := imul_nn (449764473/10000000000) (122017983/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (-133629891/500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-1054178839/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (5939968329/2000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (15132654691/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4044173/16777216) := rpow_mid 13 (by norm_num) rp84 rp85 h1 h2
  have hx13 : (3189569/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3202239/1048576) := imul_nn (3189569/1048576) (3202239/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (3121/1024) (6335/1048576) (by norm_num) hx13
  have hc13 : (-2490437577/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4975129201/5000000000) := cos_encl2 _ (3121/1024) (isub (-2490437577/2500000000) (-4975129201/5000000000) (imul_py (-1991219041/2000000000) (-1991182701/2000000000) pt53.1 hd13.1 (by norm_num)) (imul_px (-5655103/10000000000) (5655103/10000000000) pt53.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (175174303/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (996188631/10000000000) := sin_encl2 _ (3121/1024) (iadd (175174303/2000000000) (996188631/10000000000) (imul_nn (936021531/10000000000) (187207723/2000000000) pt53.2 hd13.1 (by norm_num)) (imul_nx (-234961/39062500) (234961/39062500) pt53.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-1200647403/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2350936981/10000000000) := imul_px (-1200647403/5000000000) (-2350936981/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (12933827/625000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (240132759/10000000000) := imul_nn (12933827/625000000) (240132759/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-2536946313/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-4459294659/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (29906782877/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (30505442141/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_nx (1950941413/10000000000) (2259467811/10000000000) hM hS13 (by norm_num)
  have e2 := imul_nn (17733787659/5000000000) (726410841/200000000) hT hI13 (by norm_num)
  have e3 := icmul (-15608416239/5000000000) (-30562180753/10000000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (6201684253/10000000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (2004457277/2500000000) := iadd (6201684253/10000000000) (2004457277/2500000000) (iadd (37418516731/10000000000) (38580009861/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-377568963/625000000) (-5288444759/10000000000) hT hS13 (by norm_num)
  have f2 := imul_py (-849028419/625000000) (-3271054377/2500000000) hM hI13 (by norm_num)
  have f3 := icmul (168139751/625000000) (3121725867/10000000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (3921388233/10000000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (5605773929/10000000000) := isub (3921388233/10000000000) (5605773929/10000000000) (isub (70431141/100000000) (1659201989/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6201684253/10000000000)^2 ≤ PRe 13 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3921388233/10000000000)^2 ≤ PIm 13 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 13 σ t (71/128) (9/16) (381/320) (4044173/16777216) (6201684253/10000000000) (3921388233/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx4 (σ t : ℝ) (h1 : (35/64) ≤ σ) (h2 : σ ≤ (71/128)) (h3 : (381/320) ≤ t) (h4 : t ≤ (153/128)) : ZC σ t := by
  refine ⟨18, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (381/320) ≤ t ∧ t ≤ (153/128) := ⟨h3, h4⟩
  have hM : (-29/64) ≤ σ - 1 ∧ σ - 1 ≤ (-57/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5711001/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11484027/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (864857/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (868775/1048576) := imul_nn (864857/1048576) (868775/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1693/2048) (1959/1048576) (by norm_num) hx2
  have hc2 : (6759609647/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (6787109873/10000000000) := cos_encl2 _ (1693/2048) (isub (6759609647/10000000000) (6787109873/10000000000) (imul_nn (6773353849/10000000000) (6773365671/10000000000) pt86.1 hd2.1 (by norm_num)) (imul_px (-6872101/5000000000) (6872101/5000000000) pt86.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3672032817/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (921173391/1250000000) := sin_encl2 _ (1693/2048) (iadd (3672032817/5000000000) (921173391/1250000000) (imul_nn (7356719961/10000000000) (7356732801/10000000000) pt86.2 hd2.1 (by norm_num)) (imul_px (-12654327/10000000000) (12654327/10000000000) pt86.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4601971799/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4645785871/10000000000) := imul_nn (4601971799/10000000000) (4645785871/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (499987199/1000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2522177719/5000000000) := imul_nn (499987199/1000000000) (2522177719/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (14601971799/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14645785871/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (499987199/1000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2522177719/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9121507/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4600069/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1371441/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1376975/1048576) := imul_nn (1371441/1048576) (1376975/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (671/512) (2767/1048576) (by norm_num) hx3
  have hc3 : (2547707587/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1299357843/5000000000) := cos_encl2 _ (671/512) (isub (2547707587/10000000000) (1299357843/5000000000) (imul_nn (643301789/2500000000) (2573216117/10000000000) pt87.1 hd3.1 (by norm_num)) (imul_px (-25499569/10000000000) (25499569/10000000000) pt87.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1207054287/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2417512109/2500000000) := sin_encl2 _ (671/512) (iadd (1207054287/1250000000) (2417512109/2500000000) (imul_nn (9663224543/10000000000) (9663258189/10000000000) pt87.2 hd3.1 (by norm_num)) (imul_px (-6790247/10000000000) (6790247/10000000000) pt87.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1385148321/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1425060209/10000000000) := imul_nn (1385148321/10000000000) (1425060209/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1050010121/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5302773719/10000000000) := imul_nn (1050010121/2000000000) (5302773719/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (399678003/250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (25110697/15625000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2049984519/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10347129157/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3888075/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7860831/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (865367/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (868777/524288) := imul_nn (865367/524288) (868777/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3387/2048) (1705/524288) (by norm_num) hx4
  have hc4 : (-215394477/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-398378451/5000000000) := cos_encl2 _ (3387/2048) (isub (-215394477/2500000000) (-398378451/5000000000) (imul_py (-414584799/5000000000) (-207291303/2500000000) pt88.1 hd4.1 (by norm_num)) (imul_px (-3240831/1000000000) (3240831/1000000000) pt88.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4981407709/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2492065271/2500000000) := sin_encl2 _ (3387/2048) (iadd (4981407709/5000000000) (2492065271/2500000000) (imul_nn (4982755951/5000000000) (49827823/50000000) pt88.2 hd4.1 (by norm_num)) (imul_nx (-674121/2500000000) (674121/2500000000) pt88.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-403685471/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-46161571/1250000000) := imul_px (-403685471/10000000000) (-46161571/1250000000) hp4 hc4 (by norm_num)
  have hi4 : (4617711729/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2335274689/5000000000) := imul_nn (4617711729/10000000000) (2335274689/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (15583434649/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1962694189/1250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3716908581/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3003535707/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (858855/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3478891/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (2009137/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2017231/1048576) := imul_nn (2009137/1048576) (2017231/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (983/512) (4047/1048576) (by norm_num) hx5
  have hc5 : (-3457029241/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-423058761/1250000000) := cos_encl2 _ (983/512) (isub (-3457029241/10000000000) (-423058761/1250000000) (imul_py (-855190601/2500000000) (-136829477/400000000) pt89.1 hd5.1 (by norm_num)) (imul_px (-36266837/10000000000) (36266837/10000000000) pt89.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2345862381/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4704962257/5000000000) := sin_encl2 _ (983/512) (iadd (2345862381/2500000000) (4704962257/5000000000) (imul_nn (375866081/400000000) (9396722013/10000000000) pt89.2 hd5.1 (by norm_num)) (imul_nx (-13202501/10000000000) (13202501/10000000000) pt89.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-143368577/1000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-173256937/1250000000) := imul_px (-143368577/1000000000) (-173256937/1250000000) hp5 hc5 (by norm_num)
  have hi5 : (1921420703/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (3902447427/10000000000) := imul_nn (1921420703/5000000000) (3902447427/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (14149748879/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (447359313/312500000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1871047573/1000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9460062981/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3104981/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3148753/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (2236941/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2246131/1048576) := imul_nn (2236941/1048576) (2246131/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (2189/1024) (4595/1048576) (by norm_num) hx6
  have hc6 : (-1351788373/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1333292293/2500000000) := cos_encl2 _ (2189/1024) (isub (-1351788373/2500000000) (-1333292293/2500000000) (imul_py (-2685093557/5000000000) (-107402711/200000000) pt90.1 hd6.1 (by norm_num)) (imul_px (-18483189/5000000000) (18483189/5000000000) pt90.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4206044719/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (8459236189/10000000000) := sin_encl2 _ (2189/1024) (iadd (4206044719/5000000000) (8459236189/10000000000) (imul_nn (1687124463/2000000000) (527231457/625000000) pt90.2 hd6.1 (by norm_num)) (imul_nx (-23532877/10000000000) (23532877/10000000000) pt90.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-2029632423/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1974032991/10000000000) := imul_px (-2029632423/10000000000) (-1974032991/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (19460453/62500000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (79381601/250000000) := imul_nn (19460453/62500000) (79381601/250000000) hp6 hs6 (by norm_num)
  have hS6 : (1515014557/1250000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (493658601/400000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (2182414821/1000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (11047695001/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1425261/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5788381/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (1214569/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1219479/524288) := imul_nn (1214569/524288) (1219479/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2377/1024) (2455/524288) (by norm_num) hx7
  have hc7 : (-1370847593/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1357134279/2000000000) := cos_encl2 _ (2377/1024) (isub (-1370847593/2000000000) (-1357134279/2000000000) (imul_py (-1363998413/2000000000) (-1363983459/2000000000) pt91.1 hd7.1 (by norm_num)) (imul_px (-342459/100000000) (342459/100000000) pt91.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (1820378513/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (459091501/625000000) := sin_encl2 _ (2377/1024) (iadd (1820378513/2500000000) (459091501/625000000) (imul_nn (457090559/625000000) (1828382281/2500000000) pt91.2 hd7.1 (by norm_num)) (imul_nx (-7983723/2500000000) (7983723/2500000000) pt91.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1182405377/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-144114387/625000000) := imul_px (-1182405377/5000000000) (-144114387/625000000) hp7 hc7 (by norm_num)
  have hi7 : (1237160921/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (633572703/2500000000) := imul_nn (1237160921/5000000000) (633572703/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (4877652851/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (10035634833/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (6074617513/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (12314840407/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5294037/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5380749/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (2595597/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2606323/1048576) := imul_nn (2595597/1048576) (2606323/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (635/256) (5363/1048576) (by norm_num) hx8
  have hc8 : (-7924430077/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-982689957/1250000000) := cos_encl2 _ (635/256) (isub (-7924430077/10000000000) (-982689957/1250000000) (imul_py (-1578605297/2000000000) (-493307703/625000000) pt92.1 hd8.1 (by norm_num)) (imul_px (-3925449/1250000000) (3925449/1250000000) pt92.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (6099593767/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (3090206359/5000000000) := sin_encl2 _ (635/256) (iadd (6099593767/10000000000) (3090206359/5000000000) (imul_nn (383747693/625000000) (6140043397/10000000000) pt92.2 hd8.1 (by norm_num)) (imul_nx (-40369321/10000000000) (40369321/10000000000) pt92.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-317688057/1250000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2480696197/10000000000) := imul_px (-317688057/1250000000) (-2480696197/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (1924721901/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1982167337/10000000000) := imul_nn (1924721901/10000000000) (1982167337/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (3606900623/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1888734659/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (26223191953/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (26611848151/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4959219/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (157659/524288) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (2742883/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2753949/1048576) := imul_nn (2742883/1048576) (2753949/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (671/256) (5533/1048576) (by norm_num) hx9
  have hc9 : (-8701953383/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1729869873/2000000000) := cos_encl2 _ (671/256) (isub (-8701953383/10000000000) (-1729869873/2000000000) (imul_py (-1735142353/2000000000) (-8675590983/10000000000) pt93.1 hd9.1 (by norm_num)) (imul_px (-13120809/5000000000) (13120809/5000000000) pt93.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (98545643/200000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (313681831/625000000) := sin_encl2 _ (671/256) (iadd (98545643/200000000) (313681831/625000000) (imul_nn (994612221/2000000000) (4973130341/10000000000) pt93.2 hd9.1 (by norm_num)) (imul_nx (-9155791/2000000000) (9155791/2000000000) pt93.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2616770303/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-39948167/156250000) := imul_px (-2616770303/10000000000) (-39948167/156250000) hp9 hc9 (by norm_num)
  have hi9 : (11378653/78125000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (754619809/5000000000) := imul_nn (11378653/78125000) (754619809/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (4597030943/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1249563987/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (27679659537/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (28121087769/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2338849/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4762611/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (2874687/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2886337/1048576) := imul_nn (2874687/1048576) (2886337/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (2813/1024) (5825/1048576) (by norm_num) hx10
  have hc10 : (-2313288713/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-368412321/400000000) := cos_encl2 _ (2813/1024) (isub (-2313288713/2500000000) (-368412321/400000000) (imul_py (-4615901331/5000000000) (-1846332043/2000000000) pt94.1 hd10.1 (by norm_num)) (imul_px (-2135219/1000000000) (2135219/1000000000) pt94.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (3792329289/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (15579827/40000000) := sin_encl2 _ (2813/1024) (iadd (3792329289/10000000000) (15579827/40000000) (imul_nn (768722673/2000000000) (1921836337/5000000000) pt94.2 hd10.1 (by norm_num)) (imul_nx (-12821019/2500000000) (12821019/2500000000) pt94.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-1313363823/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-128397463/500000000) := imul_px (-1313363823/5000000000) (-128397463/500000000) hp10 hc10 (by norm_num)
  have hi10 : (528674457/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (138209491/1250000000) := imul_nn (528674457/5000000000) (138209491/1250000000) hp10 hs10 (by norm_num)
  have hS10 : (1970303297/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (18986771/78125000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (28737008451/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (29226763697/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4436823/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4520729/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (1496839/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1502969/524288) := imul_nn (1496839/524288) (1502969/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5859/2048) (3065/524288) (by norm_num) hx11
  have hc11 : (-1203083667/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-9592108929/10000000000) := cos_encl2 _ (5859/2048) (isub (-1203083667/1250000000) (-9592108929/10000000000) (imul_py (-2402117807/2500000000) (-9608307037/10000000000) pt95.1 hd11.1 (by norm_num)) (imul_px (-4049527/2500000000) (4049527/2500000000) pt95.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (2714571923/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (706740493/2500000000) := sin_encl2 _ (5859/2048) (iadd (2714571923/10000000000) (706740493/2500000000) (imul_nn (2770743273/10000000000) (1385395311/5000000000) pt95.2 hd11.1 (by norm_num)) (imul_nx (-1123427/200000000) (1123427/200000000) pt95.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-518685839/2000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2536683649/10000000000) := imul_px (-518685839/2000000000) (-2536683649/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (35894141/500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (761743127/10000000000) := imul_nn (35894141/500000000) (761743127/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (-311562949/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (-106376961/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (29454891271/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3748563353/1250000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4227769/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4310651/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (3102181/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (3114523/1048576) := imul_nn (3102181/1048576) (3114523/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (6071/2048) (6171/1048576) (by norm_num) hx12
  have hc12 : (-4926860867/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4916399531/5000000000) := cos_encl2 _ (6071/2048) (isub (-4926860867/5000000000) (-4916399531/5000000000) (imul_py (-9843345629/10000000000) (-9843175167/10000000000) pt96.1 hd12.1 (by norm_num)) (imul_px (-2075221/2000000000) (2075221/2000000000) pt96.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (426286827/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (910518233/5000000000) := sin_encl2 _ (6071/2048) (iadd (426286827/2500000000) (910518233/5000000000) (imul_nn (88153831/500000000) (881553577/5000000000) pt96.2 hd12.1 (by norm_num)) (imul_nx (-1810291/312500000) (1810291/312500000) pt96.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-632941059/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2477812949/10000000000) := imul_px (-632941059/2500000000) (-2477812949/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (13427751/312500000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (1462149/31250000) := imul_nn (13427751/312500000) (1462149/31250000) hp12 hs12 (by norm_num)
  have hS12 : (-1577445067/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-258418991/1000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (29884579303/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3807049313/1250000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (505521/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2063015/8388608) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (1601119/524288) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1607585/524288) := imul_nn (1601119/524288) (1607585/524288) hT hL13 (by norm_num)
  have hd13 := dtrig _ (6267/2048) (3233/524288) (by norm_num) hx13
  have hc13 : (-9971801591/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1992313541/2000000000) := cos_encl2 _ (6267/2048) (isub (-9971801591/10000000000) (-1992313541/2000000000) (imul_py (-2491694849/2500000000) (-99665899/100000000) pt97.1 hd13.1 (by norm_num)) (imul_px (-1004439/2000000000) (1004439/2000000000) pt97.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (150592463/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (875897257/10000000000) := sin_encl2 _ (6267/2048) (iadd (150592463/2000000000) (875897257/10000000000) (imul_nn (814422043/10000000000) (814437529/10000000000) pt97.2 hd13.1 (by norm_num)) (imul_nx (-3841233/625000000) (3841233/625000000) pt97.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-98094827/400000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2401247819/10000000000) := imul_px (-98094827/400000000) (-2401247819/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (181502467/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (215409897/10000000000) := imul_nn (181502467/10000000000) (215409897/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-5607260809/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-4985437729/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (3006608177/1000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (30671804401/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (242581/1048576) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1981077/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14 : (3294759/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3307993/1048576) := imul_nn (3294759/1048576) (3307993/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (403/128) (6617/1048576) (by norm_num) hx14
  have hc14 : (-10000197681/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1249891837/1250000000) := cos_encl2 _ (403/128) (isub (-10000197681/10000000000) (-1249891837/1250000000) (imul_py (-4999882871/5000000000) (-1999913327/2000000000) pt98.1 hd14.1 (by norm_num)) (imul_nx (-431939/10000000000) (431939/10000000000) pt98.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (-65775541/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-2671707/5000000000) := sin_encl2 _ (403/128) (iadd (-65775541/5000000000) (-2671707/5000000000) (imul_py (-6844793/1000000000) (-34223283/5000000000) pt98.2 hd14.1 (by norm_num)) (imul_nx (-3943947/625000000) (3943947/625000000) pt98.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-2361674503/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-2313232511/10000000000) := imul_px (-2361674503/10000000000) (-2313232511/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-3106747/1000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-618081/5000000000) := imul_px (-3106747/1000000000) (-618081/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-498058457/625000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-45616689/62500000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (300350143/100000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (30670568239/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3735567/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1907723/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15 : (1690289/524288) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1697103/524288) := imul_nn (1690289/524288) (1697103/524288) hT hL15 (by norm_num)
  have hd15 := dtrig _ (827/256) (3407/524288) (by norm_num) hx15
  have hc15 : (-622893691/625000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-995455301/1000000000) := cos_encl2 _ (827/256) (isub (-622893691/625000000) (-995455301/1000000000) (imul_py (-2490132797/2500000000) (-4980160439/5000000000) pt99.1 hd15.1 (by norm_num)) (imul_nx (-1441967/2500000000) (1441967/2500000000) pt99.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (-476159133/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-3291383/40000000) := sin_encl2 _ (827/256) (iadd (-476159133/5000000000) (-3291383/40000000) (imul_py (-887591379/10000000000) (-887572637/10000000000) pt99.2 hd15.1 (by norm_num)) (imul_nx (-64726887/10000000000) (64726887/10000000000) pt99.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-283314853/1250000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-2216452343/10000000000) := imul_px (-283314853/1250000000) (-2216452343/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-43314921/2000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-45803121/2500000000) := imul_px (-43314921/2000000000) (-45803121/2500000000) hp15 hs15 (by norm_num)
  have hS15 : (-1279431767/1250000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-9515122583/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (5963687939/2000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (6097471151/2000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3604203/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1841565/8388608) := rpow_mid 16 (by norm_num) rp57 rp58 h1 h2
  have hx16 : (865367/262144) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (868777/262144) := imul_nn (865367/262144) (868777/262144) hT hL16 (by norm_num)
  have hd16 := dtrig _ (3387/1024) (1705/262144) (by norm_num) hx16
  have hc16 : (-197464887/200000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-1970307631/2000000000) := cos_encl2 _ (3387/1024) (isub (-197464887/200000000) (-1970307631/2000000000) (imul_py (-2465623889/2500000000) (-9862286949/10000000000) pt100.1 hd16.1 (by norm_num)) (imul_nx (-5374397/5000000000) (5374397/5000000000) pt100.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-1716774889/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-397111857/2500000000) := sin_encl2 _ (3387/1024) (iadd (-1716774889/10000000000) (-397111857/2500000000) (imul_py (-1652628637/10000000000) (-20657421/125000000) pt100.2 hd16.1 (by norm_num)) (imul_nx (-16036563/2500000000) (16036563/2500000000) pt100.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-541872419/2500000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-1058189373/5000000000) := imul_px (-541872419/2500000000) (-1058189373/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (-188443217/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-21327611/625000000) := imul_px (-188443217/5000000000) (-21327611/625000000) hp16 hs16 (by norm_num)
  have hS16 : (-3100735953/2500000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-11631501329/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (29441553261/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (30146113979/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3485017/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1781511/8388608) := rpow_mid 17 (by norm_num) rp60 rp61 h1 h2
  have hx17 : (1768523/524288) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (1775541/524288) := imul_nn (1768523/524288) (1775541/524288) hT hL17 (by norm_num)
  have hd17 := dtrig _ (3461/1024) (3509/524288) (by norm_num) hx17
  have hc17 : (-9733227871/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-9701414253/10000000000) := cos_encl2 _ (3461/1024) (isub (-9733227871/10000000000) (-9701414253/10000000000) (imul_py (-1943485977/2000000000) (-9717212239/10000000000) pt101.1 hd17.1 (by norm_num)) (imul_nx (-7898993/5000000000) (7898993/5000000000) pt101.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-606363029/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-2295323939/10000000000) := sin_encl2 _ (3461/1024) (iadd (-606363029/2500000000) (-2295323939/10000000000) (imul_py (-1180207231/5000000000) (-2360361593/10000000000) pt101.2 hd17.1 (by norm_num)) (imul_nx (-32518827/5000000000) (32518827/5000000000) pt101.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-4134143/20000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-125950551/625000000) := imul_px (-4134143/20000000) (-125950551/625000000) hp17 hc17 (by norm_num)
  have hi17 : (-12877493/250000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-238396017/5000000000) := imul_px (-12877493/250000000) (-238396017/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (-904375957/625000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-2729342029/2000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (28926453541/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (5933864389/2000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (1688129/8388608) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1726685/8388608) := rpow_mid 18 (by norm_num) rp103 rp104 h1 h2
  have hx18 : (3608515/1048576) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (3622973/1048576) := imul_nn (3608515/1048576) (3622973/1048576) hT hL18 (by norm_num)
  have hd18 := dtrig _ (3531/1024) (7229/1048576) (by norm_num) hx18
  have hc18 : (-1910862821/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-2378116391/2500000000) := cos_encl2 _ (3531/1024) (isub (-1910862821/2000000000) (-2378116391/2500000000) (imul_py (-4766751557/5000000000) (-1906655311/2000000000) pt102.1 hd18.1 (by norm_num)) (imul_nx (-20810991/10000000000) (20810991/10000000000) pt102.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-771096681/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-738216229/2500000000) := sin_encl2 _ (3531/1024) (iadd (-771096681/2500000000) (-738216229/2500000000) (imul_py (-3018661689/10000000000) (-3018589951/10000000000) pt102.2 hd18.1 (by norm_num)) (imul_nx (-13145007/2000000000) (13145007/2000000000) pt102.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-983315161/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-478573709/2500000000) := imul_px (-983315161/5000000000) (-478573709/2500000000) hp18 hc18 (by norm_num)
  have hi18 : (-317440289/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-1856989/31250000) := imul_px (-317440289/5000000000) (-1856989/31250000) hp18 hs18 (by norm_num)
  have hS18 : (-8218322817/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-15561004981/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (28291572963/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (5815017093/2000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have e1 := imul_nx (692951003/1000000000) (7447855053/10000000000) hM hS18 (by norm_num)
  have e2 := imul_nn (33684654059/10000000000) (6950762619/2000000000) hT hI18 (by norm_num)
  have e3 := icmul (-8849836449/2500000000) (-4307163381/1250000000) (((18:ℕ)):ℝ) (by positivity) hr18 (by norm_num)
  have hPR : (5214818293/10000000000) ≤ PRe 18 σ t ∧ PRe 18 σ t ≤ (77443611/100000000) := iadd (5214818293/10000000000) (77443611/100000000) (iadd (40614164089/10000000000) (10550417037/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-3929385597/2000000000) (-3705464311/2000000000) hT hS18 (by norm_num)
  have f2 := imul_py (-6587324051/5000000000) (-2519718217/2000000000) hM hI18 (by norm_num)
  have f3 := icmul (-2856962601/2500000000) (-16712901/15625000) (((18:ℕ)):ℝ) (by positivity) hi18 (by norm_num)
  have hPI : (182395987/500000000) ≤ PIm 18 σ t ∧ PIm 18 σ t ≤ (6075176951/10000000000) := isub (182395987/500000000) (6075176951/10000000000) (isub (-70483369/100000000) (-5352673453/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (5214818293/10000000000)^2 ≤ PRe 18 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (182395987/500000000)^2 ≤ PIm 18 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 18 σ t (35/64) (71/128) (153/128) (1726685/8388608) (5214818293/10000000000) (182395987/500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp18.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx5 (σ t : ℝ) (h1 : (35/64) ≤ σ) (h2 : σ ≤ (71/128)) (h3 : (153/128) ≤ t) (h4 : t ≤ (6/5)) : ZC σ t := by
  refine ⟨20, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (153/128) ≤ t ∧ t ≤ (6/5) := ⟨h3, h4⟩
  have hM : (-29/64) ≤ σ - 1 ∧ σ - 1 ≤ (-57/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5711001/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11484027/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (868619/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (872181/1048576) := imul_nn (868619/1048576) (872181/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (425/512) (1781/1048576) (by norm_num) hx2
  have hc2 : (6735636721/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (845089461/1250000000) := cos_encl2 _ (425/512) (isub (6735636721/10000000000) (845089461/1250000000) (imul_nn (6748171337/10000000000) (421761317/625000000) pt105.1 hd2.1 (by norm_num)) (imul_px (-1566827/1250000000) (1566827/1250000000) pt105.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1473673709/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (7391302681/10000000000) := sin_encl2 _ (425/512) (iadd (1473673709/2000000000) (7391302681/10000000000) (imul_nn (737983029/1000000000) (922480117/1250000000) pt105.2 hd2.1 (by norm_num)) (imul_px (-2292349/2000000000) (2292349/2000000000) pt105.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2292825463/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (925543803/2000000000) := imul_nn (2292825463/5000000000) (925543803/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (2508208759/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (5059356663/10000000000) := imul_nn (2508208759/5000000000) (5059356663/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (7292825463/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (2925543803/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2508208759/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (5059356663/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9121507/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4600069/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (688487/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (691353/524288) := imul_nn (688487/524288) (691353/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2695/2048) (1433/524288) (by norm_num) hx3
  have hc3 : (2494818257/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (636931573/2500000000) := cos_encl2 _ (2695/2048) (isub (2494818257/10000000000) (636931573/2500000000) (imul_nn (504253513/2000000000) (315159623/1250000000) pt106.1 hd3.1 (by norm_num)) (imul_px (-6612327/2500000000) (6612327/2500000000) pt106.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4835006171/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4841915477/5000000000) := sin_encl2 _ (2695/2048) (iadd (4835006171/5000000000) (4841915477/5000000000) (imul_nn (4838451787/5000000000) (4838469861/5000000000) pt106.2 hd3.1 (by norm_num)) (imul_px (-215351/312500000) (215351/312500000) pt106.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1356393229/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (698549553/5000000000) := imul_nn (1356393229/10000000000) (698549553/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (2628716387/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1327582913/2500000000) := imul_nn (2628716387/5000000000) (1327582913/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (3188408831/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16024818121/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2568462573/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2073937663/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3888075/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7860831/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (868619/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (872181/524288) := imul_nn (868619/524288) (872181/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (425/256) (1781/524288) (by norm_num) hx4
  have hc4 : (-231561197/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-429285477/5000000000) := cos_encl2 _ (425/256) (isub (-231561197/2500000000) (-429285477/5000000000) (imul_py (-446205223/5000000000) (-55775331/625000000) pt107.1 hd4.1 (by norm_num)) (imul_px (-16917171/5000000000) (16917171/5000000000) pt107.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (1991402321/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (996313209/1000000000) := sin_encl2 _ (425/256) (iadd (1991402321/2000000000) (996313209/1000000000) (imul_nn (9960043113/10000000000) (4980050291/5000000000) pt107.2 hd4.1 (by norm_num)) (imul_nx (-757877/2500000000) (757877/2500000000) pt107.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-216992311/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-397943051/10000000000) := imul_px (-216992311/5000000000) (-397943051/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4615021693/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4668146229/10000000000) := imul_nn (4615021693/10000000000) (4668146229/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (15508059533/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1562687507/1000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2977774397/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (939864659/625000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (858855/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3478891/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1008615/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1012761/524288) := imul_nn (1008615/524288) (1012761/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (987/512) (2073/524288) (by norm_num) hx5
  have hc5 : (-3531116371/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-27655957/80000000) := cos_encl2 _ (987/512) (isub (-3531116371/10000000000) (-27655957/80000000) (imul_py (-698813831/2000000000) (-3494041841/10000000000) pt108.1 hd5.1 (by norm_num)) (imul_px (-2315451/625000000) (2315451/625000000) pt108.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4677911127/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9383526133/10000000000) := sin_encl2 _ (987/512) (iadd (4677911127/5000000000) (9383526133/10000000000) (imul_nn (2342409393/2500000000) (1873942163/2000000000) pt108.2 hd5.1 (by norm_num)) (imul_nx (-6907659/5000000000) (6907659/5000000000) pt108.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-1464410897/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1415756759/10000000000) := imul_px (-1464410897/10000000000) (-1415756759/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (38315271/100000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (3891499593/10000000000) := imul_nn (38315271/100000000) (3891499593/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (3510912159/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (14211118311/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (3744079817/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (18929334137/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3104981/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3148753/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (561437/262144) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (563683/262144) := imul_nn (561437/262144) (563683/262144) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4395/2048) (1123/262144) (by norm_num) hx6
  have hc6 : (-219038791/400000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2702014381/5000000000) := cos_encl2 _ (4395/2048) (isub (-219038791/400000000) (-2702014381/5000000000) (imul_py (-1360006057/2500000000) (-5439974309/10000000000) pt109.1 hd6.1 (by norm_num)) (imul_px (-35945547/10000000000) (35945547/10000000000) pt109.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (130741483/156250000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (8414141003/10000000000) := sin_encl2 _ (4395/2048) (iadd (130741483/156250000) (8414141003/10000000000) (imul_nn (419537973/500000000) (1678167291/2000000000) pt109.2 hd6.1 (by norm_num)) (imul_nx (-5826137/2500000000) (5826137/2500000000) pt109.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-411092669/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-2000261143/10000000000) := imul_px (-411092669/2000000000) (-2000261143/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (3097151341/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (789584271/2500000000) := imul_nn (3097151341/10000000000) (789584271/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (11988185291/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (763178573/625000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (10908775213/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22087671221/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1425261/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5788381/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (2438957/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2448595/1048576) := imul_nn (2438957/1048576) (2448595/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4773/2048) (4819/1048576) (by norm_num) hx7
  have hc7 : (-69208667/100000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-6854156009/10000000000) := cos_encl2 _ (4773/2048) (isub (-69208667/100000000) (-6854156009/10000000000) (imul_py (-6887547723/10000000000) (-3443737493/5000000000) pt110.1 hd7.1 (by norm_num)) (imul_px (-33318977/10000000000) (33318977/10000000000) pt110.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (7218213831/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (7281597381/10000000000) := sin_encl2 _ (4773/2048) (iadd (7218213831/10000000000) (7281597381/10000000000) (imul_nn (1812466831/2500000000) (453121493/625000000) pt110.2 hd7.1 (by norm_num)) (imul_nx (-31653493/10000000000) (31653493/10000000000) pt110.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1193899313/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-2329101859/10000000000) := imul_px (-1193899313/5000000000) (-2329101859/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (613202969/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2512255903/10000000000) := imul_nn (613202969/2500000000) (2512255903/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1920077333/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (9881755309/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (12135181151/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (6149981781/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5294037/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5380749/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (2605857/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2616543/1048576) := imul_nn (2605857/1048576) (2616543/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (1275/512) (5343/1048576) (by norm_num) hx8
  have hc8 : (-7983502761/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7921615053/10000000000) := cos_encl2 _ (1275/512) (isub (-7983502761/10000000000) (-7921615053/10000000000) (imul_py (-248519079/312500000) (-3976253643/5000000000) pt111.1 hd8.1 (by norm_num)) (imul_px (-30892233/10000000000) (30892233/10000000000) pt111.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3011035209/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (6103193891/10000000000) := sin_encl2 _ (1275/512) (iadd (3011035209/5000000000) (6103193891/10000000000) (imul_nn (6062592801/10000000000) (1515667877/2500000000) pt111.2 hd8.1 (by norm_num)) (imul_nx (-40522383/10000000000) (40522383/10000000000) pt111.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2560450107/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2499659251/10000000000) := imul_px (-2560450107/10000000000) (-2499659251/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (1900259471/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (978700949/5000000000) := imul_nn (1900259471/10000000000) (978700949/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (3519968279/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (3691048029/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (26170621773/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (13278664511/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4959219/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (157659/524288) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (2753587/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2764749/1048576) := imul_nn (2753587/1048576) (2764749/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5389/2048) (5581/1048576) (by norm_num) hx9
  have hc9 : (-1750448639/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8700130791/10000000000) := cos_encl2 _ (5389/2048) (isub (-1750448639/2000000000) (-8700130791/10000000000) (imul_py (-4363124397/5000000000) (-1090765649/1250000000) pt112.1 hd9.1 (by norm_num)) (imul_px (-25994401/10000000000) (25994401/10000000000) pt112.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (2418698133/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (4930355603/10000000000) := sin_encl2 _ (5389/2048) (iadd (2418698133/5000000000) (4930355603/10000000000) (imul_nn (976768269/2000000000) (1220977631/2500000000) pt112.2 hd9.1 (by norm_num)) (imul_nx (-46445079/10000000000) (46445079/10000000000) pt112.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2631892987/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-160730831/625000000) := imul_px (-2631892987/10000000000) (-160730831/625000000) hp9 hc9 (by norm_num)
  have hi9 : (178737249/1250000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1482610577/10000000000) := imul_nn (178737249/1250000000) (1482610577/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (4408043571/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2405201381/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (5520103953/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (28039939599/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2338849/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4762611/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (721501/262144) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (724387/262144) := imul_nn (721501/262144) (724387/262144) hT hL10 (by norm_num)
  have hd10 := dtrig _ (353/128) (1443/262144) (by norm_num) hx10
  have hc10 : (-9293169487/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-9251807379/10000000000) := cos_encl2 _ (353/128) (isub (-9293169487/10000000000) (-9251807379/10000000000) (imul_py (-370902347/400000000) (-9272418191/10000000000) pt113.1 hd10.1 (by norm_num)) (imul_px (-5152703/2500000000) (5152703/2500000000) pt113.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (3693184527/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1897662431/5000000000) := sin_encl2 _ (353/128) (iadd (3693184527/10000000000) (1897662431/5000000000) (imul_nn (374422633/1000000000) (3744283059/10000000000) pt113.2 hd10.1 (by norm_num)) (imul_nx (-51041803/10000000000) (51041803/10000000000) pt113.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-10552347/40000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-12897599/50000000) := imul_px (-10552347/40000000) (-12897599/50000000) hp10 hc10 (by norm_num)
  have hi10 : (1029706113/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (269348263/2500000000) := imul_nn (1029706113/10000000000) (269348263/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (1769956821/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1115441481/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (14315112939/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (29117332651/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4436823/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4520729/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (375683/131072) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (377213/131072) := imul_nn (375683/131072) (377213/131072) hT hL11 (by norm_num)
  have hd11 := dtrig _ (2941/1024) (765/131072) (by norm_num) hx11
  have hc11 : (-4827261403/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-9623276881/10000000000) := cos_encl2 _ (2941/1024) (isub (-4827261403/5000000000) (-9623276881/10000000000) (imul_py (-9638981931/10000000000) (-2409704439/2500000000) pt114.1 hd11.1 (by norm_num)) (imul_px (-124327/80000000) (124327/80000000) pt114.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (2606407381/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2718968317/10000000000) := sin_encl2 _ (2941/1024) (iadd (2606407381/10000000000) (2718968317/10000000000) (imul_nn (665666293/2500000000) (1331355263/5000000000) pt114.2 hd11.1 (by norm_num)) (imul_nx (-56257791/10000000000) (56257791/10000000000) pt114.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-520294681/2000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1272463089/5000000000) := imul_px (-520294681/2000000000) (-1272463089/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (344639069/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (36632177/500000000) := imul_nn (344639069/5000000000) (36632177/500000000) hp11 hs11 (by norm_num)
  have hS11 : (-103939573/1250000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (-19627701/625000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1832469001/625000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (29849976191/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4227769/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4310651/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (1557261/524288) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1563379/524288) := imul_nn (1557261/524288) (1563379/524288) hT hL12 (by norm_num)
  have hd12 := dtrig _ (6095/2048) (3059/524288) (by norm_num) hx12
  have hc12 : (-9872943957/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-985354953/1000000000) := cos_encl2 _ (6095/2048) (isub (-9872943957/10000000000) (-985354953/1000000000) (imul_py (-9863330687/10000000000) (-24657907/25000000) pt115.1 hd12.1 (by norm_num)) (imul_px (-961327/1000000000) (961327/1000000000) pt115.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (1590060593/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1705185413/10000000000) := sin_encl2 _ (6095/2048) (iadd (1590060593/10000000000) (1705185413/10000000000) (imul_nn (82380449/500000000) (823818513/5000000000) pt115.2 hd12.1 (by norm_num)) (imul_nx (-57548387/10000000000) (57548387/10000000000) pt115.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-507340619/2000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-620760489/2500000000) := imul_px (-507340619/2000000000) (-620760489/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (400686793/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (43812151/1000000000) := imul_nn (400686793/10000000000) (43812151/1000000000) hp12 hs12 (by norm_num)
  have hS12 : (-3368219679/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-699271293/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (29720190809/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (30288097701/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (505521/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2063015/8388608) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (1607265/524288) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1613727/524288) := imul_nn (1607265/524288) (1613727/524288) hT hL13 (by norm_num)
  have hd13 := dtrig _ (6291/2048) (3231/524288) (by norm_num) hx13
  have hc13 : (-1995987597/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1994230121/2000000000) := cos_encl2 _ (6291/2048) (isub (-1995987597/2000000000) (-1994230121/2000000000) (imul_py (-997563901/1000000000) (-498772479/500000000) pt116.1 hd13.1 (by norm_num)) (imul_px (-171959/400000000) (171959/400000000) pt116.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (39756033/625000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (75906239/1000000000) := sin_encl2 _ (6291/2048) (iadd (39756033/625000000) (75906239/1000000000) (imul_nn (139514567/2000000000) (697586083/10000000000) pt116.2 hd13.1 (by norm_num)) (imul_nx (-61476307/10000000000) (61476307/10000000000) pt116.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2454371663/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2403557789/10000000000) := imul_px (-2454371663/10000000000) (-2403557789/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (153331829/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (186676633/10000000000) := imul_nn (153331829/10000000000) (186676633/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-2911295671/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-5200642961/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (14936761319/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (15237387167/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (242581/1048576) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1981077/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14 : (3307649/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3320703/1048576) := imul_nn (3307649/1048576) (3320703/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (6473/2048) (6527/1048576) (by norm_num) hx14
  have hc14 : (-9999371023/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-199936113/200000000) := cos_encl2 _ (6473/2048) (isub (-9999371023/10000000000) (-199936113/200000000) (imul_py (-1999637037/2000000000) (-156218617/156250000) pt117.1 hd14.1 (by norm_num)) (imul_nx (-592919/5000000000) (592919/5000000000) pt117.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (-252742279/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-128268533/10000000000) := sin_encl2 _ (6473/2048) (iadd (-252742279/10000000000) (-128268533/10000000000) (imul_py (-47626813/2500000000) (-4762589/250000000) pt117.2 hd14.1 (by norm_num)) (imul_nx (-62235027/10000000000) (62235027/10000000000) pt117.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-2361479277/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-1156346851/5000000000) := imul_px (-2361479277/10000000000) (-1156346851/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-93263/15625000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-29674061/10000000000) := imul_px (-93263/15625000) (-29674061/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-8184070619/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-7513336663/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (14906917159/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (30445100273/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3735567/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1907723/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15 : (848473/262144) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (851879/262144) := imul_nn (848473/262144) (851879/262144) hT hL15 (by norm_num)
  have hd15 := dtrig _ (3321/1024) (1703/262144) (by norm_num) hx15
  have hc15 : (-9955047753/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-9941663471/10000000000) := cos_encl2 _ (3321/1024) (isub (-9955047753/10000000000) (-9941663471/10000000000) (imul_py (-4974230289/5000000000) (-4974125323/5000000000) pt118.1 hd15.1 (by norm_num)) (imul_nx (-263487/400000000) (263487/400000000) pt118.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (-215719597/2000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-949317641/10000000000) := sin_encl2 _ (3321/1024) (iadd (-215719597/2000000000) (-949317641/10000000000) (imul_py (-7921629/78125000) (-506973557/5000000000) pt118.2 hd15.1 (by norm_num)) (imul_nx (-64629473/10000000000) (64629473/10000000000) pt118.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-282995009/1250000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-442716479/2000000000) := imul_px (-282995009/1250000000) (-442716479/2000000000) hp15 hc15 (by norm_num)
  have hi15 : (-61323231/2500000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-105686177/5000000000) := imul_px (-61323231/2500000000) (-105686177/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (-10448030691/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-4863459529/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (14784270697/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (30233727919/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3604203/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1841565/8388608) := rpow_mid 16 (by norm_num) rp57 rp58 h1 h2
  have hx16 : (434387/131072) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (436141/131072) := imul_nn (434387/131072) (436141/131072) hT hL16 (by norm_num)
  have hd16 := dtrig _ (6801/2048) (877/131072) (by norm_num) hx16
  have hc16 : (-9851778229/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-4913852283/5000000000) := cos_encl2 _ (6801/2048) (isub (-9851778229/10000000000) (-4913852283/5000000000) (imul_py (-9839851529/10000000000) (-4919815633/5000000000) pt119.1 hd16.1 (by norm_num)) (imul_nx (-119267/100000000) (119267/100000000) pt119.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-462085657/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-858313123/5000000000) := sin_encl2 _ (6801/2048) (iadd (-462085657/2500000000) (-858313123/5000000000) (imul_py (-445626097/2500000000) (-891232243/5000000000) pt119.2 hd16.1 (by norm_num)) (imul_nx (-411489/62500000) (411489/62500000) pt119.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-2162777183/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-1055629321/5000000000) := imul_px (-2162777183/10000000000) (-1055629321/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (-405769717/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-368778077/10000000000) := imul_px (-405769717/10000000000) (-368778077/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (-6305403937/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-118381777/100000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (29162771677/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (14932474921/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3485017/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1781511/8388608) := rpow_mid 17 (by norm_num) rp60 rp61 h1 h2
  have hx17 : (221923/65536) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (222813/65536) := imul_nn (221923/65536) (222813/65536) hT hL17 (by norm_num)
  have hd17 := dtrig _ (6949/2048) (445/65536) (by norm_num) hx17
  have hc17 : (-9702363643/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-9668348223/10000000000) := cos_encl2 _ (6949/2048) (isub (-9702363643/10000000000) (-9668348223/10000000000) (imul_py (-4842733787/5000000000) (-2421311073/2500000000) pt120.1 hd17.1 (by norm_num)) (imul_nx (-16896069/10000000000) (16896069/10000000000) pt120.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-31926027/125000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-2422493023/10000000000) := sin_encl2 _ (6949/2048) (iadd (-31926027/125000000) (-2422493023/10000000000) (imul_py (-1244158137/5000000000) (-2488258909/10000000000) pt120.2 hd17.1 (by norm_num)) (imul_nx (-32882943/5000000000) (32882943/5000000000) pt120.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-1030258391/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-1004170117/5000000000) := imul_px (-1030258391/5000000000) (-1004170117/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (-67802153/1250000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-503208003/10000000000) := imul_px (-67802153/1250000000) (-503208003/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (-916957791/625000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-6923258967/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (28620354453/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (29361741839/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (1688129/8388608) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1726685/8388608) := rpow_mid 18 (by norm_num) rp103 rp104 h1 h2
  have hx18 : (1811361/524288) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1818719/524288) := imul_nn (1811361/524288) (1818719/524288) hT hL18 (by norm_num)
  have hd18 := dtrig _ (3545/1024) (3679/524288) (by norm_num) hx18
  have hc18 : (-594589851/625000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9469013997/10000000000) := cos_encl2 _ (3545/1024) (isub (-594589851/625000000) (-9469013997/10000000000) (imul_py (-4745671323/5000000000) (-9491108967/10000000000) pt121.1 hd18.1 (by norm_num)) (imul_nx (-2209497/1000000000) (2209497/1000000000) pt121.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-321531841/1000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-3082036809/10000000000) := sin_encl2 _ (3545/1024) (iadd (-321531841/1000000000) (-3082036809/10000000000) (imul_py (-3148716371/10000000000) (-24598741/78125000) pt121.2 hd18.1 (by norm_num)) (imul_nx (-66602039/10000000000) (66602039/10000000000) pt121.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-1958216433/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-952775307/5000000000) := imul_px (-1958216433/10000000000) (-952775307/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (-661831149/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-620231117/10000000000) := imul_px (-661831149/10000000000) (-620231117/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (-16629541089/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-3938017137/2500000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3494815413/1250000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (14370755361/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1638253/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3352755/16777216) := rpow_mid 19 (by norm_num) rp123 rp124 h1 h2
  have hx19 : (1845183/524288) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (1852481/524288) := imul_nn (1845183/524288) (1852481/524288) hT hL19 (by norm_num)
  have hd19 := dtrig _ (3611/1024) (3649/524288) (by norm_num) hx19
  have hc19 : (-1161869363/1250000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9242482301/10000000000) := cos_encl2 _ (3611/1024) (isub (-1161869363/1250000000) (-9242482301/10000000000) (imul_py (-185376617/200000000) (-1853721271/2000000000) pt122.1 hd19.1 (by norm_num)) (imul_nx (-13062027/5000000000) (13062027/5000000000) pt122.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-3818011933/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-3688900467/10000000000) := sin_encl2 _ (3611/1024) (iadd (-3818011933/10000000000) (-3688900467/10000000000) (imul_py (-469187707/1250000000) (-469176343/1250000000) pt122.2 hd19.1 (by norm_num)) (imul_nx (-64510277/10000000000) (64510277/10000000000) pt122.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-928750829/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1805010361/10000000000) := imul_px (-928750829/5000000000) (-1805010361/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-76299063/1000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-720423729/10000000000) := imul_px (-76299063/1000000000) (-720423729/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-18487042747/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-17557078909/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (13597766337/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (28021086993/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3184597/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1630007/8388608) := rpow_mid 20 (by norm_num) rp126 rp127 h1 h2
  have hx20 : (1877389/524288) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (1884787/524288) := imul_nn (1877389/524288) (1884787/524288) hT hL20 (by norm_num)
  have hd20 := dtrig _ (1837/512) (3699/524288) (by norm_num) hx20
  have hc20 : (-1810192897/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-561864667/625000000) := cos_encl2 _ (1837/512) (isub (-1810192897/2000000000) (-561864667/625000000) (imul_py (-9020511833/10000000000) (-2255071831/2500000000) pt125.1 hd20.1 (by norm_num)) (imul_nx (-7613163/2500000000) (7613163/2500000000) pt125.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-547491633/1250000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2126270557/5000000000) := sin_encl2 _ (1837/512) (iadd (-547491633/1250000000) (-2126270557/5000000000) (imul_py (-4316290803/10000000000) (-34529467/80000000) pt125.2 hd20.1 (by norm_num)) (imul_nx (-63642261/10000000000) (63642261/10000000000) pt125.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-879355399/5000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-853210703/5000000000) := imul_px (-879355399/5000000000) (-853210703/5000000000) hp20 hc20 (by norm_num)
  have hi20 : (-851073451/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-807203631/10000000000) := imul_px (-851073451/10000000000) (-807203631/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-4049150709/2000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-3852700063/2000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (26344459223/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (13606941681/5000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have e1 := imul_nx (2144569371/2500000000) (2293464269/2500000000) hM hS20 (by norm_num)
  have e2 := imul_nn (15744930707/5000000000) (6531332007/2000000000) hT hI20 (by norm_num)
  have e3 := icmul (-879355399/250000000) (-853210703/250000000) (((20:ℕ)):ℝ) (by positivity) hr20 (by norm_num)
  have hPR : (2446961469/5000000000) ≤ PRe 20 σ t ∧ PRe 20 σ t ≤ (7702088991/10000000000) := iadd (2446961469/5000000000) (7702088991/10000000000) (iadd (20034069449/5000000000) (41830517111/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-12147452127/5000000000) (-35977973/15625000) hT hS20 (by norm_num)
  have f2 := imul_py (-12331290899/10000000000) (-11731516997/10000000000) hM hI20 (by norm_num)
  have f3 := icmul (-851073451/500000000) (-807203631/500000000) (((20:ℕ)):ℝ) (by positivity) hi20 (by norm_num)
  have hPI : (3580685363/10000000000) ≤ PIm 20 σ t ∧ PIm 20 σ t ≤ (6326857199/10000000000) := isub (3580685363/10000000000) (6326857199/10000000000) (isub (-12563387257/10000000000) (-10694611821/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (2446961469/5000000000)^2 ≤ PRe 20 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3580685363/10000000000)^2 ≤ PIm 20 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 20 σ t (35/64) (71/128) (6/5) (1630007/8388608) (2446961469/5000000000) (3580685363/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp20.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx6 (σ t : ℝ) (h1 : (71/128) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (381/320) ≤ t) (h4 : t ≤ (153/128)) : ZC σ t := by
  refine ⟨13, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (381/320) ≤ t ∧ t ≤ (153/128) := ⟨h3, h4⟩
  have hM : (-57/128) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11422007/16777216) := rpow_mid 2 (by norm_num) rp62 rp63 h1 h2
  have hx2 : (864857/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (868775/1048576) := imul_nn (864857/1048576) (868775/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1693/2048) (1959/1048576) (by norm_num) hx2
  have hc2 : (6759609647/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (6787109873/10000000000) := cos_encl2 _ (1693/2048) (isub (6759609647/10000000000) (6787109873/10000000000) (imul_nn (6773353849/10000000000) (6773365671/10000000000) pt86.1 hd2.1 (by norm_num)) (imul_px (-6872101/5000000000) (6872101/5000000000) pt86.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3672032817/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (921173391/1250000000) := sin_encl2 _ (1693/2048) (iadd (3672032817/5000000000) (921173391/1250000000) (imul_nn (7356719961/10000000000) (7356732801/10000000000) pt86.2 hd2.1 (by norm_num)) (imul_px (-12654327/10000000000) (12654327/10000000000) pt86.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (915423651/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4620696097/10000000000) := imul_nn (915423651/2000000000) (4620696097/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (2486434767/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (5017113171/10000000000) := imul_nn (2486434767/5000000000) (5017113171/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (2915423651/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14620696097/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2486434767/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (5017113171/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (1140189/2097152) := rpow_mid 3 (by norm_num) rp64 rp65 h1 h2
  have hx3 : (1371441/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1376975/1048576) := imul_nn (1371441/1048576) (1376975/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (671/512) (2767/1048576) (by norm_num) hx3
  have hc3 : (2547707587/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1299357843/5000000000) := cos_encl2 _ (671/512) (isub (2547707587/10000000000) (1299357843/5000000000) (imul_nn (643301789/2500000000) (2573216117/10000000000) pt87.1 hd3.1 (by norm_num)) (imul_px (-25499569/10000000000) (25499569/10000000000) pt87.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1207054287/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2417512109/2500000000) := sin_encl2 _ (671/512) (iadd (1207054287/1250000000) (2417512109/2500000000) (imul_nn (9663224543/10000000000) (9663258189/10000000000) pt87.2 hd3.1 (by norm_num)) (imul_px (-6790247/10000000000) (6790247/10000000000) pt87.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1373310601/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (706440697/5000000000) := imul_nn (1373310601/10000000000) (706440697/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (5205182751/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5257455281/10000000000) := imul_nn (5205182751/10000000000) (5257455281/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (1993803607/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16033577491/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2035610457/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2568642113/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7776155/16777216) := rpow_mid 4 (by norm_num) rp66 rp67 h1 h2
  have hx4 : (865367/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (868777/524288) := imul_nn (865367/524288) (868777/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3387/2048) (1705/524288) (by norm_num) hx4
  have hc4 : (-215394477/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-398378451/5000000000) := cos_encl2 _ (3387/2048) (isub (-215394477/2500000000) (-398378451/5000000000) (imul_py (-414584799/5000000000) (-207291303/2500000000) pt88.1 hd4.1 (by norm_num)) (imul_px (-3240831/1000000000) (3240831/1000000000) pt88.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4981407709/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2492065271/2500000000) := sin_encl2 _ (3387/2048) (iadd (4981407709/5000000000) (2492065271/2500000000) (imul_nn (4982755951/5000000000) (49827823/50000000) pt88.2 hd4.1 (by norm_num)) (imul_nx (-674121/2500000000) (674121/2500000000) pt88.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-79867403/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-365314533/10000000000) := imul_px (-79867403/2000000000) (-365314533/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4567969553/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2310119369/5000000000) := imul_nn (4567969553/10000000000) (2310119369/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (15551091841/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (7834131479/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (7373010919/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1489480719/1000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6870845/16777216) := rpow_mid 5 (by norm_num) rp68 rp69 h1 h2
  have hx5 : (2009137/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2017231/1048576) := imul_nn (2009137/1048576) (2017231/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (983/512) (4047/1048576) (by norm_num) hx5
  have hc5 : (-3457029241/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-423058761/1250000000) := cos_encl2 _ (983/512) (isub (-3457029241/10000000000) (-423058761/1250000000) (imul_py (-855190601/2500000000) (-136829477/400000000) pt89.1 hd5.1 (by norm_num)) (imul_px (-36266837/10000000000) (36266837/10000000000) pt89.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2345862381/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4704962257/5000000000) := sin_encl2 _ (983/512) (iadd (2345862381/2500000000) (4704962257/5000000000) (imul_nn (375866081/400000000) (9396722013/10000000000) pt89.2 hd5.1 (by norm_num)) (imul_nx (-13202501/10000000000) (13202501/10000000000) pt89.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-707885983/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1368736561/10000000000) := imul_px (-707885983/5000000000) (-1368736561/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (30358597/80000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (3853686619/10000000000) := imul_nn (30358597/80000000) (3853686619/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (113082559/80000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (14299526397/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (18540846463/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (18748493809/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6209967/16777216) := rpow_mid 6 (by norm_num) rp70 rp71 h1 h2
  have hx6 : (2236941/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2246131/1048576) := imul_nn (2236941/1048576) (2246131/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (2189/1024) (4595/1048576) (by norm_num) hx6
  have hc6 : (-1351788373/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1333292293/2500000000) := cos_encl2 _ (2189/1024) (isub (-1351788373/2500000000) (-1333292293/2500000000) (imul_py (-2685093557/5000000000) (-107402711/200000000) pt90.1 hd6.1 (by norm_num)) (imul_px (-18483189/5000000000) (18483189/5000000000) pt90.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4206044719/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (8459236189/10000000000) := sin_encl2 _ (2189/1024) (iadd (4206044719/5000000000) (8459236189/10000000000) (imul_nn (1687124463/2000000000) (527231457/625000000) pt90.2 hd6.1 (by norm_num)) (imul_nx (-23532877/10000000000) (23532877/10000000000) pt90.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-2001419351/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1946592811/10000000000) := imul_px (-2001419351/10000000000) (-1946592811/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (3070390663/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1565563011/5000000000) := imul_nn (3070390663/10000000000) (1565563011/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (3033475131/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (6176466793/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (10805618563/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (21879619831/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5701049/16777216) := rpow_mid 7 (by norm_num) rp72 rp73 h1 h2
  have hx7 : (1214569/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1219479/524288) := imul_nn (1214569/524288) (1219479/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2377/1024) (2455/524288) (by norm_num) hx7
  have hc7 : (-1370847593/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1357134279/2000000000) := cos_encl2 _ (2377/1024) (isub (-1370847593/2000000000) (-1357134279/2000000000) (imul_py (-1363998413/2000000000) (-1363983459/2000000000) pt91.1 hd7.1 (by norm_num)) (imul_px (-342459/100000000) (342459/100000000) pt91.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (1820378513/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (459091501/625000000) := sin_encl2 _ (2377/1024) (iadd (1820378513/2500000000) (459091501/625000000) (imul_nn (457090559/625000000) (1828382281/2500000000) pt91.2 hd7.1 (by norm_num)) (imul_nx (-7983723/2500000000) (7983723/2500000000) pt91.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-2329131753/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-2271041181/10000000000) := imul_px (-2329131753/10000000000) (-2271041181/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (304623841/1250000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1248027393/5000000000) := imul_nn (304623841/1250000000) (1248027393/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (9804768771/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2016378481/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (12024113927/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (24375674617/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2647021/8388608) := rpow_mid 8 (by norm_num) rp74 rp75 h1 h2
  have hx8 : (2595597/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2606323/1048576) := imul_nn (2595597/1048576) (2606323/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (635/256) (5363/1048576) (by norm_num) hx8
  have hc8 : (-7924430077/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-982689957/1250000000) := cos_encl2 _ (635/256) (isub (-7924430077/10000000000) (-982689957/1250000000) (imul_py (-1578605297/2000000000) (-493307703/625000000) pt92.1 hd8.1 (by norm_num)) (imul_px (-3925449/1250000000) (3925449/1250000000) pt92.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (6099593767/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (3090206359/5000000000) := sin_encl2 _ (635/256) (iadd (6099593767/10000000000) (3090206359/5000000000) (imul_nn (383747693/625000000) (6140043397/10000000000) pt92.2 hd8.1 (by norm_num)) (imul_nx (-40369321/10000000000) (40369321/10000000000) pt92.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-625137473/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1220360687/5000000000) := imul_px (-625137473/2500000000) (-1220360687/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (946853123/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1950226099/10000000000) := imul_nn (946853123/5000000000) (1950226099/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (7304218879/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (7641171031/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (259419341/100000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (6581475179/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (619903/2097152) := rpow_mid 9 (by norm_num) rp76 rp77 h1 h2
  have hx9 : (2742883/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2753949/1048576) := imul_nn (2742883/1048576) (2753949/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (671/256) (5533/1048576) (by norm_num) hx9
  have hc9 : (-8701953383/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1729869873/2000000000) := cos_encl2 _ (671/256) (isub (-8701953383/10000000000) (-1729869873/2000000000) (imul_py (-1735142353/2000000000) (-8675590983/10000000000) pt93.1 hd9.1 (by norm_num)) (imul_px (-13120809/5000000000) (13120809/5000000000) pt93.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (98545643/200000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (313681831/625000000) := sin_encl2 _ (671/256) (iadd (98545643/200000000) (313681831/625000000) (imul_nn (994612221/2000000000) (4973130341/10000000000) pt93.2 hd9.1 (by norm_num)) (imul_nx (-9155791/2000000000) (9155791/2000000000) pt93.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-514446927/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-314146181/1250000000) := imul_px (-514446927/2000000000) (-314146181/1250000000) hp9 hc9 (by norm_num)
  have hi9 : (1431679359/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (46361043/312500000) := imul_nn (1431679359/10000000000) (46361043/312500000) hp9 hs9 (by norm_num)
  have hS9 : (1182996061/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (5128001583/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (27373613459/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (6952363523/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4677703/16777216) := rpow_mid 10 (by norm_num) rp78 rp79 h1 h2
  have hx10 : (2874687/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2886337/1048576) := imul_nn (2874687/1048576) (2886337/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (2813/1024) (5825/1048576) (by norm_num) hx10
  have hc10 : (-2313288713/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-368412321/400000000) := cos_encl2 _ (2813/1024) (isub (-2313288713/2500000000) (-368412321/400000000) (imul_py (-4615901331/5000000000) (-1846332043/2000000000) pt94.1 hd10.1 (by norm_num)) (imul_px (-2135219/1000000000) (2135219/1000000000) pt94.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (3792329289/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (15579827/40000000) := sin_encl2 _ (2813/1024) (iadd (3792329289/10000000000) (15579827/40000000) (imul_nn (768722673/2000000000) (1921836337/5000000000) pt94.2 hd10.1 (by norm_num)) (imul_nx (-12821019/2500000000) (12821019/2500000000) pt94.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2579898251/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-157635457/625000000) := imul_px (-2579898251/10000000000) (-157635457/625000000) hp10 hc10 (by norm_num)
  have hi10 : (32453071/312500000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (542981949/5000000000) := imul_nn (32453071/312500000) (542981949/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (2152085993/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2605834271/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (28412111731/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (2889541799/1000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (1109207/4194304) := rpow_mid 11 (by norm_num) rp80 rp81 h1 h2
  have hx11 : (1496839/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1502969/524288) := imul_nn (1496839/524288) (1502969/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5859/2048) (3065/524288) (by norm_num) hx11
  have hc11 : (-1203083667/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-9592108929/10000000000) := cos_encl2 _ (5859/2048) (isub (-1203083667/1250000000) (-9592108929/10000000000) (imul_py (-2402117807/2500000000) (-9608307037/10000000000) pt95.1 hd11.1 (by norm_num)) (imul_px (-4049527/2500000000) (4049527/2500000000) pt95.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (2714571923/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (706740493/2500000000) := sin_encl2 _ (5859/2048) (iadd (2714571923/10000000000) (706740493/2500000000) (imul_nn (2770743273/10000000000) (1385395311/5000000000) pt95.2 hd11.1 (by norm_num)) (imul_nx (-1123427/200000000) (1123427/200000000) pt95.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2545297289/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-311200667/1250000000) := imul_px (-2545297289/10000000000) (-311200667/1250000000) hp11 hc11 (by norm_num)
  have hi11 : (44034977/625000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (747605803/10000000000) := imul_nn (44034977/625000000) (747605803/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (-12287853/312500000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (23245787/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (29116671363/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (29643023793/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2113887/8388608) := rpow_mid 12 (by norm_num) rp82 rp83 h1 h2
  have hx12 : (3102181/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (3114523/1048576) := imul_nn (3102181/1048576) (3114523/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (6071/2048) (6171/1048576) (by norm_num) hx12
  have hc12 : (-4926860867/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4916399531/5000000000) := cos_encl2 _ (6071/2048) (isub (-4926860867/5000000000) (-4916399531/5000000000) (imul_py (-9843345629/10000000000) (-9843175167/10000000000) pt96.1 hd12.1 (by norm_num)) (imul_px (-2075221/2000000000) (2075221/2000000000) pt96.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (426286827/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (910518233/5000000000) := sin_encl2 _ (6071/2048) (iadd (426286827/2500000000) (910518233/5000000000) (imul_nn (88153831/500000000) (881553577/5000000000) pt96.2 hd12.1 (by norm_num)) (imul_nx (-1810291/312500000) (1810291/312500000) pt96.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-77596509/312500000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-303771821/1250000000) := imul_px (-77596509/312500000) (-303771821/1250000000) hp12 hc12 (by norm_num)
  have hi12 : (210713429/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (18355681/400000000) := imul_nn (210713429/5000000000) (18355681/400000000) hp12 hs12 (by norm_num)
  have hS12 : (-44942181/156250000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-2313945633/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (29538098221/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (15050957909/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4044173/16777216) := rpow_mid 13 (by norm_num) rp84 rp85 h1 h2
  have hx13 : (1601119/524288) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1607585/524288) := imul_nn (1601119/524288) (1607585/524288) hT hL13 (by norm_num)
  have hd13 := dtrig _ (6267/2048) (3233/524288) (by norm_num) hx13
  have hc13 : (-9971801591/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1992313541/2000000000) := cos_encl2 _ (6267/2048) (isub (-9971801591/10000000000) (-1992313541/2000000000) (imul_py (-2491694849/2500000000) (-99665899/100000000) pt97.1 hd13.1 (by norm_num)) (imul_px (-1004439/2000000000) (1004439/2000000000) pt97.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (150592463/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (875897257/10000000000) := sin_encl2 _ (6267/2048) (iadd (150592463/2000000000) (875897257/10000000000) (imul_nn (814422043/10000000000) (814437529/10000000000) pt97.2 hd13.1 (by norm_num)) (imul_nx (-3841233/625000000) (3841233/625000000) pt97.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2403717683/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1176804509/5000000000) := imul_px (-2403717683/10000000000) (-1176804509/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (88950803/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (26392043/1250000000) := imul_nn (88950803/5000000000) (26392043/1250000000) hp13 hs13 (by norm_num)
  have hS13 : (-5280017267/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-4667554651/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (29715999827/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (15156526081/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_nx (2042055159/10000000000) (235125769/1000000000) hM hS13 (by norm_num)
  have e2 := imul_nn (17690306147/5000000000) (36233570163/10000000000) hT hI13 (by norm_num)
  have e3 := icmul (-31248329879/10000000000) (-15298458617/5000000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (3087168787/5000000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (7987910619/10000000000) := iadd (3087168787/5000000000) (7987910619/10000000000) (iadd (37422667453/10000000000) (38584827853/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-78890883/125000000) (-694663407/1250000000) hT hS13 (by norm_num)
  have f2 := imul_py (-13498781041/10000000000) (-3250187481/2500000000) hM hI13 (by norm_num)
  have f3 := icmul (1156360439/5000000000) (343096559/1250000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (986176703/2500000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (5628752907/10000000000) := isub (986176703/2500000000) (5628752907/10000000000) (isub (1672369821/2500000000) (1588294757/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3087168787/5000000000)^2 ≤ PRe 13 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (986176703/2500000000)^2 ≤ PIm 13 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 13 σ t (71/128) (9/16) (153/128) (4044173/16777216) (3087168787/5000000000) (986176703/2500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx7 (σ t : ℝ) (h1 : (71/128) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (153/128) ≤ t) (h4 : t ≤ (6/5)) : ZC σ t := by
  refine ⟨14, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (153/128) ≤ t ∧ t ≤ (6/5) := ⟨h3, h4⟩
  have hM : (-57/128) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11422007/16777216) := rpow_mid 2 (by norm_num) rp62 rp63 h1 h2
  have hx2 : (868619/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (872181/1048576) := imul_nn (868619/1048576) (872181/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (425/512) (1781/1048576) (by norm_num) hx2
  have hc2 : (6735636721/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (845089461/1250000000) := cos_encl2 _ (425/512) (isub (6735636721/10000000000) (845089461/1250000000) (imul_nn (6748171337/10000000000) (421761317/625000000) pt105.1 hd2.1 (by norm_num)) (imul_px (-1566827/1250000000) (1566827/1250000000) pt105.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1473673709/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (7391302681/10000000000) := sin_encl2 _ (425/512) (iadd (1473673709/2000000000) (7391302681/10000000000) (imul_nn (737983029/1000000000) (922480117/1250000000) pt105.2 hd2.1 (by norm_num)) (imul_px (-2292349/2000000000) (2292349/2000000000) pt105.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (182435421/400000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1150681703/2500000000) := imul_nn (182435421/400000000) (1150681703/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (2494662853/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2516016691/5000000000) := imul_nn (2494662853/5000000000) (2516016691/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (582435421/400000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3650681703/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2494662853/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2516016691/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (1140189/2097152) := rpow_mid 3 (by norm_num) rp64 rp65 h1 h2
  have hx3 : (688487/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (691353/524288) := imul_nn (688487/524288) (691353/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2695/2048) (1433/524288) (by norm_num) hx3
  have hc3 : (2494818257/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (636931573/2500000000) := cos_encl2 _ (2695/2048) (isub (2494818257/10000000000) (636931573/2500000000) (imul_nn (504253513/2000000000) (315159623/1250000000) pt106.1 hd3.1 (by norm_num)) (imul_px (-6612327/2500000000) (6612327/2500000000) pt106.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4835006171/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4841915477/5000000000) := sin_encl2 _ (2695/2048) (iadd (4835006171/5000000000) (4841915477/5000000000) (imul_nn (4838451787/5000000000) (4838469861/5000000000) pt106.2 hd3.1 (by norm_num)) (imul_px (-215351/312500000) (215351/312500000) pt106.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (268960251/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1385159251/10000000000) := imul_nn (268960251/2000000000) (1385159251/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (5212501831/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2632474311/5000000000) := imul_nn (5212501831/10000000000) (2632474311/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (795284339/500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (15987886063/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (10201827537/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2574245501/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7776155/16777216) := rpow_mid 4 (by norm_num) rp66 rp67 h1 h2
  have hx4 : (868619/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (872181/524288) := imul_nn (868619/524288) (872181/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (425/256) (1781/524288) (by norm_num) hx4
  have hc4 : (-231561197/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-429285477/5000000000) := cos_encl2 _ (425/256) (isub (-231561197/2500000000) (-429285477/5000000000) (imul_py (-446205223/5000000000) (-55775331/625000000) pt107.1 hd4.1 (by norm_num)) (imul_px (-16917171/5000000000) (16917171/5000000000) pt107.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (1991402321/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (996313209/1000000000) := sin_encl2 _ (425/256) (iadd (1991402321/2000000000) (996313209/1000000000) (imul_nn (9960043113/10000000000) (4980050291/5000000000) pt107.2 hd4.1 (by norm_num)) (imul_nx (-757877/2500000000) (757877/2500000000) pt107.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-107327447/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-49207049/1250000000) := imul_px (-107327447/2500000000) (-49207049/1250000000) hp4 hc4 (by norm_num)
  have hi4 : (2282654247/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (184714459/400000000) := imul_nn (2282654247/5000000000) (184714459/400000000) hp4 hs4 (by norm_num)
  have hS4 : (483636781/312500000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (15594229671/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14767136031/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14914843479/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6870845/16777216) := rpow_mid 5 (by norm_num) rp68 rp69 h1 h2
  have hx5 : (1008615/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1012761/524288) := imul_nn (1008615/524288) (1012761/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (987/512) (2073/524288) (by norm_num) hx5
  have hc5 : (-3531116371/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-27655957/80000000) := cos_encl2 _ (987/512) (isub (-3531116371/10000000000) (-27655957/80000000) (imul_py (-698813831/2000000000) (-3494041841/10000000000) pt108.1 hd5.1 (by norm_num)) (imul_px (-2315451/625000000) (2315451/625000000) pt108.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4677911127/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9383526133/10000000000) := sin_encl2 _ (987/512) (iadd (4677911127/5000000000) (9383526133/10000000000) (imul_nn (2342409393/2500000000) (1873942163/2000000000) pt108.2 hd5.1 (by norm_num)) (imul_nx (-6907659/5000000000) (6907659/5000000000) pt108.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-289222637/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-699033351/5000000000) := imul_px (-289222637/2000000000) (-699033351/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (3783651693/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (3842875577/10000000000) := imul_nn (3783651693/10000000000) (3842875577/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (14030263807/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (14196162969/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (4637696931/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1172357441/625000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6209967/16777216) := rpow_mid 6 (by norm_num) rp70 rp71 h1 h2
  have hx6 : (561437/262144) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (563683/262144) := imul_nn (561437/262144) (563683/262144) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4395/2048) (1123/262144) (by norm_num) hx6
  have hc6 : (-219038791/400000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2702014381/5000000000) := cos_encl2 _ (4395/2048) (isub (-219038791/400000000) (-2702014381/5000000000) (imul_py (-1360006057/2500000000) (-5439974309/10000000000) pt109.1 hd6.1 (by norm_num)) (imul_px (-35945547/10000000000) (35945547/10000000000) pt109.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (130741483/156250000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (8414141003/10000000000) := sin_encl2 _ (4395/2048) (iadd (130741483/156250000) (8414141003/10000000000) (imul_nn (419537973/500000000) (1678167291/2000000000) pt109.2 hd6.1 (by norm_num)) (imul_nx (-5826137/2500000000) (5826137/2500000000) pt109.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-253361401/1250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1972456377/10000000000) := imul_px (-253361401/1250000000) (-1972456377/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (1527049589/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (77860859/250000000) := imul_nn (1527049589/5000000000) (77860859/250000000) hp6 hs6 (by norm_num)
  have hS6 : (12003372599/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (381990831/312500000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (10802443451/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (2734019177/1250000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5701049/16777216) := rpow_mid 7 (by norm_num) rp72 rp73 h1 h2
  have hx7 : (2438957/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2448595/1048576) := imul_nn (2438957/1048576) (2448595/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4773/2048) (4819/1048576) (by norm_num) hx7
  have hc7 : (-69208667/100000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-6854156009/10000000000) := cos_encl2 _ (4773/2048) (isub (-69208667/100000000) (-6854156009/10000000000) (imul_py (-6887547723/10000000000) (-3443737493/5000000000) pt110.1 hd7.1 (by norm_num)) (imul_px (-33318977/10000000000) (33318977/10000000000) pt110.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (7218213831/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (7281597381/10000000000) := sin_encl2 _ (4773/2048) (iadd (7218213831/10000000000) (7281597381/10000000000) (imul_nn (1812466831/2500000000) (453121493/625000000) pt110.2 hd7.1 (by norm_num)) (imul_nx (-31653493/10000000000) (31653493/10000000000) pt110.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-587943199/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-114698087/500000000) := imul_px (-587943199/2500000000) (-114698087/500000000) hp7 hc7 (by norm_num)
  have hi7 : (603951323/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2474352329/10000000000) := imul_nn (603951323/2500000000) (2474352329/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (9651599803/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2482436213/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (12010346097/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4869301149/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2647021/8388608) := rpow_mid 8 (by norm_num) rp74 rp75 h1 h2
  have hx8 : (2605857/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2616543/1048576) := imul_nn (2605857/1048576) (2616543/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (1275/512) (5343/1048576) (by norm_num) hx8
  have hc8 : (-7983502761/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7921615053/10000000000) := cos_encl2 _ (1275/512) (isub (-7983502761/10000000000) (-7921615053/10000000000) (imul_py (-248519079/312500000) (-3976253643/5000000000) pt111.1 hd8.1 (by norm_num)) (imul_px (-30892233/10000000000) (30892233/10000000000) pt111.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3011035209/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (6103193891/10000000000) := sin_encl2 _ (1275/512) (iadd (3011035209/5000000000) (6103193891/10000000000) (imul_nn (6062592801/10000000000) (1515667877/2500000000) pt111.2 hd8.1 (by norm_num)) (imul_nx (-40522383/10000000000) (40522383/10000000000) pt111.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-314898781/1250000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2459378851/10000000000) := imul_px (-314898781/1250000000) (-2459378851/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (467409503/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1925859737/10000000000) := imul_nn (467409503/2500000000) (1925859737/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (1426481911/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (7470366001/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (12945165103/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (13136182741/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (619903/2097152) := rpow_mid 9 (by norm_num) rp76 rp77 h1 h2
  have hx9 : (2753587/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2764749/1048576) := imul_nn (2753587/1048576) (2764749/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5389/2048) (5581/1048576) (by norm_num) hx9
  have hc9 : (-1750448639/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8700130791/10000000000) := cos_encl2 _ (5389/2048) (isub (-1750448639/2000000000) (-8700130791/10000000000) (imul_py (-4363124397/5000000000) (-1090765649/1250000000) pt112.1 hd9.1 (by norm_num)) (imul_px (-25994401/10000000000) (25994401/10000000000) pt112.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (2418698133/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (4930355603/10000000000) := sin_encl2 _ (5389/2048) (iadd (2418698133/5000000000) (4930355603/10000000000) (imul_nn (976768269/2000000000) (1220977631/2500000000) pt112.2 hd9.1 (by norm_num)) (imul_nx (-46445079/10000000000) (46445079/10000000000) pt112.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-129354997/500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-315990573/1250000000) := imul_px (-129354997/500000000) (-315990573/1250000000) hp9 hc9 (by norm_num)
  have hi9 : (702780983/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (182172193/1250000000) := imul_nn (702780983/5000000000) (182172193/1250000000) hp9 hs9 (by norm_num)
  have hS9 : (909061923/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (4942441417/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (6823973043/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (13864871513/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4677703/16777216) := rpow_mid 10 (by norm_num) rp78 rp79 h1 h2
  have hx10 : (721501/262144) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (724387/262144) := imul_nn (721501/262144) (724387/262144) hT hL10 (by norm_num)
  have hd10 := dtrig _ (353/128) (1443/262144) (by norm_num) hx10
  have hc10 : (-9293169487/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-9251807379/10000000000) := cos_encl2 _ (353/128) (isub (-9293169487/10000000000) (-9251807379/10000000000) (imul_py (-370902347/400000000) (-9272418191/10000000000) pt113.1 hd10.1 (by norm_num)) (imul_px (-5152703/2500000000) (5152703/2500000000) pt113.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (3693184527/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1897662431/5000000000) := sin_encl2 _ (353/128) (iadd (3693184527/10000000000) (1897662431/5000000000) (imul_nn (374422633/1000000000) (3744283059/10000000000) pt113.2 hd10.1 (by norm_num)) (imul_nx (-51041803/10000000000) (51041803/10000000000) pt113.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-518210969/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-253353157/1000000000) := imul_px (-518210969/2000000000) (-253353157/1000000000) hp10 hc10 (by norm_num)
  have hi10 : (252837073/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (4232741/40000000) := imul_nn (252837073/2500000000) (4232741/40000000) hp10 hs10 (by norm_num)
  have hS10 : (195425477/1000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2408909847/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (1769202529/625000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (7196982069/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (1109207/4194304) := rpow_mid 11 (by norm_num) rp80 rp81 h1 h2
  have hx11 : (375683/131072) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (377213/131072) := imul_nn (375683/131072) (377213/131072) hT hL11 (by norm_num)
  have hd11 := dtrig _ (2941/1024) (765/131072) (by norm_num) hx11
  have hc11 : (-4827261403/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-9623276881/10000000000) := cos_encl2 _ (2941/1024) (isub (-4827261403/5000000000) (-9623276881/10000000000) (imul_py (-9638981931/10000000000) (-2409704439/2500000000) pt114.1 hd11.1 (by norm_num)) (imul_px (-124327/80000000) (124327/80000000) pt114.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (2606407381/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2718968317/10000000000) := sin_encl2 _ (2941/1024) (iadd (2606407381/10000000000) (2718968317/10000000000) (imul_nn (665666293/2500000000) (1331355263/5000000000) pt114.2 hd11.1 (by norm_num)) (imul_nx (-56257791/10000000000) (56257791/10000000000) pt114.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-510638441/2000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-624423723/2500000000) := imul_px (-510638441/2000000000) (-624423723/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (27059433/400000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (719046281/10000000000) := imul_nn (27059433/400000000) (719046281/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (-119787487/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (-17757009/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (28983726289/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (29506974557/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2113887/8388608) := rpow_mid 12 (by norm_num) rp82 rp83 h1 h2
  have hx12 : (1557261/524288) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1563379/524288) := imul_nn (1557261/524288) (1563379/524288) hT hL12 (by norm_num)
  have hd12 := dtrig _ (6095/2048) (3059/524288) (by norm_num) hx12
  have hc12 : (-9872943957/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-985354953/1000000000) := cos_encl2 _ (6095/2048) (isub (-9872943957/10000000000) (-985354953/1000000000) (imul_py (-9863330687/10000000000) (-24657907/25000000) pt115.1 hd12.1 (by norm_num)) (imul_px (-961327/1000000000) (961327/1000000000) pt115.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (1590060593/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1705185413/10000000000) := sin_encl2 _ (6095/2048) (iadd (1590060593/10000000000) (1705185413/10000000000) (imul_nn (82380449/500000000) (823818513/5000000000) pt115.2 hd12.1 (by norm_num)) (imul_nx (-57548387/10000000000) (57548387/10000000000) pt115.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-77747881/312500000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1217651521/5000000000) := imul_px (-77747881/312500000) (-1217651521/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (392983197/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (429698143/10000000000) := imul_nn (392983197/10000000000) (429698143/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-3086869627/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-2524088087/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (14688354743/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (299366727/100000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4044173/16777216) := rpow_mid 13 (by norm_num) rp84 rp85 h1 h2
  have hx13 : (1607265/524288) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1613727/524288) := imul_nn (1607265/524288) (1613727/524288) hT hL13 (by norm_num)
  have hd13 := dtrig _ (6291/2048) (3231/524288) (by norm_num) hx13
  have hc13 : (-1995987597/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1994230121/2000000000) := cos_encl2 _ (6291/2048) (isub (-1995987597/2000000000) (-1994230121/2000000000) (imul_py (-997563901/1000000000) (-498772479/500000000) pt116.1 hd13.1 (by norm_num)) (imul_px (-171959/400000000) (171959/400000000) pt116.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (39756033/625000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (75906239/1000000000) := sin_encl2 _ (6291/2048) (iadd (39756033/625000000) (75906239/1000000000) (imul_nn (139514567/2000000000) (697586083/10000000000) pt116.2 hd13.1 (by norm_num)) (imul_nx (-61476307/10000000000) (61476307/10000000000) pt116.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2405678973/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2355873159/10000000000) := imul_px (-2405678973/10000000000) (-2355873159/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (3005797/200000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (45743281/2500000000) := imul_nn (3005797/200000000) (45743281/2500000000) hp13 hs13 (by norm_num)
  have hS13 : (-27462743/50000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-2439980623/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (3690874917/1250000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (235309733/78125000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (950523/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3881301/16777216) := rpow_mid 14 (by norm_num) rp128 rp129 h1 h2
  have hx14 : (3307649/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3320703/1048576) := imul_nn (3307649/1048576) (3320703/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (6473/2048) (6527/1048576) (by norm_num) hx14
  have hc14 : (-9999371023/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-199936113/200000000) := cos_encl2 _ (6473/2048) (isub (-9999371023/10000000000) (-199936113/200000000) (imul_py (-1999637037/2000000000) (-156218617/156250000) pt117.1 hd14.1 (by norm_num)) (imul_nx (-592919/5000000000) (592919/5000000000) pt117.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (-252742279/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-128268533/10000000000) := sin_encl2 _ (6473/2048) (iadd (-252742279/10000000000) (-128268533/10000000000) (imul_py (-47626813/2500000000) (-4762589/250000000) pt117.2 hd14.1 (by norm_num)) (imul_nx (-62235027/10000000000) (62235027/10000000000) pt117.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-578322541/2500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-2265499519/10000000000) := imul_px (-578322541/2500000000) (-2265499519/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-58470301/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-5813703/2000000000) := imul_px (-58470301/10000000000) (-5813703/2000000000) hp14 hs14 (by norm_num)
  have hS14 : (-1951459691/2500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-1429092153/2000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (5893705807/2000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (30090577309/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_nx (781534771/2500000000) (139041503/400000000) hM hS14 (by norm_num)
  have e2 := imul_nn (4403012639/1250000000) (36108692771/10000000000) hT hI14 (by norm_num)
  have e3 := icmul (-4048257787/1250000000) (-15858496633/5000000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (59641779/100000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (196693427/250000000) := iadd (59641779/100000000) (196693427/250000000) (iadd (9587560049/2500000000) (19792365173/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-9367006517/10000000000) (-854105857/1000000000) hT hS14 (by norm_num)
  have f2 := imul_py (-26171309/19531250) (-3223120363/2500000000) hM hI14 (by norm_num)
  have f3 := icmul (-409292107/5000000000) (-40695921/1000000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (786486829/2000000000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (1419308963/2500000000) := isub (786486829/2000000000) (1419308963/2500000000) (isub (705094987/2000000000) (2429325819/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (59641779/100000000)^2 ≤ PRe 14 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (786486829/2000000000)^2 ≤ PIm 14 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 14 σ t (71/128) (9/16) (6/5) (3881301/16777216) (59641779/100000000) (786486829/2000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

theorem cover (σ t : ℝ) (h1 : (35/64) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (189/160) ≤ t) (h4 : t ≤ (6/5)) : ZC σ t := by
  rcases le_total t (381/320) with g1 | g1
  · 
    rcases le_total σ (71/128) with g2 | g2
    · 
      rcases le_total t (759/640) with g3 | g3
      · 
        exact bx0 σ t h1 g2 h3 g3
      · 
        exact bx1 σ t h1 g2 g3 g1
    · 
      rcases le_total t (759/640) with g4 | g4
      · 
        exact bx2 σ t g2 h2 h3 g4
      · 
        exact bx3 σ t g2 h2 g4 g1
  · 
    rcases le_total σ (71/128) with g5 | g5
    · 
      rcases le_total t (153/128) with g6 | g6
      · 
        exact bx4 σ t h1 g5 g1 g6
      · 
        exact bx5 σ t h1 g5 g6 h4
    · 
      rcases le_total t (153/128) with g7 | g7
      · 
        exact bx6 σ t g5 h2 g1 g7
      · 
        exact bx7 σ t g5 h2 g7 h4

theorem zeta_ne_zero_rect (s : ℂ) : (35/64) ≤ s.re → s.re ≤ (9/16) → (189/160) ≤ |s.im| → |s.im| ≤ (6/5) → riemannZeta s ≠ 0 := by
  intro h1 h2 h0 h3
  exact zeta_of_ZC s (by linarith) (by linarith) (cover s.re |s.im| h1 h2 h0 h3)

end RB_T120_c85
end EM

#print axioms EM.RB_T120_c85.zeta_ne_zero_rect
