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

namespace RB_T120_c87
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

theorem pt0 : ((437276951/625000000) ≤ Real.cos (815/1024) ∧ Real.cos (815/1024) ≤ (6996431217/10000000000)) ∧ ((1786231197/2500000000) ≤ Real.sin (815/1024) ∧ Real.sin (815/1024) ≤ (7144924789/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (2824741/4194304) ≤ (((2:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (73/128) 73 128 (2824741/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (11360321/16777216) :=
  rpow_hi 2 (by norm_num) (9/16) 72 128 (11360321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((1520900261/5000000000) ≤ Real.cos (323/256) ∧ Real.cos (323/256) ≤ (3041800523/10000000000)) ∧ ((4763072789/5000000000) ≤ Real.sin (323/256) ∧ Real.sin (323/256) ≤ (9526145579/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (8966265/16777216) ≤ (((3:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (73/128) 73 128 (8966265/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4521779/8388608) :=
  rpow_hi 3 (by norm_num) (9/16) 72 128 (4521779/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((-214871757/10000000000) ≤ Real.cos (3261/2048) ∧ Real.cos (3261/2048) ≤ (-53717939/2500000000)) ∧ ((9997691239/10000000000) ≤ Real.sin (3261/2048) ∧ Real.sin (3261/2048) ≤ (249942281/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (7609523/16777216) ≤ (((4:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (73/128) 73 128 (7609523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3846195/8388608) :=
  rpow_hi 4 (by norm_num) (9/16) 72 128 (3846195/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-1369030787/5000000000) ≤ Real.cos (3785/2048) ∧ Real.cos (3785/2048) ≤ (-2738061573/10000000000)) ∧ ((961784897/1000000000) ≤ Real.sin (3785/2048) ∧ Real.sin (3785/2048) ≤ (9617848971/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (3350105/8388608) ≤ (((5:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (73/128) 73 128 (3350105/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6784993/16777216) :=
  rpow_hi 5 (by norm_num) (9/16) 72 128 (6784993/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((-1169546139/2500000000) ≤ Real.cos (2107/1024) ∧ Real.cos (2107/1024) ≤ (-935636911/2000000000)) ∧ ((353529833/400000000) ≤ Real.sin (2107/1024) ∧ Real.sin (2107/1024) ≤ (4419122913/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (3019259/8388608) ≤ (((6:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (73/128) 73 128 (3019259/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6123645/16777216) :=
  rpow_hi 6 (by norm_num) (9/16) 72 128 (6123645/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-6163246351/10000000000) ≤ Real.cos (4577/2048) ∧ Real.cos (4577/2048) ≤ (-123264927/200000000)) ∧ ((7874921867/10000000000) ≤ Real.sin (4577/2048) ∧ Real.sin (4577/2048) ≤ (1968730467/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (5530313/16777216) ≤ (((7:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (73/128) 73 128 (5530313/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (5615035/16777216) :=
  rpow_hi 7 (by norm_num) (9/16) 72 128 (5615035/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-911701093/1250000000) ≤ Real.cos (4891/2048) ∧ Real.cos (4891/2048) ≤ (-7293608743/10000000000)) ∧ ((3420645827/5000000000) ≤ Real.sin (4891/2048) ∧ Real.sin (4891/2048) ≤ (1368258331/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (5124791/16777216) ≤ (((8:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (73/128) 73 128 (5124791/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1302183/4194304) :=
  rpow_hi 8 (by norm_num) (9/16) 72 128 (1302183/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((-8149489917/10000000000) ≤ Real.cos (323/128) ∧ Real.cos (323/128) ≤ (-2037372479/2500000000)) ∧ ((2897663459/5000000000) ≤ Real.sin (323/128) ∧ Real.sin (323/128) ≤ (5795326919/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (2395925/8388608) ≤ (((9:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (73/128) 73 128 (2395925/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4874821/16777216) :=
  rpow_hi 9 (by norm_num) (9/16) 72 128 (4874821/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((-878987609/1000000000) ≤ Real.cos (677/256) ∧ Real.cos (677/256) ≤ (-8789876089/10000000000)) ∧ ((4768446113/10000000000) ≤ Real.sin (677/256) ∧ Real.sin (677/256) ≤ (2384223057/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (4512395/16777216) ≤ (((10:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (73/128) 73 128 (4512395/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1148577/4194304) :=
  rpow_hi 10 (by norm_num) (9/16) 72 128 (1148577/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp27 : (11237943/16777216) ≤ (((2:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (37/64) 74 128 (11237943/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp28 : (((2:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (11298969/16777216) :=
  rpow_hi 2 (by norm_num) (73/128) 73 128 (11298969/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (8889637/16777216) ≤ (((3:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (37/64) 74 128 (8889637/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp30 : (((3:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (4483135/8388608) :=
  rpow_hi 3 (by norm_num) (73/128) 73 128 (4483135/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp31 : (7527553/16777216) ≤ (((4:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (37/64) 74 128 (7527553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((4:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (951191/2097152) :=
  rpow_hi 4 (by norm_num) (73/128) 73 128 (951191/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp33 : (6616491/16777216) ≤ (((5:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (37/64) 74 128 (6616491/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp34 : (((5:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (6700215/16777216) :=
  rpow_hi 5 (by norm_num) (73/128) 73 128 (6700215/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (2977289/8388608) ≤ (((6:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (37/64) 74 128 (2977289/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp36 : (((6:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (6038523/16777216) :=
  rpow_hi 6 (by norm_num) (73/128) 73 128 (6038523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp37 : (5446875/16777216) ≤ (((7:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (37/64) 74 128 (5446875/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((7:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (2765159/8388608) :=
  rpow_hi 7 (by norm_num) (73/128) 73 128 (2765159/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp39 : (157569/524288) ≤ (((8:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (37/64) 74 128 (157569/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp40 : (((8:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (1281199/4194304) :=
  rpow_hi 8 (by norm_num) (73/128) 73 128 (1281199/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt41 : ((3473712933/5000000000) ≤ Real.cos (411/512) ∧ Real.cos (411/512) ≤ (6947425867/10000000000)) ∧ ((7192584641/10000000000) ≤ Real.sin (411/512) ∧ Real.sin (411/512) ≤ (3596292321/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt42 : ((73599053/250000000) ≤ Real.cos (2605/2048) ∧ Real.cos (2605/2048) ≤ (2943962121/10000000000)) ∧ ((9556834571/10000000000) ≤ Real.sin (2605/2048) ∧ Real.sin (2605/2048) ≤ (2389208643/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt43 : ((-341774847/10000000000) ≤ Real.cos (3287/2048) ∧ Real.cos (3287/2048) ≤ (-170887423/5000000000)) ∧ ((9994157791/10000000000) ≤ Real.sin (3287/2048) ∧ Real.sin (3287/2048) ≤ (312317431/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt44 : ((-2883325023/10000000000) ≤ Real.cos (477/256) ∧ Real.cos (477/256) ≤ (-1441662511/5000000000)) ∧ ((2393825871/2500000000) ≤ Real.sin (477/256) ∧ Real.sin (477/256) ≤ (1915060697/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt45 : ((-4828538299/10000000000) ≤ Real.cos (4249/2048) ∧ Real.cos (4249/2048) ≤ (-2414269149/5000000000)) ∧ ((8757009643/10000000000) ≤ Real.sin (4249/2048) ∧ Real.sin (4249/2048) ≤ (2189252411/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt46 : ((-126090087/200000000) ≤ Real.cos (2307/1024) ∧ Real.cos (2307/1024) ≤ (-6304504349/10000000000)) ∧ ((7762295079/10000000000) ≤ Real.sin (2307/1024) ∧ Real.sin (2307/1024) ≤ (194057377/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt47 : ((-475253/640000) ≤ Real.cos (4931/2048) ∧ Real.cos (4931/2048) ≤ (-1856457031/2500000000)) ∧ ((837192823/1250000000) ≤ Real.sin (4931/2048) ∧ Real.sin (4931/2048) ≤ (1339508517/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt48 : ((-129165897/156250000) ≤ Real.cos (2605/1024) ∧ Real.cos (2605/1024) ≤ (-8266617407/10000000000)) ∧ ((5626991793/10000000000) ≤ Real.sin (2605/1024) ∧ Real.sin (2605/1024) ≤ (2813495897/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt49 : ((-8890286763/10000000000) ≤ Real.cos (1365/512) ∧ Real.cos (1365/512) ≤ (-4445143381/5000000000)) ∧ ((4578515183/10000000000) ≤ Real.sin (1365/512) ∧ Real.sin (1365/512) ≤ (286157199/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt50 : ((-373617303/400000000) ≤ Real.cos (2843/1024) ∧ Real.cos (2843/1024) ≤ (-4670216287/5000000000)) ∧ ((1785799493/5000000000) ≤ Real.sin (2843/1024) ∧ Real.sin (2843/1024) ≤ (3571598987/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp51 : (8347/32768) ≤ (((11:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (73/128) 73 128 (8347/32768) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp52 : (((11:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4354485/16777216) :=
  rpow_hi 11 (by norm_num) (9/16) 72 128 (4354485/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (588787/2097152) ≤ (((9:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (37/64) 74 128 (588787/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp54 : (((9:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (4791855/16777216) :=
  rpow_hi 9 (by norm_num) (73/128) 73 128 (4791855/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp55 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (19/32) 38 64 (1389611/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((2:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (2809487/4194304) :=
  rpow_hi 2 (by norm_num) (37/64) 37 64 (2809487/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp57 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (19/32) 38 64 (4369171/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp58 : (((3:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (4444821/8388608) :=
  rpow_hi 3 (by norm_num) (37/64) 37 64 (4444821/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (19/32) 38 64 (7366253/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp60 : (((4:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (3763779/8388608) :=
  rpow_hi 4 (by norm_num) (37/64) 37 64 (3763779/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp61 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (19/32) 38 64 (6452177/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((5:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (413531/1048576) :=
  rpow_hi 5 (by norm_num) (37/64) 37 64 (413531/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp63 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (19/32) 38 64 (5790185/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp64 : (((6:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (5954583/16777216) :=
  rpow_hi 6 (by norm_num) (37/64) 37 64 (5954583/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (19/32) 38 64 (1320939/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp66 : (((7:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (170215/524288) :=
  rpow_hi 7 (by norm_num) (37/64) 37 64 (170215/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp67 : (4881013/16777216) ≤ (((8:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (19/32) 38 64 (4881013/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((8:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (5042213/16777216) :=
  rpow_hi 8 (by norm_num) (37/64) 37 64 (5042213/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp69 : (142229/524288) ≤ (((9:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (19/32) 38 64 (142229/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp70 : (((9:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (4710301/16777216) :=
  rpow_hi 9 (by norm_num) (37/64) 37 64 (4710301/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (2137665/8388608) ≤ (((10:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (19/32) 38 64 (2137665/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp72 : (((10:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (4431953/16777216) :=
  rpow_hi 10 (by norm_num) (37/64) 37 64 (4431953/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp73 : (2020053/8388608) ≤ (((11:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (19/32) 38 64 (2020053/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((11:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (4194353/16777216) :=
  rpow_hi 11 (by norm_num) (37/64) 37 64 (4194353/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (73/128)) (h3 : (183/160) ≤ t) (h4 : t ≤ (369/320)) : ZC σ t := by
  refine ⟨10, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (183/160) ≤ t ∧ t ≤ (369/320) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-55/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2824741/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (25969/32768) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (26191/32768) := imul_nn (25969/32768) (26191/32768) hT hL2 (by norm_num)
  have hd2 := dtrig _ (815/1024) (111/32768) (by norm_num) hx2
  have hc2 : (697218799/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7020634301/10000000000) := cos_encl2 _ (815/1024) (isub (697218799/1000000000) (7020634301/10000000000) (imul_nn (3498195537/5000000000) (6996431217/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-6050771/2500000000) (6050771/2500000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1780295931/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (7168624859/10000000000) := sin_encl2 _ (815/1024) (iadd (1780295931/2500000000) (7168624859/10000000000) (imul_nn (3572441897/5000000000) (7144924789/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-2370007/1000000000) (2370007/1000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2347782287/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2376933673/5000000000) := imul_nn (2347782287/5000000000) (2376933673/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (119897721/250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4854075881/10000000000) := imul_nn (119897721/250000000) (4854075881/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (7347782287/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7376933673/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (119897721/250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4854075881/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8966265/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1317575/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1328441/1048576) := imul_nn (1317575/1048576) (1328441/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (323/256) (5433/1048576) (by norm_num) hx3
  have hc3 : (2992401753/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3091158461/10000000000) := cos_encl2 _ (323/256) (isub (2992401753/10000000000) (3091158461/10000000000) (imul_nn (3041759691/10000000000) (3041800523/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-24678969/5000000000) (24678969/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (2377564297/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9541906099/10000000000) := sin_encl2 _ (323/256) (iadd (2377564297/2500000000) (9541906099/10000000000) (imul_nn (2381504427/2500000000) (9526145579/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-394013/250000000) (394013/250000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1599232381/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1666252067/10000000000) := imul_nn (1599232381/10000000000) (1666252067/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2541288321/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5143450573/10000000000) := imul_nn (2541288321/5000000000) (5143450573/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (3258959391/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16420119413/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (4939242741/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4998763227/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7609523/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1662595/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1676669/1048576) := imul_nn (1662595/1048576) (1676669/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3261/2048) (7037/1048576) (by norm_num) hx4
  have hc4 : (-11278653/400000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-147772349/10000000000) := cos_encl2 _ (3261/2048) (isub (-11278653/400000000) (-147772349/10000000000) (imul_py (-214871757/10000000000) (-214866917/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-8386821/1250000000) (8386821/1250000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (312375753/312500000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4999566623/5000000000) := sin_encl2 _ (3261/2048) (iadd (312375753/312500000) (4999566623/5000000000) (imul_nn (4998733051/5000000000) (249942281/250000000) pt6.2 hd4.1 (by norm_num)) (imul_nx (-721003/5000000000) (721003/5000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-129282173/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-67024057/10000000000) := imul_px (-129282173/10000000000) (-67024057/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (453382583/1000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2292312163/5000000000) := imul_nn (453382583/1000000000) (2292312163/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (8082757391/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4088273839/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (900769457/625000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (729107539/500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3350105/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1929805/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1946035/1048576) := imul_nn (1929805/1048576) (1946035/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3785/2048) (8115/1048576) (by norm_num) hx5
  have hc5 : (-2812494753/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1331773199/5000000000) := cos_encl2 _ (3785/2048) (isub (-2812494753/10000000000) (-1331773199/5000000000) (imul_py (-1369030787/5000000000) (-2737979577/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-74433179/10000000000) (74433179/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (1919274181/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4819519507/5000000000) := sin_encl2 _ (3785/2048) (iadd (1919274181/2000000000) (4819519507/5000000000) (imul_nn (2404390237/2500000000) (9617848971/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-21190043/10000000000) (21190043/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-227484193/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-132965447/1250000000) := imul_px (-227484193/2000000000) (-132965447/1250000000) hp5 hc5 (by norm_num)
  have hi5 : (1916220793/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1949096091/5000000000) := imul_nn (1916220793/5000000000) (1949096091/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (15028093817/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (764468589/500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (9122376449/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9240171481/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3019259/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (2148649/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2166487/1048576) := imul_nn (2148649/1048576) (2166487/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (2107/1024) (8919/1048576) (by norm_num) hx6
  have hc6 : (-950672219/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-920567757/2000000000) := cos_encl2 _ (2107/1024) (isub (-950672219/2000000000) (-920567757/2000000000) (imul_py (-1169546139/2500000000) (-1169503831/2500000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-75176539/10000000000) (75176539/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (8798134303/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (2219509407/2500000000) := sin_encl2 _ (2107/1024) (iadd (8798134303/10000000000) (2219509407/2500000000) (imul_nn (1767585221/2000000000) (4419122913/5000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-19895901/5000000000) (19895901/5000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-433741449/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1656670859/10000000000) := imul_px (-433741449/2500000000) (-1656670859/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (316665723/1000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1620231591/5000000000) := imul_nn (316665723/1000000000) (1620231591/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (13293128021/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (13632700921/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (1338213133/625000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (84846899/39062500) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5530313/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5615035/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (2333747/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2353101/1048576) := imul_nn (2333747/1048576) (2353101/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4577/2048) (9677/1048576) (by norm_num) hx7
  have hc7 : (-6235921693/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-6090308549/10000000000) := cos_encl2 _ (4577/2048) (isub (-6235921693/10000000000) (-6090308549/10000000000) (imul_py (-6163246351/10000000000) (-6162983891/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-36337671/5000000000) (36337671/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (3908853863/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (7931800659/10000000000) := sin_encl2 _ (4577/2048) (iadd (3908853863/5000000000) (7931800659/10000000000) (imul_nn (7874586517/10000000000) (1968730467/2500000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-56878791/10000000000) (56878791/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-2087051783/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-2007562669/10000000000) := imul_px (-2087051783/10000000000) (-2007562669/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (515393861/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (265463223/1000000000) := imul_nn (515393861/2000000000) (265463223/1000000000) hp7 hs7 (by norm_num)
  have hS7 : (5603038119/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2906284563/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (23988379433/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (12187719187/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5124791/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1302183/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (623473/262144) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (628623/262144) := imul_nn (623473/262144) (628623/262144) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4891/2048) (2575/262144) (by norm_num) hx8
  have hc8 : (-1472161939/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3613027959/5000000000) := cos_encl2 _ (4891/2048) (isub (-1472161939/2000000000) (-3613027959/5000000000) (imul_py (-911701093/1250000000) (-7293256869/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-67200951/10000000000) (67200951/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (6769317609/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (6912935647/10000000000) := sin_encl2 _ (4891/2048) (iadd (6769317609/10000000000) (6912935647/10000000000) (imul_nn (6840961601/10000000000) (1368258331/2000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-8955499/1250000000) (8955499/1250000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-228527099/1000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1103640387/5000000000) := imul_px (-228527099/1000000000) (-1103640387/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (16542119/80000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2146221943/10000000000) := imul_nn (16542119/80000000) (2146221943/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (69693791/78125000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (4708928739/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (6514036077/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (26521660317/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2395925/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4874821/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (1317575/524288) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1328441/524288) := imul_nn (1317575/524288) (1328441/524288) hT hL9 (by norm_num)
  have hd9 := dtrig _ (323/128) (5433/524288) (by norm_num) hx9
  have hc9 : (-4104772359/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-505562347/625000000) := cos_encl2 _ (323/128) (isub (-4104772359/5000000000) (-505562347/625000000) (imul_py (-8149489917/10000000000) (-8149052353/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-60054801/10000000000) (60054801/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (2855282823/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (1469944257/2500000000) := sin_encl2 _ (323/128) (iadd (2855282823/5000000000) (1469944257/2500000000) (imul_nn (1159003151/2000000000) (5795326919/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-84450109/10000000000) (84450109/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-29817269/125000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2310351307/10000000000) := imul_px (-29817269/125000000) (-2310351307/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (163103187/1000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1708439621/10000000000) := imul_nn (163103187/1000000000) (1708439621/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (408463983/625000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (7107506171/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (13843588089/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (14115049969/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4512395/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1148577/4194304) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (1380755/524288) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (1392237/524288) := imul_nn (1380755/524288) (1392237/524288) hT hL10 (by norm_num)
  have hd10 := dtrig _ (677/256) (5741/524288) (by norm_num) hx10
  have hc10 : (-8842090997/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8737134209/10000000000) := cos_encl2 _ (677/256) (isub (-8842090997/10000000000) (-8737134209/10000000000) (imul_py (-878987609/1000000000) (-2197337279/2500000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-52214907/10000000000) (52214907/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (583988789/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1216174009/2500000000) := sin_encl2 _ (677/256) (iadd (583988789/1250000000) (1216174009/2500000000) (imul_nn (2384080117/5000000000) (2384223057/5000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-48124961/5000000000) (48124961/5000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-484267347/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-587484251/2500000000) := imul_px (-484267347/2000000000) (-587484251/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (3141389/25000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1332158561/10000000000) := imul_nn (3141389/25000000) (1332158561/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (4114086993/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (4757569167/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (14471865889/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (29562258499/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have e1 := imul_py (-2081436511/10000000000) (-883885877/5000000000) hM hS10 (by norm_num)
  have e2 := imul_nn (33104393221/10000000000) (8522244833/2500000000) hT hI10 (by norm_num)
  have e3 := icmul (-484267347/200000000) (-587484251/250000000) (((10:ℕ)):ℝ) (by positivity) hr10 (by norm_num)
  have hPR : (85119867/125000000) ≤ PRe 10 σ t ∧ PRe 10 σ t ≤ (4410918769/5000000000) := iadd (85119867/125000000) (4410918769/5000000000) (iadd (3102295671/1000000000) (16160603789/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (2352743499/5000000000) (2743035973/5000000000) hT hS10 (by norm_num)
  have f2 := imul_py (-6466744047/5000000000) (-3109189937/2500000000) hM hI10 (by norm_num)
  have f3 := icmul (3141389/2500000) (1332158561/1000000000) (((10:ℕ)):ℝ) (by positivity) hi10 (by norm_num)
  have hPI : (238791321/625000000) ≤ PIm 10 σ t ∧ PIm 10 σ t ≤ (146350101/250000000) := isub (238791321/625000000) (146350101/250000000) (isub (8571123373/5000000000) (460489001/250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (85119867/125000000)^2 ≤ PRe 10 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (238791321/625000000)^2 ≤ PIm 10 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 10 σ t (9/16) (73/128) (369/320) (1148577/4194304) (85119867/125000000) (238791321/625000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp10.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx1 (σ t : ℝ) (h1 : (73/128) ≤ σ) (h2 : σ ≤ (37/64)) (h3 : (183/160) ≤ t) (h4 : t ≤ (369/320)) : ZC σ t := by
  refine ⟨8, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (183/160) ≤ t ∧ t ≤ (369/320) := ⟨h3, h4⟩
  have hM : (-55/128) ≤ σ - 1 ∧ σ - 1 ≤ (-27/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11237943/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11298969/16777216) := rpow_mid 2 (by norm_num) rp27 rp28 h1 h2
  have hx2 : (25969/32768) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (26191/32768) := imul_nn (25969/32768) (26191/32768) hT hL2 (by norm_num)
  have hd2 := dtrig _ (815/1024) (111/32768) (by norm_num) hx2
  have hc2 : (697218799/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7020634301/10000000000) := cos_encl2 _ (815/1024) (isub (697218799/1000000000) (7020634301/10000000000) (imul_nn (3498195537/5000000000) (6996431217/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-6050771/2500000000) (6050771/2500000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1780295931/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (7168624859/10000000000) := sin_encl2 _ (815/1024) (iadd (1780295931/2500000000) (7168624859/10000000000) (imul_nn (3572441897/5000000000) (7144924789/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-2370007/1000000000) (2370007/1000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (583775723/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (59102423/125000000) := imul_nn (583775723/1250000000) (59102423/125000000) hp2 hc2 (by norm_num)
  have hi2 : (4770008133/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2413930597/5000000000) := imul_nn (4770008133/10000000000) (2413930597/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (1833775723/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (184102423/125000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4770008133/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2413930597/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8889637/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4483135/8388608) := rpow_mid 3 (by norm_num) rp29 rp30 h1 h2
  have hx3 : (1317575/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1328441/1048576) := imul_nn (1317575/1048576) (1328441/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (323/256) (5433/1048576) (by norm_num) hx3
  have hc3 : (2992401753/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3091158461/10000000000) := cos_encl2 _ (323/256) (isub (2992401753/10000000000) (3091158461/10000000000) (imul_nn (3041759691/10000000000) (3041800523/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-24678969/5000000000) (24678969/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (2377564297/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9541906099/10000000000) := sin_encl2 _ (323/256) (iadd (2377564297/2500000000) (9541906099/10000000000) (imul_nn (2381504427/2500000000) (9526145579/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-394013/250000000) (394013/250000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1585564931/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (826005977/5000000000) := imul_nn (1585564931/10000000000) (826005977/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (5039139639/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5099493647/10000000000) := imul_nn (5039139639/10000000000) (5099493647/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (3251154143/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8190102897/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2452286943/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9927354841/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7527553/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (951191/2097152) := rpow_mid 4 (by norm_num) rp31 rp32 h1 h2
  have hx4 : (1662595/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1676669/1048576) := imul_nn (1662595/1048576) (1676669/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3261/2048) (7037/1048576) (by norm_num) hx4
  have hc4 : (-11278653/400000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-147772349/10000000000) := cos_encl2 _ (3261/2048) (isub (-11278653/400000000) (-147772349/10000000000) (imul_py (-214871757/10000000000) (-214866917/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-8386821/1250000000) (8386821/1250000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (312375753/312500000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4999566623/5000000000) := sin_encl2 _ (3261/2048) (iadd (312375753/312500000) (4999566623/5000000000) (imul_nn (4998733051/5000000000) (249942281/250000000) pt6.2 hd4.1 (by norm_num)) (imul_nx (-721003/5000000000) (721003/5000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-127889553/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-8287759/1250000000) := imul_px (-127889553/10000000000) (-8287759/1250000000) hp4 hc4 (by norm_num)
  have hi4 : (70077927/156250000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2267619503/5000000000) := imul_nn (70077927/156250000) (2267619503/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (8063940581/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (8156951861/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (142941351/100000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14462593847/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6616491/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6700215/16777216) := rpow_mid 5 (by norm_num) rp33 rp34 h1 h2
  have hx5 : (1929805/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1946035/1048576) := imul_nn (1929805/1048576) (1946035/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3785/2048) (8115/1048576) (by norm_num) hx5
  have hc5 : (-2812494753/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1331773199/5000000000) := cos_encl2 _ (3785/2048) (isub (-2812494753/10000000000) (-1331773199/5000000000) (imul_py (-1369030787/5000000000) (-2737979577/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-74433179/10000000000) (74433179/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (1919274181/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4819519507/5000000000) := sin_encl2 _ (3785/2048) (iadd (1919274181/2000000000) (4819519507/5000000000) (imul_nn (2404390237/2500000000) (9617848971/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-21190043/10000000000) (21190043/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-280802243/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-105043237/1000000000) := imul_px (-280802243/2500000000) (-105043237/1000000000) hp5 hc5 (by norm_num)
  have hi5 : (3784555299/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (3849484551/10000000000) := imul_nn (3784555299/10000000000) (3849484551/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (1500467219/1000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1907933919/1250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (18078690399/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9156039199/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (2977289/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6038523/16777216) := rpow_mid 6 (by norm_num) rp35 rp36 h1 h2
  have hx6 : (2148649/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2166487/1048576) := imul_nn (2148649/1048576) (2166487/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (2107/1024) (8919/1048576) (by norm_num) hx6
  have hc6 : (-950672219/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-920567757/2000000000) := cos_encl2 _ (2107/1024) (isub (-950672219/2000000000) (-920567757/2000000000) (imul_py (-1169546139/2500000000) (-1169503831/2500000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-75176539/10000000000) (75176539/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (8798134303/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (2219509407/2500000000) := sin_encl2 _ (2107/1024) (iadd (8798134303/10000000000) (2219509407/2500000000) (imul_nn (1767585221/2000000000) (4419122913/5000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-19895901/5000000000) (19895901/5000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1710848827/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-102102617/625000000) := imul_px (-1710848827/10000000000) (-102102617/625000000) hp6 hc6 (by norm_num)
  have hi6 : (1561319141/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3195418979/10000000000) := imul_nn (1561319141/5000000000) (3195418979/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (13293823363/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (340745737/250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (21201328681/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (21507497377/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5446875/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2765159/8388608) := rpow_mid 7 (by norm_num) rp37 rp38 h1 h2
  have hx7 : (2333747/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2353101/1048576) := imul_nn (2333747/1048576) (2353101/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4577/2048) (9677/1048576) (by norm_num) hx7
  have hc7 : (-6235921693/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-6090308549/10000000000) := cos_encl2 _ (4577/2048) (isub (-6235921693/10000000000) (-6090308549/10000000000) (imul_py (-6163246351/10000000000) (-6162983891/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-36337671/5000000000) (36337671/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (3908853863/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (7931800659/10000000000) := sin_encl2 _ (4577/2048) (iadd (3908853863/5000000000) (7931800659/10000000000) (imul_nn (7874586517/10000000000) (1968730467/2500000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-56878791/10000000000) (56878791/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-205556333/1000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-247159223/1250000000) := imul_px (-205556333/1000000000) (-247159223/1250000000) hp7 hc7 (by norm_num)
  have hi7 : (2538089559/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2614580391/10000000000) := imul_nn (2538089559/10000000000) (2614580391/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (11238260033/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (728284731/625000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (37092841/15625000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3015259721/1250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (157569/524288) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1281199/4194304) := rpow_mid 8 (by norm_num) rp39 rp40 h1 h2
  have hx8 : (623473/262144) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (628623/262144) := imul_nn (623473/262144) (628623/262144) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4891/2048) (2575/262144) (by norm_num) hx8
  have hc8 : (-1472161939/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3613027959/5000000000) := cos_encl2 _ (4891/2048) (isub (-1472161939/2000000000) (-3613027959/5000000000) (imul_py (-911701093/1250000000) (-7293256869/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-67200951/10000000000) (67200951/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (6769317609/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (6912935647/10000000000) := sin_encl2 _ (4891/2048) (iadd (6769317609/10000000000) (6912935647/10000000000) (imul_nn (6840961601/10000000000) (1368258331/2000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-8955499/1250000000) (8955499/1250000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2248445039/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-108585587/500000000) := imul_px (-2248445039/10000000000) (-108585587/500000000) hp8 hc8 (by norm_num)
  have hi8 : (1017222029/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (263954587/1250000000) := imul_nn (1017222029/5000000000) (263954587/1250000000) hp8 hs8 (by norm_num)
  have hS8 : (4494907497/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (2370210989/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (12886931149/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (819803577/312500000) := SI_step 7 hI7 hi8 (by norm_num)
  have e1 := imul_py (-2036900069/5000000000) (-18962891/50000000) hM hS8 (by norm_num)
  have e2 := imul_nn (29478855003/10000000000) (3781343999/1250000000) hT hI8 (by norm_num)
  have e3 := icmul (-2248445039/1250000000) (-108585587/62500000) (((8:ℕ)):ℝ) (by positivity) hr8 (by norm_num)
  have hPR : (7417494553/10000000000) ≤ PRe 8 σ t ∧ PRe 8 σ t ≤ (70972499/78125000) := iadd (7417494553/10000000000) (70972499/78125000) (iadd (5081010973/2000000000) (826817931/312500000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (10282100899/10000000000) (10932598187/10000000000) hT hS8 (by norm_num)
  have f2 := imul_py (-704518699/625000000) (-2718337039/2500000000) hM hI8 (by norm_num)
  have f3 := icmul (1017222029/625000000) (263954587/156250000) (((8:ℕ)):ℝ) (by positivity) hi8 (by norm_num)
  have hPI : (4262355487/10000000000) ≤ PIm 8 σ t ∧ PIm 8 σ t ≤ (5929344907/10000000000) := isub (4262355487/10000000000) (5929344907/10000000000) (isub (4231089811/2000000000) (22204897371/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7417494553/10000000000)^2 ≤ PRe 8 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (4262355487/10000000000)^2 ≤ PIm 8 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 8 σ t (73/128) (37/64) (369/320) (1281199/4194304) (7417494553/10000000000) (4262355487/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp8.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx2 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (73/128)) (h3 : (369/320) ≤ t) (h4 : t ≤ (93/80)) : ZC σ t := by
  refine ⟨11, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (369/320) ≤ t ∧ t ≤ (93/80) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-55/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2824741/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (838111/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (845345/1048576) := imul_nn (838111/1048576) (845345/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (411/512) (3617/1048576) (by norm_num) hx2
  have hc2 : (6922574143/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (6972236257/10000000000) := cos_encl2 _ (411/512) (isub (6922574143/10000000000) (6972236257/10000000000) (imul_nn (6947384533/10000000000) (6947425867/10000000000) pt41.1 hd2.1 (by norm_num)) (imul_px (-2481039/1000000000) (2481039/1000000000) pt41.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (7168577121/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (7216549371/10000000000) := sin_encl2 _ (411/512) (iadd (7168577121/10000000000) (7216549371/10000000000) (imul_nn (143850837/200000000) (3596292321/5000000000) pt41.2 hd2.1 (by norm_num)) (imul_px (-23964729/10000000000) (23964729/10000000000) pt41.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4662151099/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (922089/1953125) := imul_nn (4662151099/10000000000) (922089/1953125) hp2 hc2 (by norm_num)
  have hi2 : (2413913453/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (977305381/2000000000) := imul_nn (2413913453/5000000000) (977305381/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (14662151099/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (2875214/1953125) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2413913453/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (977305381/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8966265/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1328345/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1339175/1048576) := imul_nn (1328345/1048576) (1339175/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2605/2048) (5415/1048576) (by norm_num) hx3
  have hc3 : (289456997/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (598663003/2000000000) := cos_encl2 _ (2605/2048) (isub (289456997/1000000000) (598663003/2000000000) (imul_nn (183995179/625000000) (2943962121/10000000000) pt42.1 hd3.1 (by norm_num)) (imul_px (-24676447/5000000000) (24676447/5000000000) pt42.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4770752043/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1196504703/1250000000) := sin_encl2 _ (2605/2048) (iadd (4770752043/5000000000) (1196504703/1250000000) (imul_nn (4778353569/5000000000) (2389208643/2500000000) pt42.2 hd3.1 (by norm_num)) (imul_px (-3800763/2500000000) (3800763/2500000000) pt42.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (38673701/250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (64540429/400000000) := imul_nn (38673701/250000000) (64540429/400000000) hp3 hc3 (by norm_num)
  have hi3 : (2549637977/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1289923153/2500000000) := imul_nn (2549637977/5000000000) (1289923153/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (16209099139/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (3266921281/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (496355143/500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10046219517/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7609523/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1676037/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1689851/1048576) := imul_nn (1676037/1048576) (1689851/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3287/2048) (6907/1048576) (by norm_num) hx4
  have hc4 : (-8152133/200000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-68983907/2500000000) := cos_encl2 _ (3287/2048) (isub (-8152133/200000000) (-68983907/2500000000) (imul_py (-341774847/10000000000) (-341767431/10000000000) pt43.1 hd4.1 (by norm_num)) (imul_px (-65831803/10000000000) (65831803/10000000000) pt43.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (2497922423/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9996409073/10000000000) := sin_encl2 _ (3287/2048) (iadd (2497922423/2500000000) (9996409073/10000000000) (imul_nn (9993940973/10000000000) (312317431/312500000) pt43.2 hd4.1 (by norm_num)) (imul_nx (-2251281/10000000000) (2251281/10000000000) pt43.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-37377707/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-125154167/10000000000) := imul_px (-37377707/2000000000) (-125154167/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (906371981/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4583375287/10000000000) := imul_nn (906371981/2000000000) (4583375287/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (4005552651/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (8104726119/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2891792553/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3657398701/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3350105/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (15201/8192) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (15327/8192) := imul_nn (15201/8192) (15327/8192) hT hL5 (by norm_num)
  have hd5 := dtrig _ (477/256) (63/8192) (by norm_num) hx5
  have hc5 : (-1478481611/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2809601559/10000000000) := cos_encl2 _ (477/256) (isub (-1478481611/5000000000) (-2809601559/10000000000) (imul_py (-2883325023/10000000000) (-1441619879/5000000000) pt44.1 hd5.1 (by norm_num)) (imul_px (-73638199/10000000000) (73638199/10000000000) pt44.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (119410579/125000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4798738747/5000000000) := sin_encl2 _ (477/256) (iadd (119410579/125000000) (4798738747/5000000000) (imul_nn (9575020329/10000000000) (1915060697/2000000000) pt44.2 hd5.1 (by norm_num)) (imul_nx (-22174009/10000000000) (22174009/10000000000) pt44.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-298961621/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1122052697/10000000000) := imul_px (-298961621/2500000000) (-1122052697/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (3815059449/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (3881383993/10000000000) := imul_nn (3815059449/10000000000) (3881383993/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (370659103/250000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (15087399541/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (9137011107/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (18510978797/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3019259/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (1083243/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1092245/524288) := imul_nn (1083243/524288) (1092245/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4249/2048) (4501/524288) (by norm_num) hx6
  have hc6 : (-4903717019/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4753181641/10000000000) := cos_encl2 _ (4249/2048) (isub (-4903717019/10000000000) (-4753181641/10000000000) (imul_py (-4828538299/10000000000) (-4828360361/10000000000) pt45.1 hd6.1 (by norm_num)) (imul_px (-469867/62500000) (469867/62500000) pt45.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (2178808513/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (8798462531/10000000000) := sin_encl2 _ (4249/2048) (iadd (2178808513/2500000000) (8798462531/10000000000) (imul_nn (8756686939/10000000000) (2189252411/2500000000) pt45.2 hd6.1 (by norm_num)) (imul_nx (-41452887/10000000000) (41452887/10000000000) pt45.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-22373067/125000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1710782819/10000000000) := imul_px (-22373067/125000000) (-1710782819/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (3136819463/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (642283691/2000000000) := imul_nn (3136819463/10000000000) (642283691/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (325912969/250000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (6688308361/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (21410841677/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (5430599313/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5530313/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5615035/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (1176365/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1186003/524288) := imul_nn (1176365/524288) (1186003/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2307/1024) (4819/524288) (by norm_num) hx7
  have hc7 : (-6375851587/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-6232890797/10000000000) := cos_encl2 _ (2307/1024) (isub (-6375851587/10000000000) (-6232890797/10000000000) (imul_py (-126090087/200000000) (-3152119017/5000000000) pt46.1 hd7.1 (by norm_num)) (imul_px (-71347237/10000000000) (71347237/10000000000) pt46.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (7704019249/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1564048603/2000000000) := sin_encl2 _ (2307/1024) (iadd (7704019249/10000000000) (1564048603/2000000000) (imul_nn (485122949/625000000) (194057377/250000000) pt46.2 hd7.1 (by norm_num)) (imul_nx (-11589587/2000000000) (11589587/2000000000) pt46.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-2133883823/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-2054562389/10000000000) := imul_px (-2133883823/10000000000) (-2054562389/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1269746953/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (654323969/2500000000) := imul_nn (1269746953/5000000000) (654323969/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (10902634937/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (11322054333/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (23950335583/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3042461641/1250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5124791/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1302183/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (1257167/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1267505/524288) := imul_nn (1257167/524288) (1267505/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4931/2048) (5169/524288) (by norm_num) hx8
  have hc8 : (-936482471/1250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7359435579/10000000000) := cos_encl2 _ (4931/2048) (isub (-936482471/1250000000) (-7359435579/10000000000) (imul_py (-475253/640000) (-3712733611/5000000000) pt47.1 hd8.1 (by norm_num)) (imul_px (-66031643/10000000000) (66031643/10000000000) pt47.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3312002603/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (6770754457/10000000000) := sin_encl2 _ (4931/2048) (iadd (3312002603/5000000000) (6770754457/10000000000) (imul_nn (3348608539/5000000000) (1339508517/2000000000) pt47.2 hd8.1 (by norm_num)) (imul_nx (-2287871/312500000) (2287871/312500000) pt47.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2325957401/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-449604621/2000000000) := imul_px (-2325957401/10000000000) (-449604621/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (2023377553/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1051039857/5000000000) := imul_nn (2023377553/10000000000) (1051039857/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (268021173/312500000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (2268507807/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1623357071/625000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (13220886421/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2395925/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4874821/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (1328345/524288) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1339175/524288) := imul_nn (1328345/524288) (1339175/524288) hT hL9 (by norm_num)
  have hd9 := dtrig _ (2605/1024) (5415/524288) (by norm_num) hx9
  have hc9 : (-2081183657/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8208059271/10000000000) := cos_encl2 _ (2605/1024) (isub (-2081183657/2500000000) (-8208059271/10000000000) (imul_py (-129165897/156250000) (-8266176491/10000000000) pt48.1 hd9.1 (by norm_num)) (imul_px (-2905861/500000000) (2905861/500000000) pt48.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (5541311621/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (8925581/15625000) := sin_encl2 _ (2605/1024) (iadd (5541311621/10000000000) (8925581/15625000) (imul_nn (5626691667/10000000000) (2813495897/5000000000) pt48.2 hd9.1 (by norm_num)) (imul_nx (-42690023/5000000000) (42690023/5000000000) pt48.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2418851327/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-23443573/100000000) := imul_px (-2418851327/10000000000) (-23443573/100000000) hp9 hc9 (by norm_num)
  have hi9 : (12661521/80000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1659798039/10000000000) := imul_nn (12661521/80000000) (1659798039/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (6157826209/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (841209241/1250000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (27556403261/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (28101570881/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4512395/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1148577/4194304) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (2784145/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2806895/1048576) := imul_nn (2784145/1048576) (2806895/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (1365/512) (11375/1048576) (by norm_num) hx10
  have hc10 : (-558747169/625000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-2210023929/2500000000) := cos_encl2 _ (1365/512) (isub (-558747169/625000000) (-2210023929/2500000000) (imul_py (-8890286763/10000000000) (-8889763657/10000000000) pt49.1 hd10.1 (by norm_num)) (imul_px (-49667941/10000000000) (49667941/10000000000) pt49.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (1120450887/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2337478709/5000000000) := sin_encl2 _ (1365/512) (iadd (1120450887/2500000000) (2337478709/5000000000) (imul_nn (2289122891/5000000000) (286157199/625000000) pt49.2 hd10.1 (by norm_num)) (imul_nx (-48221117/5000000000) (48221117/5000000000) pt49.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-1224067969/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2377629501/10000000000) := imul_px (-1224067969/5000000000) (-2377629501/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (602712271/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (64010007/500000000) := imul_nn (602712271/5000000000) (64010007/500000000) hp10 hs10 (by norm_num)
  have hS10 : (3709690271/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (4352044427/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (28761827803/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (29381771021/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (8347/32768) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4354485/16777216) := rpow_mid 11 (by norm_num) rp51 rp52 h1 h2
  have hx11 : (2899389/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2923075/1048576) := imul_nn (2899389/1048576) (2923075/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (2843/1024) (11843/1048576) (by norm_num) hx11
  have hc11 : (-4690385759/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1859899577/2000000000) := cos_encl2 _ (2843/1024) (isub (-4690385759/5000000000) (-1859899577/2000000000) (imul_py (-373617303/400000000) (-2334959207/2500000000) pt50.1 hd11.1 (by norm_num)) (imul_px (-40338943/10000000000) (40338943/10000000000) pt50.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (3465876929/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1838546621/5000000000) := sin_encl2 _ (2843/1024) (iadd (3465876929/10000000000) (1838546621/5000000000) (imul_nn (223210699/625000000) (3571598987/10000000000) pt50.2 hd11.1 (by norm_num)) (imul_nx (-21098851/2000000000) (21098851/2000000000) pt50.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2434756093/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-473772637/2000000000) := imul_px (-2434756093/10000000000) (-473772637/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (110357951/1250000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (38175219/400000000) := imul_nn (110357951/1250000000) (38175219/400000000) hp11 hs11 (by norm_num)
  have hS11 : (637467089/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (991590621/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (29644691411/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3792018937/1250000000) := SI_step 10 hI10 hi11 (by norm_num)
  have e1 := imul_py (-433820897/5000000000) (-547823279/10000000000) hM hS11 (by norm_num)
  have e2 := imul_nn (34184034783/10000000000) (7053155223/2000000000) hT hI11 (by norm_num)
  have e3 := icmul (-26782317023/10000000000) (-5211499007/2000000000) (((11:ℕ)):ℝ) (by positivity) hr11 (by norm_num)
  have hPR : (3267037983/5000000000) ≤ PRe 11 σ t ∧ PRe 11 σ t ≤ (8660457801/10000000000) := iadd (3267037983/5000000000) (8660457801/10000000000) (iadd (33316392989/10000000000) (8679488209/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (735079237/5000000000) (1152724097/5000000000) hT hS11 (by norm_num)
  have f2 := imul_py (-331801657/250000000) (-636897667/500000000) hM hI11 (by norm_num)
  have f3 := icmul (1213937461/1250000000) (419927409/400000000) (((11:ℕ)):ℝ) (by positivity) hi11 (by norm_num)
  have hPI : (3709926589/10000000000) ≤ PIm 11 σ t ∧ PIm 11 σ t ≤ (2933007393/5000000000) := isub (3709926589/10000000000) (2933007393/5000000000) (isub (7104055907/5000000000) (7788757237/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3267037983/5000000000)^2 ≤ PRe 11 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3709926589/10000000000)^2 ≤ PIm 11 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 11 σ t (9/16) (73/128) (93/80) (4354485/16777216) (3267037983/5000000000) (3709926589/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp11.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx3 (σ t : ℝ) (h1 : (73/128) ≤ σ) (h2 : σ ≤ (37/64)) (h3 : (369/320) ≤ t) (h4 : t ≤ (93/80)) : ZC σ t := by
  refine ⟨9, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (369/320) ≤ t ∧ t ≤ (93/80) := ⟨h3, h4⟩
  have hM : (-55/128) ≤ σ - 1 ∧ σ - 1 ≤ (-27/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11237943/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11298969/16777216) := rpow_mid 2 (by norm_num) rp27 rp28 h1 h2
  have hx2 : (838111/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (845345/1048576) := imul_nn (838111/1048576) (845345/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (411/512) (3617/1048576) (by norm_num) hx2
  have hc2 : (6922574143/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (6972236257/10000000000) := cos_encl2 _ (411/512) (isub (6922574143/10000000000) (6972236257/10000000000) (imul_nn (6947384533/10000000000) (6947425867/10000000000) pt41.1 hd2.1 (by norm_num)) (imul_px (-2481039/1000000000) (2481039/1000000000) pt41.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (7168577121/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (7216549371/10000000000) := sin_encl2 _ (411/512) (iadd (7168577121/10000000000) (7216549371/10000000000) (imul_nn (143850837/200000000) (3596292321/5000000000) pt41.2 hd2.1 (by norm_num)) (imul_px (-23964729/10000000000) (23964729/10000000000) pt41.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4636972763/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4695599159/10000000000) := imul_nn (4636972763/10000000000) (4695599159/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (4801753823/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1215034241/2500000000) := imul_nn (4801753823/10000000000) (1215034241/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (14636972763/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14695599159/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4801753823/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1215034241/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8889637/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4483135/8388608) := rpow_mid 3 (by norm_num) rp29 rp30 h1 h2
  have hx3 : (1328345/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1339175/1048576) := imul_nn (1328345/1048576) (1339175/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2605/2048) (5415/1048576) (by norm_num) hx3
  have hc3 : (289456997/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (598663003/2000000000) := cos_encl2 _ (2605/2048) (isub (289456997/1000000000) (598663003/2000000000) (imul_nn (183995179/625000000) (2943962121/10000000000) pt42.1 hd3.1 (by norm_num)) (imul_px (-24676447/5000000000) (24676447/5000000000) pt42.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4770752043/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1196504703/1250000000) := sin_encl2 _ (2605/2048) (iadd (4770752043/5000000000) (1196504703/1250000000) (imul_nn (4778353569/5000000000) (2389208643/2500000000) pt42.2 hd3.1 (by norm_num)) (imul_px (-3800763/2500000000) (3800763/2500000000) pt42.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (61349097/400000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (31994427/200000000) := imul_nn (61349097/400000000) (31994427/200000000) hp3 hc3 (by norm_num)
  have hi3 : (2527848117/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2557798439/5000000000) := imul_nn (2527848117/5000000000) (2557798439/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (4042675047/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16295320509/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (9857450057/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4987866921/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7527553/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (951191/2097152) := rpow_mid 4 (by norm_num) rp31 rp32 h1 h2
  have hx4 : (1676037/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1689851/1048576) := imul_nn (1676037/1048576) (1689851/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3287/2048) (6907/1048576) (by norm_num) hx4
  have hc4 : (-8152133/200000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-68983907/2500000000) := cos_encl2 _ (3287/2048) (isub (-8152133/200000000) (-68983907/2500000000) (imul_py (-341774847/10000000000) (-341767431/10000000000) pt43.1 hd4.1 (by norm_num)) (imul_px (-65831803/10000000000) (65831803/10000000000) pt43.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (2497922423/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9996409073/10000000000) := sin_encl2 _ (3287/2048) (iadd (2497922423/2500000000) (9996409073/10000000000) (imul_nn (9993940973/10000000000) (312317431/312500000) pt43.2 hd4.1 (by norm_num)) (imul_nx (-2251281/10000000000) (2251281/10000000000) pt43.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-92437691/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-123806003/10000000000) := imul_px (-92437691/5000000000) (-123806003/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (224152129/500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2267001711/5000000000) := imul_nn (224152129/500000000) (2267001711/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (7992912403/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (8085757253/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14340492637/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (906858579/625000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6616491/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6700215/16777216) := rpow_mid 5 (by norm_num) rp33 rp34 h1 h2
  have hx5 : (15201/8192) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (15327/8192) := imul_nn (15201/8192) (15327/8192) hT hL5 (by norm_num)
  have hd5 := dtrig _ (477/256) (63/8192) (by norm_num) hx5
  have hc5 : (-1478481611/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2809601559/10000000000) := cos_encl2 _ (477/256) (isub (-1478481611/5000000000) (-2809601559/10000000000) (imul_py (-2883325023/10000000000) (-1441619879/5000000000) pt44.1 hd5.1 (by norm_num)) (imul_px (-73638199/10000000000) (73638199/10000000000) pt44.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (119410579/125000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4798738747/5000000000) := sin_encl2 _ (477/256) (iadd (119410579/125000000) (4798738747/5000000000) (imul_nn (9575020329/10000000000) (1915060697/2000000000) pt44.2 hd5.1 (by norm_num)) (imul_nx (-22174009/10000000000) (22174009/10000000000) pt44.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-295226117/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1108032669/10000000000) := imul_px (-295226117/2500000000) (-1108032669/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (235461897/625000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (3832886379/10000000000) := imul_nn (235461897/625000000) (3832886379/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (7402460169/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (15063481837/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (18107882989/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (18342623643/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (2977289/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6038523/16777216) := rpow_mid 6 (by norm_num) rp35 rp36 h1 h2
  have hx6 : (1083243/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1092245/524288) := imul_nn (1083243/524288) (1092245/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4249/2048) (4501/524288) (by norm_num) hx6
  have hc6 : (-4903717019/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4753181641/10000000000) := cos_encl2 _ (4249/2048) (isub (-4903717019/10000000000) (-4753181641/10000000000) (imul_py (-4828538299/10000000000) (-4828360361/10000000000) pt45.1 hd6.1 (by norm_num)) (imul_px (-469867/62500000) (469867/62500000) pt45.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (2178808513/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (8798462531/10000000000) := sin_encl2 _ (4249/2048) (iadd (2178808513/2500000000) (8798462531/10000000000) (imul_nn (8756686939/10000000000) (2189252411/2500000000) pt45.2 hd6.1 (by norm_num)) (imul_nx (-41452887/10000000000) (41452887/10000000000) pt45.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-352993107/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-337400327/2000000000) := imul_px (-352993107/2000000000) (-337400327/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (3093215283/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (316677799/1000000000) := imul_nn (3093215283/10000000000) (316677799/1000000000) hp6 hs6 (by norm_num)
  have hS6 : (13039954803/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (6688240101/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (662534321/312500000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (21509401633/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5446875/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2765159/8388608) := rpow_mid 7 (by norm_num) rp37 rp38 h1 h2
  have hx7 : (1176365/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1186003/524288) := imul_nn (1176365/524288) (1186003/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2307/1024) (4819/524288) (by norm_num) hx7
  have hc7 : (-6375851587/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-6232890797/10000000000) := cos_encl2 _ (2307/1024) (isub (-6375851587/10000000000) (-6232890797/10000000000) (imul_py (-126090087/200000000) (-3152119017/5000000000) pt46.1 hd7.1 (by norm_num)) (imul_px (-71347237/10000000000) (71347237/10000000000) pt46.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (7704019249/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1564048603/2000000000) := sin_encl2 _ (2307/1024) (iadd (7704019249/10000000000) (1564048603/2000000000) (imul_nn (485122949/625000000) (194057377/250000000) pt46.2 hd7.1 (by norm_num)) (imul_nx (-11589587/2000000000) (11589587/2000000000) pt46.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-2101688791/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-2023564401/10000000000) := imul_px (-2101688791/10000000000) (-2023564401/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1250589783/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (51556147/200000000) := imul_nn (1250589783/5000000000) (51556147/200000000) hp7 hs7 (by norm_num)
  have hS7 : (2734566503/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (11352915801/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (11851138919/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (24087208983/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (157569/524288) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1281199/4194304) := rpow_mid 8 (by norm_num) rp39 rp40 h1 h2
  have hx8 : (1257167/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1267505/524288) := imul_nn (1257167/524288) (1267505/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4931/2048) (5169/524288) (by norm_num) hx8
  have hc8 : (-936482471/1250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7359435579/10000000000) := cos_encl2 _ (4931/2048) (isub (-936482471/1250000000) (-7359435579/10000000000) (imul_py (-475253/640000) (-3712733611/5000000000) pt47.1 hd8.1 (by norm_num)) (imul_px (-66031643/10000000000) (66031643/10000000000) pt47.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3312002603/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (6770754457/10000000000) := sin_encl2 _ (4931/2048) (iadd (3312002603/5000000000) (6770754457/10000000000) (imul_nn (3348608539/5000000000) (1339508517/2000000000) pt47.2 hd8.1 (by norm_num)) (imul_nx (-2287871/312500000) (2287871/312500000) pt47.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-228847581/1000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-552949383/2500000000) := imul_px (-228847581/1000000000) (-552949383/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (1990772011/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (517051449/2500000000) := imul_nn (1990772011/10000000000) (517051449/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (4324895101/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (9141118269/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (25693049849/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (26155414779/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (588787/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4791855/16777216) := rpow_mid 9 (by norm_num) rp53 rp54 h1 h2
  have hx9 : (1328345/524288) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1339175/524288) := imul_nn (1328345/524288) (1339175/524288) hT hL9 (by norm_num)
  have hd9 := dtrig _ (2605/1024) (5415/524288) (by norm_num) hx9
  have hc9 : (-2081183657/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8208059271/10000000000) := cos_encl2 _ (2605/1024) (isub (-2081183657/2500000000) (-8208059271/10000000000) (imul_py (-129165897/156250000) (-8266176491/10000000000) pt48.1 hd9.1 (by norm_num)) (imul_px (-2905861/500000000) (2905861/500000000) pt48.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (5541311621/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (8925581/15625000) := sin_encl2 _ (2605/1024) (iadd (5541311621/10000000000) (8925581/15625000) (imul_nn (5626691667/10000000000) (2813495897/5000000000) pt48.2 hd9.1 (by norm_num)) (imul_nx (-42690023/5000000000) (42690023/5000000000) pt48.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2377684191/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2304457947/10000000000) := imul_px (-2377684191/10000000000) (-2304457947/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (48617307/312500000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (407887363/2500000000) := imul_nn (48617307/312500000) (407887363/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (6272106011/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (3418330161/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (27248803673/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (27786964231/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have e1 := imul_py (-2937627483/10000000000) (-2646044723/10000000000) hM hS9 (by norm_num)
  have e2 := imul_nn (6284255347/2000000000) (32302345919/10000000000) hT hI9 (by norm_num)
  have e3 := icmul (-21399157719/10000000000) (-20740121523/10000000000) (((9:ℕ)):ℝ) (by positivity) hr9 (by norm_num)
  have hPR : (7084491533/10000000000) ≤ PRe 9 σ t ∧ PRe 9 σ t ≤ (8916179673/10000000000) := iadd (7084491533/10000000000) (8916179673/10000000000) (iadd (7120912313/2500000000) (7414075299/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (7232522243/10000000000) (63580941/80000000) hT hS9 (by norm_num)
  have f2 := imul_py (-5969855597/5000000000) (-11495589049/10000000000) hM hI9 (by norm_num)
  have f3 := icmul (437555763/312500000) (3670986267/2500000000) (((9:ℕ)):ℝ) (by positivity) hi9 (by norm_num)
  have hPI : (252760389/625000000) ≤ PIm 9 σ t ∧ PIm 9 σ t ≤ (5885544403/10000000000) := isub (252760389/625000000) (5885544403/10000000000) (isub (4682027823/2500000000) (19887328819/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7084491533/10000000000)^2 ≤ PRe 9 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (252760389/625000000)^2 ≤ PIm 9 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 9 σ t (73/128) (37/64) (93/80) (4791855/16777216) (7084491533/10000000000) (252760389/625000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp9.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx4 (σ t : ℝ) (h1 : (37/64) ≤ σ) (h2 : σ ≤ (19/32)) (h3 : (183/160) ≤ t) (h4 : t ≤ (369/320)) : ZC σ t := by
  refine ⟨10, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (183/160) ≤ t ∧ t ≤ (369/320) := ⟨h3, h4⟩
  have hM : (-27/64) ≤ σ - 1 ∧ σ - 1 ≤ (-13/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2809487/4194304) := rpow_mid 2 (by norm_num) rp55 rp56 h1 h2
  have hx2 : (25969/32768) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (26191/32768) := imul_nn (25969/32768) (26191/32768) hT hL2 (by norm_num)
  have hd2 := dtrig _ (815/1024) (111/32768) (by norm_num) hx2
  have hc2 : (697218799/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7020634301/10000000000) := cos_encl2 _ (815/1024) (isub (697218799/1000000000) (7020634301/10000000000) (imul_nn (3498195537/5000000000) (6996431217/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-6050771/2500000000) (6050771/2500000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1780295931/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (7168624859/10000000000) := sin_encl2 _ (815/1024) (iadd (1780295931/2500000000) (7168624859/10000000000) (imul_nn (3572441897/5000000000) (7144924789/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-2370007/1000000000) (2370007/1000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2309949189/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (940531769/2000000000) := imul_nn (2309949189/5000000000) (940531769/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (4718625657/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4801787937/10000000000) := imul_nn (4718625657/10000000000) (4801787937/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (7309949189/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (2940531769/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4718625657/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4801787937/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4444821/8388608) := rpow_mid 3 (by norm_num) rp57 rp58 h1 h2
  have hx3 : (1317575/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1328441/1048576) := imul_nn (1317575/1048576) (1328441/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (323/256) (5433/1048576) (by norm_num) hx3
  have hc3 : (2992401753/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3091158461/10000000000) := cos_encl2 _ (323/256) (isub (2992401753/10000000000) (3091158461/10000000000) (imul_nn (3041759691/10000000000) (3041800523/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-24678969/5000000000) (24678969/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (2377564297/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9541906099/10000000000) := sin_encl2 _ (323/256) (iadd (2377564297/2500000000) (9541906099/10000000000) (imul_nn (2381504427/2500000000) (9526145579/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-394013/250000000) (394013/250000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1558579797/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (409473361/2500000000) := imul_nn (1558579797/10000000000) (409473361/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (990675447/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5055912091/10000000000) := imul_nn (990675447/2000000000) (5055912091/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (647139127/400000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16340552289/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2418000723/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2464425007/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3763779/8388608) := rpow_mid 4 (by norm_num) rp59 rp60 h1 h2
  have hx4 : (1662595/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1676669/1048576) := imul_nn (1662595/1048576) (1676669/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3261/2048) (7037/1048576) (by norm_num) hx4
  have hc4 : (-11278653/400000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-147772349/10000000000) := cos_encl2 _ (3261/2048) (isub (-11278653/400000000) (-147772349/10000000000) (imul_py (-214871757/10000000000) (-214866917/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-8386821/1250000000) (8386821/1250000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (312375753/312500000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4999566623/5000000000) := sin_encl2 _ (3261/2048) (iadd (312375753/312500000) (4999566623/5000000000) (imul_nn (4998733051/5000000000) (249942281/250000000) pt6.2 hd4.1 (by norm_num)) (imul_nx (-721003/5000000000) (721003/5000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-31627981/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-12976271/2000000000) := imul_px (-31627981/2500000000) (-12976271/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (4388883261/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2243192657/5000000000) := imul_nn (4388883261/10000000000) (2243192657/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (16051966251/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (8137835467/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14060886153/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7172042671/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (413531/1048576) := rpow_mid 5 (by norm_num) rp61 rp62 h1 h2
  have hx5 : (1929805/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1946035/1048576) := imul_nn (1929805/1048576) (1946035/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3785/2048) (8115/1048576) (by norm_num) hx5
  have hc5 : (-2812494753/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1331773199/5000000000) := cos_encl2 _ (3785/2048) (isub (-2812494753/10000000000) (-1331773199/5000000000) (imul_py (-1369030787/5000000000) (-2737979577/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-74433179/10000000000) (74433179/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (1919274181/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4819519507/5000000000) := sin_encl2 _ (3785/2048) (iadd (1919274181/2000000000) (4819519507/5000000000) (imul_nn (2404390237/2500000000) (9617848971/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-21190043/10000000000) (21190043/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-1109174507/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-512172961/5000000000) := imul_px (-1109174507/10000000000) (-512172961/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (3690569617/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (950346337/2500000000) := imul_nn (3690569617/10000000000) (950346337/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (233481121/156250000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (3812831253/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1775145577/1000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1814547069/1000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5954583/16777216) := rpow_mid 6 (by norm_num) rp63 rp64 h1 h2
  have hx6 : (2148649/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2166487/1048576) := imul_nn (2148649/1048576) (2166487/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (2107/1024) (8919/1048576) (by norm_num) hx6
  have hc6 : (-950672219/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-920567757/2000000000) := cos_encl2 _ (2107/1024) (isub (-950672219/2000000000) (-920567757/2000000000) (imul_py (-1169546139/2500000000) (-1169503831/2500000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-75176539/10000000000) (75176539/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (8798134303/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (2219509407/2500000000) := sin_encl2 _ (2107/1024) (iadd (8798134303/10000000000) (2219509407/2500000000) (imul_nn (1767585221/2000000000) (4419122913/5000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-19895901/5000000000) (19895901/5000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-210883343/1250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1588540559/10000000000) := imul_px (-210883343/1250000000) (-1588540559/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (759107251/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1575500129/5000000000) := imul_nn (759107251/2500000000) (1575500129/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (530229/400000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (13662784453/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (10393942387/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (5324117737/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (170215/524288) := rpow_mid 7 (by norm_num) rp65 rp66 h1 h2
  have hx7 : (2333747/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2353101/1048576) := imul_nn (2333747/1048576) (2353101/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4577/2048) (9677/1048576) (by norm_num) hx7
  have hc7 : (-6235921693/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-6090308549/10000000000) := cos_encl2 _ (4577/2048) (isub (-6235921693/10000000000) (-6090308549/10000000000) (imul_py (-6163246351/10000000000) (-6162983891/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-36337671/5000000000) (36337671/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (3908853863/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (7931800659/10000000000) := sin_encl2 _ (4577/2048) (iadd (3908853863/5000000000) (7931800659/10000000000) (imul_nn (7874586517/10000000000) (1968730467/2500000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-56878791/10000000000) (56878791/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-2024550269/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-959029923/5000000000) := imul_px (-2024550269/10000000000) (-959029923/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (2462080723/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2575133227/10000000000) := imul_nn (2462080723/10000000000) (2575133227/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (11231174731/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (11744724607/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (23249965497/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (954864167/400000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4881013/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5042213/16777216) := rpow_mid 8 (by norm_num) rp67 rp68 h1 h2
  have hx8 : (623473/262144) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (628623/262144) := imul_nn (623473/262144) (628623/262144) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4891/2048) (2575/262144) (by norm_num) hx8
  have hc8 : (-1472161939/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3613027959/5000000000) := cos_encl2 _ (4891/2048) (isub (-1472161939/2000000000) (-3613027959/5000000000) (imul_py (-911701093/1250000000) (-7293256869/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-67200951/10000000000) (67200951/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (6769317609/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (6912935647/10000000000) := sin_encl2 _ (4891/2048) (iadd (6769317609/10000000000) (6912935647/10000000000) (imul_nn (6840961601/10000000000) (1368258331/2000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-8955499/1250000000) (8955499/1250000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1106106351/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1051142003/5000000000) := imul_px (-1106106351/5000000000) (-1051142003/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (492351163/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2077608943/10000000000) := imul_nn (492351163/2500000000) (2077608943/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (9018962029/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (9642440601/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (25219370149/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (12974606559/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (142229/524288) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4710301/16777216) := rpow_mid 9 (by norm_num) rp69 rp70 h1 h2
  have hx9 : (1317575/524288) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1328441/524288) := imul_nn (1317575/524288) (1328441/524288) hT hL9 (by norm_num)
  have hd9 := dtrig _ (323/128) (5433/524288) (by norm_num) hx9
  have hc9 : (-4104772359/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-505562347/625000000) := cos_encl2 _ (323/128) (isub (-4104772359/5000000000) (-505562347/625000000) (imul_py (-8149489917/10000000000) (-8149052353/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-60054801/10000000000) (60054801/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (2855282823/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (1469944257/2500000000) := sin_encl2 _ (323/128) (iadd (2855282823/5000000000) (1469944257/2500000000) (imul_nn (1159003151/2000000000) (5795326919/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-84450109/10000000000) (84450109/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-1152438721/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2194385591/10000000000) := imul_px (-1152438721/5000000000) (-2194385591/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (1549163897/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1650781609/10000000000) := imul_nn (1549163897/10000000000) (1650781609/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (6714084587/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (744805501/1000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (13384267023/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (27599994727/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2137665/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4431953/16777216) := rpow_mid 10 (by norm_num) rp71 rp72 h1 h2
  have hx10 : (1380755/524288) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (1392237/524288) := imul_nn (1380755/524288) (1392237/524288) hT hL10 (by norm_num)
  have hd10 := dtrig _ (677/256) (5741/524288) (by norm_num) hx10
  have hc10 : (-8842090997/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8737134209/10000000000) := cos_encl2 _ (677/256) (isub (-8842090997/10000000000) (-8737134209/10000000000) (imul_py (-878987609/1000000000) (-2197337279/2500000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-52214907/10000000000) (52214907/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (583988789/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1216174009/2500000000) := sin_encl2 _ (677/256) (iadd (583988789/1250000000) (1216174009/2500000000) (imul_nn (2384080117/5000000000) (2384223057/5000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-48124961/5000000000) (48124961/5000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2335770829/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-278309971/1250000000) := imul_px (-2335770829/10000000000) (-278309971/1250000000) hp10 hc10 (by norm_num)
  have hi10 : (119054069/1000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (80317647/625000000) := imul_nn (119054069/1000000000) (80317647/625000000) hp10 hs10 (by norm_num)
  have hS10 : (2189156879/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2610787621/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (1747442171/625000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (28885077079/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have e1 := imul_py (-275356507/1250000000) (-444672491/2500000000) hM hS10 (by norm_num)
  have e2 := imul_nn (31978191729/10000000000) (33308104507/10000000000) hT hI10 (by norm_num)
  have e3 := icmul (-2335770829/1000000000) (-278309971/125000000) (((10:ℕ)):ℝ) (by positivity) hr10 (by norm_num)
  have hPR : (6417631383/10000000000) ≤ PRe 10 σ t ∧ PRe 10 σ t ≤ (9264616863/10000000000) := iadd (6417631383/10000000000) (9264616863/10000000000) (iadd (29775339673/10000000000) (31529414543/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (125192409/250000000) (6021128951/10000000000) hT hS10 (by norm_num)
  have f2 := imul_py (-12185891893/10000000000) (-11358374111/10000000000) hM hI10 (by norm_num)
  have f3 := icmul (119054069/100000000) (80317647/62500000) (((10:ℕ)):ℝ) (by positivity) hi10 (by norm_num)
  have hPI : (3515246951/10000000000) ≤ PIm 10 σ t ∧ PIm 10 σ t ≤ (787701743/1250000000) := isub (3515246951/10000000000) (787701743/1250000000) (isub (16366070471/10000000000) (4551755211/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6417631383/10000000000)^2 ≤ PRe 10 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3515246951/10000000000)^2 ≤ PIm 10 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 10 σ t (37/64) (19/32) (369/320) (4431953/16777216) (6417631383/10000000000) (3515246951/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp10.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx5 (σ t : ℝ) (h1 : (37/64) ≤ σ) (h2 : σ ≤ (19/32)) (h3 : (369/320) ≤ t) (h4 : t ≤ (93/80)) : ZC σ t := by
  refine ⟨11, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (369/320) ≤ t ∧ t ≤ (93/80) := ⟨h3, h4⟩
  have hM : (-27/64) ≤ σ - 1 ∧ σ - 1 ≤ (-13/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2809487/4194304) := rpow_mid 2 (by norm_num) rp55 rp56 h1 h2
  have hx2 : (838111/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (845345/1048576) := imul_nn (838111/1048576) (845345/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (411/512) (3617/1048576) (by norm_num) hx2
  have hc2 : (6922574143/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (6972236257/10000000000) := cos_encl2 _ (411/512) (isub (6922574143/10000000000) (6972236257/10000000000) (imul_nn (6947384533/10000000000) (6947425867/10000000000) pt41.1 hd2.1 (by norm_num)) (imul_px (-2481039/1000000000) (2481039/1000000000) pt41.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (7168577121/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (7216549371/10000000000) := sin_encl2 _ (411/512) (iadd (7168577121/10000000000) (7216549371/10000000000) (imul_nn (143850837/200000000) (3596292321/5000000000) pt41.2 hd2.1 (by norm_num)) (imul_px (-23964729/10000000000) (23964729/10000000000) pt41.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2293511671/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2335120097/5000000000) := imul_nn (2293511671/5000000000) (2335120097/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (4750029383/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (24169447/50000000) := imul_nn (4750029383/10000000000) (24169447/50000000) hp2 hs2 (by norm_num)
  have hS2 : (7293511671/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7335120097/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4750029383/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (24169447/50000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4444821/8388608) := rpow_mid 3 (by norm_num) rp57 rp58 h1 h2
  have hx3 : (1328345/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1339175/1048576) := imul_nn (1328345/1048576) (1339175/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2605/2048) (5415/1048576) (by norm_num) hx3
  have hc3 : (289456997/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (598663003/2000000000) := cos_encl2 _ (2605/2048) (isub (289456997/1000000000) (598663003/2000000000) (imul_nn (183995179/625000000) (2943962121/10000000000) pt42.1 hd3.1 (by norm_num)) (imul_px (-24676447/5000000000) (24676447/5000000000) pt42.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4770752043/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1196504703/1250000000) := sin_encl2 _ (2605/2048) (iadd (4770752043/5000000000) (1196504703/1250000000) (imul_nn (4778353569/5000000000) (2389208643/2500000000) pt42.2 hd3.1 (by norm_num)) (imul_px (-3800763/2500000000) (3800763/2500000000) pt42.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1507624527/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1586049729/10000000000) := imul_nn (1507624527/10000000000) (1586049729/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (99393041/200000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (50718777/100000000) := imul_nn (99393041/200000000) (50718777/100000000) hp3 hs3 (by norm_num)
  have hS3 : (16094647869/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16256289923/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (9719681433/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (99057671/100000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3763779/8388608) := rpow_mid 4 (by norm_num) rp59 rp60 h1 h2
  have hx4 : (1676037/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1689851/1048576) := imul_nn (1676037/1048576) (1689851/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3287/2048) (6907/1048576) (by norm_num) hx4
  have hc4 : (-8152133/200000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-68983907/2500000000) := cos_encl2 _ (3287/2048) (isub (-8152133/200000000) (-68983907/2500000000) (imul_py (-341774847/10000000000) (-341767431/10000000000) pt43.1 hd4.1 (by norm_num)) (imul_px (-65831803/10000000000) (65831803/10000000000) pt43.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (2497922423/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9996409073/10000000000) := sin_encl2 _ (3287/2048) (iadd (2497922423/2500000000) (9996409073/10000000000) (imul_nn (9993940973/10000000000) (312317431/312500000) pt43.2 hd4.1 (by norm_num)) (imul_nx (-2251281/10000000000) (2251281/10000000000) pt43.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-182883901/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-24230619/2000000000) := imul_px (-182883901/10000000000) (-24230619/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (2193490093/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4485163039/10000000000) := imul_nn (2193490093/5000000000) (4485163039/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (15538832/9765625) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4033784207/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14106661619/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14390930139/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (413531/1048576) := rpow_mid 5 (by norm_num) rp61 rp62 h1 h2
  have hx5 : (15201/8192) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (15327/8192) := imul_nn (15201/8192) (15327/8192) hT hL5 (by norm_num)
  have hd5 := dtrig _ (477/256) (63/8192) (by norm_num) hx5
  have hc5 : (-1478481611/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2809601559/10000000000) := cos_encl2 _ (477/256) (isub (-1478481611/5000000000) (-2809601559/10000000000) (imul_py (-2883325023/10000000000) (-1441619879/5000000000) pt44.1 hd5.1 (by norm_num)) (imul_px (-73638199/10000000000) (73638199/10000000000) pt44.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (119410579/125000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4798738747/5000000000) := sin_encl2 _ (477/256) (iadd (119410579/125000000) (4798738747/5000000000) (imul_nn (9575020329/10000000000) (1915060697/2000000000) pt44.2 hd5.1 (by norm_num)) (imul_nx (-22174009/10000000000) (22174009/10000000000) pt44.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-11661491/100000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-43220631/400000000) := imul_px (-11661491/100000000) (-43220631/400000000) hp5 hc5 (by norm_num)
  have hi5 : (114807217/312500000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (378499457/1000000000) := imul_nn (114807217/312500000) (378499457/1000000000) hp5 hs5 (by norm_num)
  have hS5 : (3686403717/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (15054621053/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (17780492563/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (18175924709/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5954583/16777216) := rpow_mid 6 (by norm_num) rp63 rp64 h1 h2
  have hx6 : (1083243/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1092245/524288) := imul_nn (1083243/524288) (1092245/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4249/2048) (4501/524288) (by norm_num) hx6
  have hc6 : (-4903717019/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4753181641/10000000000) := cos_encl2 _ (4249/2048) (isub (-4903717019/10000000000) (-4753181641/10000000000) (imul_py (-4828538299/10000000000) (-4828360361/10000000000) pt45.1 hd6.1 (by norm_num)) (imul_px (-469867/62500000) (469867/62500000) pt45.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (2178808513/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (8798462531/10000000000) := sin_encl2 _ (4249/2048) (iadd (2178808513/2500000000) (8798462531/10000000000) (imul_nn (8756686939/10000000000) (2189252411/2500000000) pt45.2 hd6.1 (by norm_num)) (imul_nx (-41452887/10000000000) (41452887/10000000000) pt45.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-174043119/1000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-820213587/5000000000) := imul_px (-174043119/1000000000) (-820213587/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (300781831/1000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (15613787/50000000) := imul_nn (300781831/1000000000) (15613787/50000000) hp6 hs6 (by norm_num)
  have hS6 : (6502591839/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (13414193879/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (20788310873/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (21298682109/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (170215/524288) := rpow_mid 7 (by norm_num) rp65 rp66 h1 h2
  have hx7 : (1176365/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1186003/524288) := imul_nn (1176365/524288) (1186003/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2307/1024) (4819/524288) (by norm_num) hx7
  have hc7 : (-6375851587/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-6232890797/10000000000) := cos_encl2 _ (2307/1024) (isub (-6375851587/10000000000) (-6232890797/10000000000) (imul_py (-126090087/200000000) (-3152119017/5000000000) pt46.1 hd7.1 (by norm_num)) (imul_px (-71347237/10000000000) (71347237/10000000000) pt46.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (7704019249/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1564048603/2000000000) := sin_encl2 _ (2307/1024) (iadd (7704019249/10000000000) (1564048603/2000000000) (imul_nn (485122949/625000000) (194057377/250000000) pt46.2 hd7.1 (by norm_num)) (imul_nx (-11589587/2000000000) (11589587/2000000000) pt46.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-2069979817/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-392592837/2000000000) := imul_px (-2069979817/10000000000) (-392592837/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (2426276083/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (507782999/2000000000) := imul_nn (2426276083/10000000000) (507782999/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (10935203861/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (5725614847/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (5803646739/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1489849819/625000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4881013/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5042213/16777216) := rpow_mid 8 (by norm_num) rp67 rp68 h1 h2
  have hx8 : (1257167/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1267505/524288) := imul_nn (1257167/524288) (1267505/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4931/2048) (5169/524288) (by norm_num) hx8
  have hc8 : (-936482471/1250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7359435579/10000000000) := cos_encl2 _ (4931/2048) (isub (-936482471/1250000000) (-7359435579/10000000000) (imul_py (-475253/640000) (-3712733611/5000000000) pt47.1 hd8.1 (by norm_num)) (imul_px (-66031643/10000000000) (66031643/10000000000) pt47.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3312002603/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (6770754457/10000000000) := sin_encl2 _ (4931/2048) (iadd (3312002603/5000000000) (6770754457/10000000000) (imul_nn (3348608539/5000000000) (1339508517/2000000000) pt47.2 hd8.1 (by norm_num)) (imul_nx (-2287871/312500000) (2287871/312500000) pt47.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2251598401/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2141088291/10000000000) := imul_px (-2251598401/10000000000) (-2141088291/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (1927128763/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (406975581/2000000000) := imul_nn (1927128763/10000000000) (406975581/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (434180273/500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (9310141403/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (25141715719/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (25872475009/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (142229/524288) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4710301/16777216) := rpow_mid 9 (by norm_num) rp69 rp70 h1 h2
  have hx9 : (1328345/524288) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1339175/524288) := imul_nn (1328345/524288) (1339175/524288) hT hL9 (by norm_num)
  have hd9 := dtrig _ (2605/1024) (5415/524288) (by norm_num) hx9
  have hc9 : (-2081183657/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8208059271/10000000000) := cos_encl2 _ (2605/1024) (isub (-2081183657/2500000000) (-8208059271/10000000000) (imul_py (-129165897/156250000) (-8266176491/10000000000) pt48.1 hd9.1 (by norm_num)) (imul_px (-2905861/500000000) (2905861/500000000) pt48.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (5541311621/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (8925581/15625000) := sin_encl2 _ (2605/1024) (iadd (5541311621/10000000000) (8925581/15625000) (imul_nn (5626691667/10000000000) (2813495897/5000000000) pt48.2 hd9.1 (by norm_num)) (imul_nx (-42690023/5000000000) (42690023/5000000000) pt48.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-29215221/125000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-139167793/625000000) := imul_px (-29215221/125000000) (-139167793/625000000) hp9 hc9 (by norm_num)
  have hi9 : (187906077/1250000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1603781629/10000000000) := imul_nn (187906077/1250000000) (1603781629/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (317319389/500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1416691343/2000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (5328992867/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (13738128319/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2137665/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4431953/16777216) := rpow_mid 10 (by norm_num) rp71 rp72 h1 h2
  have hx10 : (2784145/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2806895/1048576) := imul_nn (2784145/1048576) (2806895/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (1365/512) (11375/1048576) (by norm_num) hx10
  have hc10 : (-558747169/625000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-2210023929/2500000000) := cos_encl2 _ (1365/512) (isub (-558747169/625000000) (-2210023929/2500000000) (imul_py (-8890286763/10000000000) (-8889763657/10000000000) pt49.1 hd10.1 (by norm_num)) (imul_px (-49667941/10000000000) (49667941/10000000000) pt49.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (1120450887/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2337478709/5000000000) := sin_encl2 _ (1365/512) (iadd (1120450887/2500000000) (2337478709/5000000000) (imul_nn (2289122891/5000000000) (286157199/625000000) pt49.2 hd10.1 (by norm_num)) (imul_nx (-48221117/5000000000) (48221117/5000000000) pt49.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-1180811497/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-11263587/50000000) := imul_px (-1180811497/5000000000) (-11263587/50000000) hp10 hc10 (by norm_num)
  have hi10 : (1142095873/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1234960053/10000000000) := imul_nn (1142095873/10000000000) (1234960053/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (1992382393/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (966147863/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (1736691263/625000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (28711216691/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2020053/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4194353/16777216) := rpow_mid 11 (by norm_num) rp73 rp74 h1 h2
  have hx11 : (2899389/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2923075/1048576) := imul_nn (2899389/1048576) (2923075/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (2843/1024) (11843/1048576) (by norm_num) hx11
  have hc11 : (-4690385759/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1859899577/2000000000) := cos_encl2 _ (2843/1024) (isub (-4690385759/5000000000) (-1859899577/2000000000) (imul_py (-373617303/400000000) (-2334959207/2500000000) pt50.1 hd11.1 (by norm_num)) (imul_px (-40338943/10000000000) (40338943/10000000000) pt50.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (3465876929/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1838546621/5000000000) := sin_encl2 _ (2843/1024) (iadd (3465876929/10000000000) (1838546621/5000000000) (imul_nn (223210699/625000000) (3571598987/10000000000) pt50.2 hd11.1 (by norm_num)) (imul_nx (-21098851/2000000000) (21098851/2000000000) pt50.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-1172610139/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2239403557/10000000000) := imul_px (-1172610139/5000000000) (-2239403557/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (166922929/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (18385681/200000000) := imul_nn (166922929/2000000000) (18385681/200000000) hp11 hs11 (by norm_num)
  have hS11 : (409886127/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1295667879/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (28621674853/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (29630500741/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have e1 := imul_py (-1093219773/10000000000) (-166516239/2500000000) hM hS11 (by norm_num)
  have e2 := imul_nn (16502184407/5000000000) (4305682139/1250000000) hT hI11 (by norm_num)
  have e3 := icmul (-12898711529/5000000000) (-24633439127/10000000000) (((11:ℕ)):ℝ) (by positivity) hr11 (by norm_num)
  have hPR : (6113725983/10000000000) ≤ PRe 11 σ t ∧ PRe 11 σ t ≤ (9145953029/10000000000) := iadd (6113725983/10000000000) (9145953029/10000000000) (iadd (31911149041/10000000000) (8444848039/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (23632497/125000000) (3012427819/10000000000) hT hS11 (by norm_num)
  have f2 := imul_py (-12500367501/10000000000) (-11627555409/10000000000) hM hI11 (by norm_num)
  have f3 := icmul (1836152219/2000000000) (202242491/200000000) (((11:ℕ)):ℝ) (by positivity) hi11 (by norm_num)
  have hPI : (3406030619/10000000000) ≤ PIm 11 σ t ∧ PIm 11 σ t ≤ (253281369/400000000) := isub (3406030619/10000000000) (253281369/400000000) (isub (13518155169/10000000000) (387819883/250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6113725983/10000000000)^2 ≤ PRe 11 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3406030619/10000000000)^2 ≤ PIm 11 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 11 σ t (37/64) (19/32) (93/80) (4194353/16777216) (6113725983/10000000000) (3406030619/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp11.2 hdR hdI (by norm_num)

theorem cover (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (19/32)) (h3 : (183/160) ≤ t) (h4 : t ≤ (93/80)) : ZC σ t := by
  rcases le_total σ (37/64) with g1 | g1
  · 
    rcases le_total t (369/320) with g2 | g2
    · 
      rcases le_total σ (73/128) with g3 | g3
      · 
        exact bx0 σ t h1 g3 h3 g2
      · 
        exact bx1 σ t g3 g1 h3 g2
    · 
      rcases le_total σ (73/128) with g4 | g4
      · 
        exact bx2 σ t h1 g4 g2 h4
      · 
        exact bx3 σ t g4 g1 g2 h4
  · 
    rcases le_total t (369/320) with g5 | g5
    · 
      exact bx4 σ t g1 h2 h3 g5
    · 
      exact bx5 σ t g1 h2 g5 h4

theorem zeta_ne_zero_rect (s : ℂ) : (9/16) ≤ s.re → s.re ≤ (19/32) → (183/160) ≤ |s.im| → |s.im| ≤ (93/80) → riemannZeta s ≠ 0 := by
  intro h1 h2 h0 h3
  exact zeta_of_ZC s (by linarith) (by linarith) (cover s.re |s.im| h1 h2 h0 h3)

end RB_T120_c87
end EM

#print axioms EM.RB_T120_c87.zeta_ne_zero_rect
