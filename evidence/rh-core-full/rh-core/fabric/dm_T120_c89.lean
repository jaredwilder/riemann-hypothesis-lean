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

namespace RB_T120_c89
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

theorem pt0 : ((6901630153/10000000000) ≤ Real.cos (1657/2048) ∧ Real.cos (1657/2048) ≤ (3450815077/5000000000)) ∧ ((452283707/625000000) ≤ Real.sin (1657/2048) ∧ Real.sin (1657/2048) ≤ (7236539313/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (2824741/4194304) ≤ (((2:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (73/128) 73 128 (2824741/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (11360321/16777216) :=
  rpow_hi 2 (by norm_num) (9/16) 72 128 (11360321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((355726773/1250000000) ≤ Real.cos (1313/1024) ∧ Real.cos (1313/1024) ≤ (569162837/2000000000)) ∧ ((9586518743/10000000000) ≤ Real.sin (1313/1024) ∧ Real.sin (1313/1024) ≤ (1198314843/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (8966265/16777216) ≤ (((3:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (73/128) 73 128 (8966265/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4521779/8388608) :=
  rpow_hi 3 (by norm_num) (9/16) 72 128 (4521779/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((-236750123/5000000000) ≤ Real.cos (1657/1024) ∧ Real.cos (1657/1024) ≤ (-94700049/2000000000)) ∧ ((1997756717/2000000000) ≤ Real.sin (1657/1024) ∧ Real.sin (1657/1024) ≤ (4994391793/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (7609523/16777216) ≤ (((4:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (73/128) 73 128 (7609523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3846195/8388608) :=
  rpow_hi 4 (by norm_num) (9/16) 72 128 (3846195/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-189245491/625000000) ≤ Real.cos (3847/2048) ∧ Real.cos (3847/2048) ≤ (-605585571/2000000000)) ∧ ((9530564143/10000000000) ≤ Real.sin (3847/2048) ∧ Real.sin (3847/2048) ≤ (595660259/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (3350105/8388608) ≤ (((5:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (73/128) 73 128 (3350105/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6784993/16777216) :=
  rpow_hi 5 (by norm_num) (9/16) 72 128 (6784993/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((-2486623139/5000000000) ≤ Real.cos (4283/2048) ∧ Real.cos (4283/2048) ≤ (-4973246277/10000000000)) ∧ ((1735129061/2000000000) ≤ Real.sin (4283/2048) ∧ Real.sin (4283/2048) ≤ (4337822653/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (3019259/8388608) ≤ (((6:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (73/128) 73 128 (3019259/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6123645/16777216) :=
  rpow_hi 6 (by norm_num) (9/16) 72 128 (6123645/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-6447437831/10000000000) ≤ Real.cos (1163/512) ∧ Real.cos (1163/512) ≤ (-644743783/1000000000)) ∧ ((3821993767/5000000000) ≤ Real.sin (1163/512) ∧ Real.sin (1163/512) ≤ (1528797507/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (5530313/16777216) ≤ (((7:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (73/128) 73 128 (5530313/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (5615035/16777216) :=
  rpow_hi 7 (by norm_num) (9/16) 72 128 (5615035/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-1888803717/2500000000) ≤ Real.cos (4971/2048) ∧ Real.cos (4971/2048) ≤ (-7555214867/10000000000)) ∧ ((1310247737/2000000000) ≤ Real.sin (4971/2048) ∧ Real.sin (4971/2048) ≤ (3275619343/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (5124791/16777216) ≤ (((8:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (73/128) 73 128 (5124791/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1302183/4194304) :=
  rpow_hi 8 (by norm_num) (9/16) 72 128 (1302183/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((-335210733/400000000) ≤ Real.cos (1313/512) ∧ Real.cos (1313/512) ≤ (-2095067081/2500000000)) ∧ ((1091258041/2000000000) ≤ Real.sin (1313/512) ∧ Real.sin (1313/512) ≤ (2728145103/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (2395925/8388608) ≤ (((9:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (73/128) 73 128 (2395925/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4874821/16777216) :=
  rpow_hi 9 (by norm_num) (9/16) 72 128 (4874821/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((-898659403/1000000000) ≤ Real.cos (43/16) ∧ Real.cos (43/16) ≤ (-8986594029/10000000000)) ∧ ((438647099/1000000000) ≤ Real.sin (43/16) ∧ Real.sin (43/16) ≤ (4386470991/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (4512395/16777216) ≤ (((10:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (73/128) 73 128 (4512395/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1148577/4194304) :=
  rpow_hi 10 (by norm_num) (9/16) 72 128 (1148577/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-294321603/312500000) ≤ Real.cos (1433/512) ∧ Real.cos (1433/512) ≤ (-1883658259/2000000000)) ∧ ((1680460433/5000000000) ≤ Real.sin (1433/512) ∧ Real.sin (1433/512) ≤ (3360920867/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (8347/32768) ≤ (((11:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (73/128) 73 128 (8347/32768) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4354485/16777216) :=
  rpow_hi 11 (by norm_num) (9/16) 72 128 (4354485/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-9710515479/10000000000) ≤ Real.cos (1485/512) ∧ Real.cos (1485/512) ≤ (-4855257739/5000000000)) ∧ ((149293769/625000000) ≤ Real.sin (1485/512) ∧ Real.sin (1485/512) ≤ (477740061/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (4066765/16777216) ≤ (((12:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (73/128) 73 128 (4066765/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4146491/16777216) :=
  rpow_hi 12 (by norm_num) (9/16) 72 128 (4146491/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp33 : (11237943/16777216) ≤ (((2:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (37/64) 74 128 (11237943/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp34 : (((2:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (11298969/16777216) :=
  rpow_hi 2 (by norm_num) (73/128) 73 128 (11298969/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (8889637/16777216) ≤ (((3:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (37/64) 74 128 (8889637/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp36 : (((3:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (4483135/8388608) :=
  rpow_hi 3 (by norm_num) (73/128) 73 128 (4483135/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp37 : (7527553/16777216) ≤ (((4:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (37/64) 74 128 (7527553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((4:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (951191/2097152) :=
  rpow_hi 4 (by norm_num) (73/128) 73 128 (951191/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp39 : (6616491/16777216) ≤ (((5:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (37/64) 74 128 (6616491/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp40 : (((5:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (6700215/16777216) :=
  rpow_hi 5 (by norm_num) (73/128) 73 128 (6700215/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (2977289/8388608) ≤ (((6:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (37/64) 74 128 (2977289/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp42 : (((6:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (6038523/16777216) :=
  rpow_hi 6 (by norm_num) (73/128) 73 128 (6038523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp43 : (5446875/16777216) ≤ (((7:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (37/64) 74 128 (5446875/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((7:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (2765159/8388608) :=
  rpow_hi 7 (by norm_num) (73/128) 73 128 (2765159/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp45 : (157569/524288) ≤ (((8:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (37/64) 74 128 (157569/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp46 : (((8:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (1281199/4194304) :=
  rpow_hi 8 (by norm_num) (73/128) 73 128 (1281199/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (588787/2097152) ≤ (((9:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (37/64) 74 128 (588787/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp48 : (((9:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (4791855/16777216) :=
  rpow_hi 9 (by norm_num) (73/128) 73 128 (4791855/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp49 : (1107987/4194304) ≤ (((10:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (37/64) 74 128 (1107987/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((10:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (282025/1048576) :=
  rpow_hi 10 (by norm_num) (73/128) 73 128 (282025/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((1371111271/2000000000) ≤ Real.cos (835/1024) ∧ Real.cos (835/1024) ≤ (1713889089/2500000000)) ∧ ((1820050601/2500000000) ≤ Real.sin (835/1024) ∧ Real.sin (835/1024) ≤ (1456040481/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt52 : ((686841759/2500000000) ≤ Real.cos (2647/2048) ∧ Real.cos (2647/2048) ≤ (2747367037/10000000000)) ∧ ((2403798743/2500000000) ≤ Real.sin (2647/2048) ∧ Real.sin (2647/2048) ≤ (9615194973/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt53 : ((-150067353/2500000000) ≤ Real.cos (835/512) ∧ Real.cos (835/512) ≤ (-600269411/10000000000)) ∧ ((9981967573/10000000000) ≤ Real.sin (835/512) ∧ Real.sin (835/512) ≤ (4990983787/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt54 : ((-3171836943/10000000000) ≤ Real.cos (1939/1024) ∧ Real.cos (1939/1024) ≤ (-1585918471/5000000000)) ∧ ((9483641199/10000000000) ≤ Real.sin (1939/1024) ∧ Real.sin (1939/1024) ≤ (23709103/25000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt55 : ((-2558291801/5000000000) ≤ Real.cos (4317/2048) ∧ Real.cos (4317/2048) ≤ (-5116583601/10000000000)) ∧ ((8591889911/10000000000) ≤ Real.sin (4317/2048) ∧ Real.sin (4317/2048) ≤ (1073986239/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt56 : ((-263379101/400000000) ≤ Real.cos (4689/2048) ∧ Real.cos (4689/2048) ≤ (-1646119381/2500000000)) ∧ ((7526264393/10000000000) ≤ Real.sin (4689/2048) ∧ Real.sin (4689/2048) ≤ (3763132197/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt57 : ((-120026869/156250000) ≤ Real.cos (5011/2048) ∧ Real.cos (5011/2048) ≤ (-1536343923/2000000000)) ∧ ((3201217883/5000000000) ≤ Real.sin (5011/2048) ∧ Real.sin (5011/2048) ≤ (6402435767/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt58 : ((-4245197437/5000000000) ≤ Real.cos (2647/1024) ∧ Real.cos (2647/1024) ≤ (-8490394873/10000000000)) ∧ ((5283293943/10000000000) ≤ Real.sin (2647/1024) ∧ Real.sin (2647/1024) ≤ (660411743/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt59 : ((-9078753439/10000000000) ≤ Real.cos (1387/512) ∧ Real.cos (1387/512) ≤ (-4539376719/5000000000)) ∧ ((16376571/39062500) ≤ Real.sin (1387/512) ∧ Real.sin (1387/512) ≤ (4192402177/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt60 : ((-2372849687/2500000000) ≤ Real.cos (2889/1024) ∧ Real.cos (2889/1024) ≤ (-9491398747/10000000000)) ∧ ((629709451/2000000000) ≤ Real.sin (2889/1024) ∧ Real.sin (2889/1024) ≤ (393568407/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt61 : ((-4881914283/5000000000) ≤ Real.cos (1497/512) ∧ Real.cos (1497/512) ≤ (-1952765713/2000000000)) ∧ ((2160474887/10000000000) ≤ Real.sin (1497/512) ∧ Real.sin (1497/512) ≤ (270059361/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt62 : ((-4961901647/5000000000) ≤ Real.cos (6181/2048) ∧ Real.cos (6181/2048) ≤ (-9923803293/10000000000)) ∧ ((246424689/2000000000) ≤ Real.sin (6181/2048) ∧ Real.sin (6181/2048) ≤ (616061723/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp63 : (3885293/16777216) ≤ (((13:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (73/128) 73 128 (3885293/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp64 : (((13:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (990985/4194304) :=
  rpow_hi 13 (by norm_num) (9/16) 72 128 (990985/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (1048587/4194304) ≤ (((11:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (37/64) 74 128 (1048587/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp66 : (((11:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (4273669/16777216) :=
  rpow_hi 11 (by norm_num) (73/128) 73 128 (4273669/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp67 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (19/32) 38 64 (1389611/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((2:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (2809487/4194304) :=
  rpow_hi 2 (by norm_num) (37/64) 37 64 (2809487/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp69 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (19/32) 38 64 (4369171/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp70 : (((3:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (4444821/8388608) :=
  rpow_hi 3 (by norm_num) (37/64) 37 64 (4444821/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (19/32) 38 64 (7366253/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp72 : (((4:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (3763779/8388608) :=
  rpow_hi 4 (by norm_num) (37/64) 37 64 (3763779/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp73 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (19/32) 38 64 (6452177/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((5:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (413531/1048576) :=
  rpow_hi 5 (by norm_num) (37/64) 37 64 (413531/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp75 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (19/32) 38 64 (5790185/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp76 : (((6:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (5954583/16777216) :=
  rpow_hi 6 (by norm_num) (37/64) 37 64 (5954583/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (19/32) 38 64 (1320939/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp78 : (((7:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (170215/524288) :=
  rpow_hi 7 (by norm_num) (37/64) 37 64 (170215/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp79 : (4881013/16777216) ≤ (((8:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (19/32) 38 64 (4881013/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (((8:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (5042213/16777216) :=
  rpow_hi 8 (by norm_num) (37/64) 37 64 (5042213/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp81 : (142229/524288) ≤ (((9:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (19/32) 38 64 (142229/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp82 : (((9:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (4710301/16777216) :=
  rpow_hi 9 (by norm_num) (37/64) 37 64 (4710301/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (2137665/8388608) ≤ (((10:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (19/32) 38 64 (2137665/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp84 : (((10:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (4431953/16777216) :=
  rpow_hi 10 (by norm_num) (37/64) 37 64 (4431953/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp85 : (2020053/8388608) ≤ (((11:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (19/32) 38 64 (2020053/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (((11:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (4194353/16777216) :=
  rpow_hi 11 (by norm_num) (37/64) 37 64 (4194353/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp87 : (1918341/8388608) ≤ (((12:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 12 (by norm_num) (19/32) 38 64 (1918341/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp88 : (((12:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (1994291/8388608) :=
  rpow_hi 12 (by norm_num) (37/64) 37 64 (1994291/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt89 : ((-9890767767/10000000000) ≤ Real.cos (6131/2048) ∧ Real.cos (6131/2048) ≤ (-4945383883/5000000000)) ∧ ((368503137/2500000000) ≤ Real.sin (6131/2048) ∧ Real.sin (6131/2048) ≤ (1474012549/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp90 : (3658607/16777216) ≤ (((13:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 13 (by norm_num) (19/32) 38 64 (3658607/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp91 : (((13:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (3808217/16777216) :=
  rpow_hi 13 (by norm_num) (37/64) 37 64 (3808217/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt92 : ((-9993298489/10000000000) ≤ Real.cos (6359/2048) ∧ Real.cos (6359/2048) ≤ (-1249162311/1250000000)) ∧ ((366040059/10000000000) ≤ Real.sin (6359/2048) ∧ Real.sin (6359/2048) ≤ (18302003/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp93 : (437639/2097152) ≤ (((14:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 14 (by norm_num) (19/32) 38 64 (437639/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp94 : (((14:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (3648505/16777216) :=
  rpow_hi 14 (by norm_num) (37/64) 37 64 (3648505/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (73/128)) (h3 : (93/80) ≤ t) (h4 : t ≤ (75/64)) : ZC σ t := by
  refine ⟨12, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (93/80) ≤ t ∧ t ≤ (75/64) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-55/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2824741/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (844925/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (851843/1048576) := imul_nn (844925/1048576) (851843/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1657/2048) (3459/1048576) (by norm_num) hx2
  have hc2 : (3438860499/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (6925501757/10000000000) := cos_encl2 _ (1657/2048) (isub (3438860499/5000000000) (6925501757/10000000000) (imul_nn (6901592601/10000000000) (3450815077/5000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-23871603/10000000000) (23871603/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (5635729/7812500) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (7259306131/10000000000) := sin_encl2 _ (1657/2048) (iadd (5635729/7812500) (7259306131/10000000000) (imul_nn (3618249969/5000000000) (7236539313/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-11383409/5000000000) (11383409/5000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4631943819/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2344725223/5000000000) := imul_nn (4631943819/10000000000) (2344725223/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (97164763/200000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (49154787/100000000) := imul_nn (97164763/200000000) (49154787/100000000) hp2 hs2 (by norm_num)
  have hS2 : (14631943819/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7344725223/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (97164763/200000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (49154787/100000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8966265/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1339049/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1349975/1048576) := imul_nn (1339049/1048576) (1349975/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1313/1024) (5463/1048576) (by norm_num) hx3
  have hc3 : (1397915269/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (361969901/1250000000) := cos_encl2 _ (1313/1024) (isub (1397915269/5000000000) (361969901/1250000000) (imul_nn (2845775561/10000000000) (569162837/2000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-49945023/10000000000) (49945023/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1914312433/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9601345217/10000000000) := sin_encl2 _ (1313/1024) (iadd (1914312433/2000000000) (9601345217/10000000000) (imul_nn (4793194319/5000000000) (1198314843/1250000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-14826473/10000000000) (14826473/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (747089311/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (97557777/625000000) := imul_nn (747089311/5000000000) (97557777/625000000) hp3 hc3 (by norm_num)
  have hi3 : (204613597/400000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (129387263/250000000) := imul_nn (204613597/400000000) (129387263/250000000) hp3 hs3 (by norm_num)
  have hS3 : (16126122441/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8125187439/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (398943123/400000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (504548461/500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7609523/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (844925/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (851843/524288) := imul_nn (844925/524288) (851843/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1657/1024) (3459/524288) (by norm_num) hx4
  have hc4 : (-107880287/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-326071/8000000) := cos_encl2 _ (1657/1024) (isub (-107880287/2000000000) (-326071/8000000) (imul_py (-236750123/5000000000) (-473489939/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-65901189/10000000000) (65901189/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (1997088453/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9991907513/10000000000) := sin_encl2 _ (1657/1024) (iadd (1997088453/2000000000) (9991907513/10000000000) (imul_nn (624285387/625000000) (4994391793/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_nx (-3123927/10000000000) (3123927/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-247316731/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-184867141/10000000000) := imul_px (-247316731/10000000000) (-184867141/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (17691509/39062500) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (286331957/625000000) := imul_nn (17691509/39062500) (286331957/625000000) hp4 hs4 (by norm_num)
  have hS4 : (1587880571/1000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (16065507737/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14502604379/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3668070133/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3350105/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (980825/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (988839/524288) := imul_nn (980825/524288) (988839/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3847/2048) (4007/524288) (by norm_num) hx5
  have hc5 : (-3100767537/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-147749987/500000000) := cos_encl2 _ (3847/2048) (isub (-3100767537/10000000000) (-147749987/500000000) (imul_py (-189245491/625000000) (-3027839421/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-72839681/10000000000) (72839681/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9507144111/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2388426457/2500000000) := sin_encl2 _ (3847/2048) (iadd (9507144111/10000000000) (2388426457/2500000000) (imul_nn (1906057159/2000000000) (595660259/625000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-5785421/2500000000) (5785421/2500000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-78375213/625000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1180119443/10000000000) := imul_px (-78375213/625000000) (-1180119443/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (3796807649/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1931840991/5000000000) := imul_nn (3796807649/10000000000) (1931840991/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (7312401151/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (7442694147/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (4574853007/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9267981257/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3019259/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (2184077/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2201715/1048576) := imul_nn (2184077/1048576) (2201715/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4283/2048) (8819/1048576) (by norm_num) hx6
  have hc6 : (-630776549/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4900104269/10000000000) := cos_encl2 _ (4283/2048) (isub (-630776549/1250000000) (-4900104269/10000000000) (imul_py (-2486623139/5000000000) (-4973070383/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-36483057/5000000000) (36483057/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4316755603/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (1743494513/2000000000) := sin_encl2 _ (4283/2048) (iadd (4316755603/5000000000) (1743494513/2000000000) (imul_nn (1735067693/2000000000) (4337822653/5000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-41827259/10000000000) (41827259/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1841855841/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-881831879/5000000000) := imul_px (-1841855841/10000000000) (-881831879/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (3107405473/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (636371461/2000000000) := imul_nn (3107405473/10000000000) (636371461/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (12782946461/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1640215567/1250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (21406817501/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (21717819819/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5530313/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5615035/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (2372005/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2391643/1048576) := imul_nn (2372005/1048576) (2391643/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (1163/512) (9819/1048576) (by norm_num) hx7
  have hc7 : (-651901711/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-6375575873/10000000000) := cos_encl2 _ (1163/512) (isub (-651901711/1000000000) (-6375575873/10000000000) (imul_py (-6447437831/10000000000) (-402947197/625000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-71579279/10000000000) (71579279/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (7583277761/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (7704362169/10000000000) := sin_encl2 _ (1163/512) (iadd (7583277761/10000000000) (7704362169/10000000000) (imul_nn (1528730479/2000000000) (1528797507/2000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-30187317/5000000000) (30187317/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-2181798771/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-420319201/2000000000) := imul_px (-2181798771/10000000000) (-420319201/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (2499693607/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2578512623/10000000000) := imul_nn (2499693607/10000000000) (2578512623/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1060114769/1000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (11020128531/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (5976627777/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (12148166221/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5124791/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1302183/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (316847/131072) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (319441/131072) := imul_nn (316847/131072) (319441/131072) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4971/2048) (1297/131072) (by norm_num) hx8
  have hc8 : (-7620041503/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3745009169/5000000000) := cos_encl2 _ (4971/2048) (isub (-7620041503/10000000000) (-3745009169/5000000000) (imul_py (-1888803717/2500000000) (-7554844973/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-12965327/2000000000) (12965327/2000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (6476156639/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (6625999991/10000000000) := sin_encl2 _ (4971/2048) (iadd (6476156639/10000000000) (6625999991/10000000000) (imul_nn (818864743/1250000000) (3275619343/5000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-14952261/2000000000) (14952261/2000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-473150659/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2287911091/10000000000) := imul_px (-473150659/2000000000) (-2287911091/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (197821553/1000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1028569287/5000000000) := imul_nn (197821553/1000000000) (1028569287/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (1647078879/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (54576359/62500000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (12942363319/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (3294183877/1250000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2395925/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4874821/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (1339049/524288) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1349975/524288) := imul_nn (1339049/524288) (1349975/524288) hT hL9 (by norm_num)
  have hd9 := dtrig _ (1313/512) (5463/524288) (by norm_num) hx9
  have hc9 : (-8437122027/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1664591937/2000000000) := cos_encl2 _ (1313/512) (isub (-8437122027/10000000000) (-1664591937/2000000000) (imul_py (-335210733/400000000) (-8379813387/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-28426851/5000000000) (28426851/5000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (5368672899/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (1385902827/2500000000) := sin_encl2 _ (1313/512) (iadd (5368672899/10000000000) (1385902827/2500000000) (imul_nn (5455994001/10000000000) (2728145103/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-43660551/5000000000) (43660551/5000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-153219177/625000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-594293689/2500000000) := imul_px (-153219177/625000000) (-594293689/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (766690827/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (805381323/5000000000) := imul_nn (766690827/5000000000) (805381323/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (5783887563/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1588760671/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (6854527073/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (13982116831/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4512395/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1148577/4194304) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (2806679/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2829417/1048576) := imul_nn (2806679/1048576) (2829417/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (43/16) (11369/1048576) (by norm_num) hx10
  have hc10 : (-9034153567/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-4469253139/5000000000) := cos_encl2 _ (43/16) (isub (-9034153567/10000000000) (-4469253139/5000000000) (imul_py (-898659403/1000000000) (-1797213163/2000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-47559537/10000000000) (47559537/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (1072194401/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (4483906549/10000000000) := sin_encl2 _ (43/16) (iadd (1072194401/2500000000) (4483906549/10000000000) (imul_nn (2193106581/5000000000) (4386470991/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-48717779/5000000000) (48717779/5000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-77310361/312500000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-300512247/1250000000) := imul_px (-77310361/312500000) (-300512247/1250000000) hp10 hc10 (by norm_num)
  have hi10 : (576754171/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (122788237/1000000000) := imul_nn (576754171/5000000000) (122788237/1000000000) hp10 hs10 (by norm_num)
  have hS10 : (3309956011/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (987736177/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (14285808317/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (456126813/156250000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (8347/32768) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4354485/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (2922961/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2946607/1048576) := imul_nn (2922961/1048576) (2946607/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (1433/512) (11823/1048576) (by norm_num) hx11
  have hc11 : (-9456186659/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-9379797247/10000000000) := cos_encl2 _ (1433/512) (isub (-9456186659/10000000000) (-9379797247/10000000000) (imul_py (-294321603/312500000) (-941769261/1000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-37895363/10000000000) (37895363/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (650902649/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (3467114847/10000000000) := sin_encl2 _ (1433/512) (iadd (650902649/2000000000) (3467114847/10000000000) (imul_nn (134428289/400000000) (3360920867/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-5309699/500000000) (5309699/500000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-1227164953/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2389317859/10000000000) := imul_px (-1227164953/5000000000) (-2389317859/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (829022889/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (899881101/10000000000) := imul_nn (829022889/10000000000) (899881101/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (171125221/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1561626849/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (29400639523/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (30091997133/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4066765/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4146491/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (3029025/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (3053535/1048576) := imul_nn (3029025/1048576) (3053535/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (1485/512) (12255/1048576) (by norm_num) hx12
  have hc12 : (-4869216443/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9681934879/10000000000) := cos_encl2 _ (1485/512) (isub (-4869216443/5000000000) (-9681934879/10000000000) (imul_py (-9710515479/10000000000) (-4854926143/5000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-27917407/10000000000) (27917407/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (1137523831/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (2502189807/10000000000) := sin_encl2 _ (1485/512) (iadd (1137523831/5000000000) (2502189807/10000000000) (imul_nn (597134291/2500000000) (477740061/2000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-56744751/5000000000) (56744751/5000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2406854887/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-293360307/1250000000) := imul_px (-2406854887/10000000000) (-293360307/1250000000) hp12 hc12 (by norm_num)
  have hi12 : (68933399/1250000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (618416519/10000000000) := imul_nn (68933399/1250000000) (618416519/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-775614391/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-785255607/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (5990421343/2000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (7677603413/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have e1 := imul_nx (168707259/5000000000) (678662593/10000000000) hM hS12 (by norm_num)
  have e2 := imul_nn (4352415507/1250000000) (35988765999/10000000000) hT hI12 (by norm_num)
  have e3 := icmul (-7220564661/2500000000) (-880080921/312500000) (((12:ℕ)):ℝ) (by positivity) hr12 (by norm_num)
  have hPR : (627447993/1000000000) ≤ PRe 12 σ t ∧ PRe 12 σ t ≤ (106310489/125000000) := iadd (627447993/1000000000) (106310489/125000000) (iadd (17578369287/5000000000) (2291714287/625000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-1817846229/10000000000) (-912859643/10000000000) hT hS12 (by norm_num)
  have f2 := imul_py (-13435805973/10000000000) (-6435022927/5000000000) hM hI12 (by norm_num)
  have f3 := icmul (206800197/312500000) (1855249557/2500000000) (((12:ℕ)):ℝ) (by positivity) hi12 (by norm_num)
  have hPI : (3631201397/10000000000) ≤ PIm 12 σ t ∧ PIm 12 σ t ≤ (2952670013/5000000000) := isub (3631201397/10000000000) (2952670013/5000000000) (isub (88417597/80000000) (1252294633/1000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (627447993/1000000000)^2 ≤ PRe 12 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3631201397/10000000000)^2 ≤ PIm 12 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 12 σ t (9/16) (73/128) (75/64) (4146491/16777216) (627447993/1000000000) (3631201397/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp12.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx1 (σ t : ℝ) (h1 : (73/128) ≤ σ) (h2 : σ ≤ (37/64)) (h3 : (93/80) ≤ t) (h4 : t ≤ (75/64)) : ZC σ t := by
  refine ⟨10, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (93/80) ≤ t ∧ t ≤ (75/64) := ⟨h3, h4⟩
  have hM : (-55/128) ≤ σ - 1 ∧ σ - 1 ≤ (-27/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11237943/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11298969/16777216) := rpow_mid 2 (by norm_num) rp33 rp34 h1 h2
  have hx2 : (844925/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (851843/1048576) := imul_nn (844925/1048576) (851843/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1657/2048) (3459/1048576) (by norm_num) hx2
  have hc2 : (3438860499/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (6925501757/10000000000) := cos_encl2 _ (1657/2048) (isub (3438860499/5000000000) (6925501757/10000000000) (imul_nn (6901592601/10000000000) (3450815077/5000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-23871603/10000000000) (23871603/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (5635729/7812500) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (7259306131/10000000000) := sin_encl2 _ (1657/2048) (iadd (5635729/7812500) (7259306131/10000000000) (imul_nn (3618249969/5000000000) (7236539313/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-11383409/5000000000) (11383409/5000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4606928619/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4664124827/10000000000) := imul_nn (4606928619/10000000000) (4664124827/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (1208000207/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1222233101/2500000000) := imul_nn (1208000207/2500000000) (1222233101/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (14606928619/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14664124827/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1208000207/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1222233101/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8889637/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4483135/8388608) := rpow_mid 3 (by norm_num) rp35 rp36 h1 h2
  have hx3 : (1339049/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1349975/1048576) := imul_nn (1339049/1048576) (1349975/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1313/1024) (5463/1048576) (by norm_num) hx3
  have hc3 : (1397915269/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (361969901/1250000000) := cos_encl2 _ (1313/1024) (isub (1397915269/5000000000) (361969901/1250000000) (imul_nn (2845775561/10000000000) (569162837/2000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-49945023/10000000000) (49945023/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1914312433/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9601345217/10000000000) := sin_encl2 _ (1313/1024) (iadd (1914312433/2000000000) (9601345217/10000000000) (imul_nn (4793194319/5000000000) (1198314843/1250000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-14826473/10000000000) (14826473/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1481408989/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1547584469/10000000000) := imul_nn (1481408989/10000000000) (1547584469/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2535811459/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2565629887/5000000000) := imul_nn (2535811459/5000000000) (2565629887/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (2011042201/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1013231831/625000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (4951811873/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (5010096089/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7527553/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (951191/2097152) := rpow_mid 4 (by norm_num) rp37 rp38 h1 h2
  have hx4 : (844925/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (851843/524288) := imul_nn (844925/524288) (851843/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1657/1024) (3459/524288) (by norm_num) hx4
  have hc4 : (-107880287/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-326071/8000000) := cos_encl2 _ (1657/1024) (isub (-107880287/2000000000) (-326071/8000000) (imul_py (-236750123/5000000000) (-473489939/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-65901189/10000000000) (65901189/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (1997088453/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9991907513/10000000000) := sin_encl2 _ (1657/1024) (iadd (1997088453/2000000000) (9991907513/10000000000) (imul_nn (624285387/625000000) (4994391793/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_nx (-3123927/10000000000) (3123927/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-244652649/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-182875747/10000000000) := imul_px (-244652649/10000000000) (-182875747/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4480239503/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (56649521/125000000) := imul_nn (4480239503/10000000000) (56649521/125000000) hp4 hs4 (by norm_num)
  have hS4 : (15843684959/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (16028833549/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14383863249/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7276076929/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6616491/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6700215/16777216) := rpow_mid 5 (by norm_num) rp39 rp40 h1 h2
  have hx5 : (980825/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (988839/524288) := imul_nn (980825/524288) (988839/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3847/2048) (4007/524288) (by norm_num) hx5
  have hc5 : (-3100767537/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-147749987/500000000) := cos_encl2 _ (3847/2048) (isub (-3100767537/10000000000) (-147749987/500000000) (imul_py (-189245491/625000000) (-3027839421/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-72839681/10000000000) (72839681/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9507144111/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2388426457/2500000000) := sin_encl2 _ (3847/2048) (iadd (9507144111/10000000000) (2388426457/2500000000) (imul_nn (1906057159/2000000000) (595660259/625000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-5785421/2500000000) (5785421/2500000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-619167363/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-72835867/625000000) := imul_px (-619167363/5000000000) (-72835867/625000000) hp5 hc5 (by norm_num)
  have hi5 : (234335413/625000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1907702777/5000000000) := imul_nn (234335413/625000000) (1907702777/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (14605350233/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (14863459677/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (18133229857/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (4591889853/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (2977289/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6038523/16777216) := rpow_mid 6 (by norm_num) rp41 rp42 h1 h2
  have hx6 : (2184077/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2201715/1048576) := imul_nn (2184077/1048576) (2201715/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4283/2048) (8819/1048576) (by norm_num) hx6
  have hc6 : (-630776549/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4900104269/10000000000) := cos_encl2 _ (4283/2048) (isub (-630776549/1250000000) (-4900104269/10000000000) (imul_py (-2486623139/5000000000) (-4973070383/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-36483057/5000000000) (36483057/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4316755603/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (1743494513/2000000000) := sin_encl2 _ (4283/2048) (iadd (4316755603/5000000000) (1743494513/2000000000) (imul_nn (1735067693/2000000000) (4337822653/5000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-41827259/10000000000) (41827259/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-908126521/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-54348359/312500000) := imul_px (-908126521/5000000000) (-54348359/312500000) hp6 hc6 (by norm_num)
  have hi6 : (3064210169/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (784406939/2500000000) := imul_nn (3064210169/10000000000) (784406939/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (12789097191/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (13124312189/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (10598720013/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (672037099/312500000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5446875/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2765159/8388608) := rpow_mid 7 (by norm_num) rp43 rp44 h1 h2
  have hx7 : (2372005/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2391643/1048576) := imul_nn (2372005/1048576) (2391643/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (1163/512) (9819/1048576) (by norm_num) hx7
  have hc7 : (-651901711/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-6375575873/10000000000) := cos_encl2 _ (1163/512) (isub (-651901711/1000000000) (-6375575873/10000000000) (imul_py (-6447437831/10000000000) (-402947197/625000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-71579279/10000000000) (71579279/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (7583277761/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (7704362169/10000000000) := sin_encl2 _ (1163/512) (iadd (7583277761/10000000000) (7704362169/10000000000) (imul_nn (1528730479/2000000000) (1528797507/2000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-30187317/5000000000) (30187317/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-107444041/500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-2069888403/10000000000) := imul_px (-107444041/500000000) (-2069888403/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (9847919/40000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2539609241/10000000000) := imul_nn (9847919/40000000) (2539609241/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (10640216371/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (5527211893/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (184839217/78125000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (24044796409/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (157569/524288) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1281199/4194304) := rpow_mid 8 (by norm_num) rp45 rp46 h1 h2
  have hx8 : (316847/131072) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (319441/131072) := imul_nn (316847/131072) (319441/131072) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4971/2048) (1297/131072) (by norm_num) hx8
  have hc8 : (-7620041503/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3745009169/5000000000) := cos_encl2 _ (4971/2048) (isub (-7620041503/10000000000) (-3745009169/5000000000) (imul_py (-1888803717/2500000000) (-7554844973/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-12965327/2000000000) (12965327/2000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (6476156639/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (6625999991/10000000000) := sin_encl2 _ (4971/2048) (iadd (6476156639/10000000000) (6625999991/10000000000) (imul_nn (818864743/1250000000) (3275619343/5000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-14952261/2000000000) (14952261/2000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1163815207/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1125521373/5000000000) := imul_px (-1163815207/5000000000) (-1125521373/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (486584437/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1011994429/5000000000) := imul_nn (486584437/2500000000) (1011994429/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (8312585957/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (110042263/125000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (6401439381/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (26068785267/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (588787/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4791855/16777216) := rpow_mid 9 (by norm_num) rp47 rp48 h1 h2
  have hx9 : (1339049/524288) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1349975/524288) := imul_nn (1339049/524288) (1349975/524288) hT hL9 (by norm_num)
  have hd9 := dtrig _ (1313/512) (5463/524288) (by norm_num) hx9
  have hc9 : (-8437122027/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1664591937/2000000000) := cos_encl2 _ (1313/512) (isub (-8437122027/10000000000) (-1664591937/2000000000) (imul_py (-335210733/400000000) (-8379813387/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-28426851/5000000000) (28426851/5000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (5368672899/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (1385902827/2500000000) := sin_encl2 _ (1313/512) (iadd (5368672899/10000000000) (1385902827/2500000000) (imul_nn (5455994001/10000000000) (2728145103/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-43660551/5000000000) (43660551/5000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-1204891961/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2336716873/10000000000) := imul_px (-1204891961/5000000000) (-2336716873/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (30145691/200000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (791674303/5000000000) := imul_nn (30145691/200000000) (791674303/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (1180560407/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (6466664167/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (13556521037/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (27652133873/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1107987/4194304) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (282025/1048576) := rpow_mid 10 (by norm_num) rp49 rp50 h1 h2
  have hx10 : (2806679/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2829417/1048576) := imul_nn (2806679/1048576) (2829417/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (43/16) (11369/1048576) (by norm_num) hx10
  have hc10 : (-9034153567/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-4469253139/5000000000) := cos_encl2 _ (43/16) (isub (-9034153567/10000000000) (-4469253139/5000000000) (imul_py (-898659403/1000000000) (-1797213163/2000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-47559537/10000000000) (47559537/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (1072194401/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (4483906549/10000000000) := sin_encl2 _ (43/16) (iadd (1072194401/2500000000) (4483906549/10000000000) (imul_nn (2193106581/5000000000) (4386470991/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-48717779/5000000000) (48717779/5000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-151864121/625000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-1180618853/5000000000) := imul_px (-151864121/625000000) (-1180618853/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (1132943589/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (602995751/5000000000) := imul_nn (1132943589/10000000000) (602995751/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (3472976099/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (4105426461/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (28245985663/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (230865003/80000000) := SI_step 9 hI9 hi10 (by norm_num)
  have e1 := imul_py (-1764050433/10000000000) (-1465161791/10000000000) hM hS10 (by norm_num)
  have e2 := imul_nn (32835958333/10000000000) (16909057837/5000000000) hT hI10 (by norm_num)
  have e3 := icmul (-151864121/62500000) (-1180618853/500000000) (((10:ℕ)):ℝ) (by positivity) hr10 (by norm_num)
  have hPR : (338682427/500000000) ≤ PRe 10 σ t ∧ PRe 10 σ t ≤ (8740576823/10000000000) := iadd (338682427/500000000) (8740576823/10000000000) (iadd (310719079/100000000) (32352953883/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (807466943/2000000000) (2405523317/5000000000) hT hS10 (by norm_num)
  have f2 := imul_py (-3099993937/2500000000) (-11916275201/10000000000) hM hI10 (by norm_num)
  have f3 := icmul (1132943589/1000000000) (602995751/500000000) (((10:ℕ)):ℝ) (by positivity) hi10 (by norm_num)
  have hPI : (243355931/625000000) ≤ PIm 10 σ t ∧ PIm 10 σ t ≤ (1470396623/2500000000) := isub (243355931/625000000) (1470396623/2500000000) (isub (3988402479/2500000000) (8605511191/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (338682427/500000000)^2 ≤ PRe 10 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (243355931/625000000)^2 ≤ PIm 10 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 10 σ t (73/128) (37/64) (75/64) (282025/1048576) (338682427/500000000) (243355931/625000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp10.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx2 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (73/128)) (h3 : (75/64) ≤ t) (h4 : t ≤ (189/160)) : ZC σ t := by
  refine ⟨13, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (75/64) ≤ t ∧ t ≤ (189/160) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-55/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2824741/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (425763/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (429277/524288) := imul_nn (425763/524288) (429277/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (835/1024) (1757/524288) (by norm_num) hx2
  have hc2 : (6831120359/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1375990771/2000000000) := cos_encl2 _ (835/1024) (isub (6831120359/10000000000) (1375990771/2000000000) (imul_nn (3427758929/5000000000) (1713889089/2500000000) pt51.1 hd2.1 (by norm_num)) (imul_px (-24397499/10000000000) (24397499/10000000000) pt51.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (7257187103/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (292127073/400000000) := sin_encl2 _ (835/1024) (iadd (7257187103/10000000000) (292127073/400000000) (imul_nn (7280161523/10000000000) (1456040481/2000000000) pt51.2 hd2.1 (by norm_num)) (imul_px (-1148721/500000000) (1148721/500000000) pt51.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1150139913/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4658608691/10000000000) := imul_nn (1150139913/2500000000) (4658608691/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (152734473/312500000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4945184771/10000000000) := imul_nn (152734473/312500000) (4945184771/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3650139913/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14658608691/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (152734473/312500000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4945184771/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8966265/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1349753/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1360775/1048576) := imul_nn (1349753/1048576) (1360775/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2647/2048) (5511/1048576) (by norm_num) hx3
  have hc3 : (1348397259/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (279790161/1000000000) := cos_encl2 _ (2647/2048) (isub (1348397259/5000000000) (279790161/1000000000) (imul_nn (2747329091/10000000000) (2747367037/10000000000) pt52.1 hd3.1 (by norm_num)) (imul_px (-50534573/10000000000) (50534573/10000000000) pt52.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9600622839/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2407408577/2500000000) := sin_encl2 _ (2647/2048) (iadd (9600622839/10000000000) (2407408577/2500000000) (imul_nn (4807531087/5000000000) (9615194973/10000000000) pt52.2 hd3.1 (by norm_num)) (imul_px (-2887867/2000000000) (2887867/2000000000) pt52.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1441250699/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (754087731/5000000000) := imul_nn (1441250699/10000000000) (754087731/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (5130870851/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5190739417/10000000000) := imul_nn (5130870851/10000000000) (5190739417/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (16041810351/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16166784153/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (10018373987/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2533981047/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7609523/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1703053/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1717107/1048576) := imul_nn (1703053/1048576) (1717107/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (835/512) (7027/1048576) (by norm_num) hx4
  have hc4 : (-667163263/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-533362081/10000000000) := cos_encl2 _ (835/512) (isub (-667163263/10000000000) (-533362081/10000000000) (imul_py (-150067353/2500000000) (-150063983/2500000000) pt53.1 hd4.1 (by norm_num)) (imul_px (-66893851/10000000000) (66893851/10000000000) pt53.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9977720741/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4992995131/5000000000) := sin_encl2 _ (835/512) (iadd (9977720741/10000000000) (4992995131/5000000000) (imul_nn (9981743429/10000000000) (4990983787/5000000000) pt53.2 hd4.1 (by norm_num)) (imul_nx (-125709/312500000) (125709/312500000) pt53.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-305895807/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-12095663/500000000) := imul_px (-305895807/10000000000) (-12095663/500000000) hp4 hc4 (by norm_num)
  have hi4 : (4525524107/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4578598239/10000000000) := imul_nn (4525524107/10000000000) (4578598239/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (983494659/625000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (15924870893/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (7271949047/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14714522427/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3350105/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1977573/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1993499/1048576) := imul_nn (1977573/1048576) (1993499/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1939/1024) (7963/1048576) (by norm_num) hx5
  have hc5 : (-648771349/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-3099725679/10000000000) := cos_encl2 _ (1939/1024) (isub (-648771349/2000000000) (-3099725679/10000000000) (imul_py (-3171836943/10000000000) (-3171745481/10000000000) pt54.1 hd5.1 (by norm_num)) (imul_px (-36009901/5000000000) (36009901/5000000000) pt54.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (472964023/500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (380309139/400000000) := sin_encl2 _ (1939/1024) (iadd (472964023/500000000) (380309139/400000000) (imul_nn (1896673547/2000000000) (23709103/25000000) pt54.2 hd5.1 (by norm_num)) (imul_nx (-963491/400000000) (963491/400000000) pt54.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-131187113/1000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-30947943/250000000) := imul_px (-131187113/1000000000) (-30947943/250000000) hp5 hc5 (by norm_num)
  have hi5 : (3777692647/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (769017591/2000000000) := imul_nn (3777692647/10000000000) (769017591/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (7212021707/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (14686953173/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (18321590741/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9279805191/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3019259/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (34395/16384) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (34677/16384) := imul_nn (34395/16384) (34677/16384) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4317/2048) (141/16384) (by norm_num) hx6
  have hc6 : (-2595262519/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-5042452691/10000000000) := cos_encl2 _ (4317/2048) (isub (-2595262519/5000000000) (-5042452691/10000000000) (imul_py (-2558291801/5000000000) (-5116394127/10000000000) pt55.1 hd6.1 (by norm_num)) (imul_px (-18485359/2500000000) (18485359/2500000000) pt55.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (8547538643/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (8635923011/10000000000) := sin_encl2 _ (4317/2048) (iadd (8547538643/10000000000) (8635923011/10000000000) (imul_nn (4295785871/5000000000) (1073986239/1250000000) pt55.2 hd6.1 (by norm_num)) (imul_nx (-44033099/10000000000) (44033099/10000000000) pt55.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1894529623/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-453724583/2500000000) := imul_px (-1894529623/10000000000) (-453724583/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (769115477/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3152091907/10000000000) := imul_nn (769115477/2500000000) (3152091907/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (12529513791/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (12872054841/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (21398052649/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (21711702289/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5530313/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5615035/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (1195567/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1205201/524288) := imul_nn (1195567/524288) (1205201/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4689/2048) (4817/524288) (by norm_num) hx7
  have hc7 : (-6653626573/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1303010113/2000000000) := cos_encl2 _ (4689/2048) (isub (-6653626573/10000000000) (-1303010113/2000000000) (imul_py (-263379101/400000000) (-6584199613/10000000000) pt56.1 hd7.1 (by norm_num)) (imul_px (-8643631/1250000000) (8643631/1250000000) pt56.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (3732725269/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1896690147/2500000000) := sin_encl2 _ (4689/2048) (iadd (3732725269/5000000000) (1896690147/2500000000) (imul_nn (1881486683/2500000000) (3763132197/5000000000) pt56.2 hd7.1 (by norm_num)) (imul_nx (-30248097/5000000000) (30248097/5000000000) pt56.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1113425079/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-17180571/80000000) := imul_px (-1113425079/5000000000) (-17180571/80000000) hp7 hc7 (by norm_num)
  have hi7 : (2460853943/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2539153471/10000000000) := imul_nn (2460853943/10000000000) (2539153471/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (10302663633/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (5362241733/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (745590831/312500000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (303135697/125000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5124791/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1302183/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (2555217/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2576047/1048576) := imul_nn (2555217/1048576) (2576047/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (5011/2048) (10415/1048576) (by norm_num) hx8
  have hc8 : (-309812477/400000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3808874193/5000000000) := cos_encl2 _ (5011/2048) (isub (-309812477/400000000) (-3808874193/5000000000) (imul_py (-120026869/156250000) (-1536268139/2000000000) pt57.1 hd8.1 (by norm_num)) (imul_px (-63592309/10000000000) (63592309/10000000000) pt57.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (6325821131/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (3239367293/5000000000) := sin_encl2 _ (5011/2048) (iadd (6325821131/10000000000) (3239367293/5000000000) (imul_nn (128042399/200000000) (6402435767/10000000000) pt57.2 hd8.1 (by norm_num)) (imul_nx (-76298819/10000000000) (76298819/10000000000) pt57.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2404645329/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2326927683/10000000000) := imul_px (-2404645329/10000000000) (-2326927683/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (483073461/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (502854469/2500000000) := imul_nn (483073461/2500000000) (502854469/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (15425817/19531250) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (8397555783/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (6447800109/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (6565568409/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2395925/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4874821/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (1349753/524288) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1360775/524288) := imul_nn (1349753/524288) (1360775/524288) hT hL9 (by norm_num)
  have hd9 := dtrig _ (2647/1024) (5511/524288) (by norm_num) hx9
  have hc9 : (-4272964841/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1686878203/2000000000) := cos_encl2 _ (2647/1024) (isub (-4272964841/5000000000) (-1686878203/2000000000) (imul_py (-4245197437/5000000000) (-8489925823/10000000000) pt58.1 hd9.1 (by norm_num)) (imul_px (-6941851/1250000000) (6941851/1250000000) pt58.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (1038751229/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (5372539867/10000000000) := sin_encl2 _ (2647/1024) (iadd (1038751229/2000000000) (5372539867/10000000000) (imul_nn (1320750517/2500000000) (660411743/1250000000) pt58.2 hd9.1 (by norm_num)) (imul_nx (-89245923/10000000000) (89245923/10000000000) pt58.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2483122199/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-481800277/2000000000) := imul_px (-2483122199/10000000000) (-481800277/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (74171127/500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (156105579/1000000000) := imul_nn (74171127/500000000) (156105579/1000000000) hp9 hs9 (by norm_num)
  have hS9 : (1082979221/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2994277199/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (26635374/9765625) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (13911664713/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4512395/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1148577/4194304) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (707275/262144) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (713013/262144) := imul_nn (707275/262144) (713013/262144) hT hL10 (by norm_num)
  have hd10 := dtrig _ (1387/512) (2869/262144) (by norm_num) hx10
  have hc10 : (-72997093/80000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-9032326529/10000000000) := cos_encl2 _ (1387/512) (isub (-72997093/80000000) (-9032326529/10000000000) (imul_py (-9078753439/10000000000) (-1815641943/2000000000) pt59.1 hd10.1 (by norm_num)) (imul_px (-22941593/5000000000) (22941593/5000000000) pt59.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (4092789889/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2145881691/5000000000) := sin_encl2 _ (1387/512) (iadd (4092789889/10000000000) (2145881691/5000000000) (imul_nn (2096075547/5000000000) (4192402177/10000000000) pt59.2 hd10.1 (by norm_num)) (imul_nx (-19872241/2000000000) (19872241/2000000000) pt59.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-1249354811/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2429331843/10000000000) := imul_px (-1249354811/5000000000) (-2429331843/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (220159109/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (587632741/5000000000) := imul_nn (220159109/2000000000) (587632741/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (2916186483/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (711844511/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (28375418521/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (7249648727/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (8347/32768) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4354485/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (2946533/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2970139/1048576) := imul_nn (2946533/1048576) (2970139/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (2889/1024) (11803/1048576) (by norm_num) hx11
  have hc11 : (-9526839483/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-118191959/125000000) := cos_encl2 _ (2889/1024) (isub (-9526839483/10000000000) (-118191959/125000000) (imul_py (-2372849687/2500000000) (-1898159491/2000000000) pt60.1 hd11.1 (by norm_num)) (imul_px (-7088147/2000000000) (7088147/2000000000) pt60.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (380188817/1250000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (325538451/1000000000) := sin_encl2 _ (2889/1024) (iadd (380188817/1250000000) (325538451/1000000000) (imul_nn (314834779/1000000000) (393568407/1250000000) pt60.2 hd11.1 (by norm_num)) (imul_nx (-53418627/5000000000) (53418627/5000000000) pt60.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-309083459/1250000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2408565141/10000000000) := imul_px (-309083459/1250000000) (-2408565141/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (774764661/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (422463507/5000000000) := imul_nn (774764661/10000000000) (422463507/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (443518811/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (575328707/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (14575091591/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (14921760961/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4066765/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4146491/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (3053453/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (3078259/1048576) := imul_nn (3053453/1048576) (3078259/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (1497/512) (12403/1048576) (by norm_num) hx12
  have hc12 : (-1223672947/1250000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4868795259/5000000000) := cos_encl2 _ (1497/512) (isub (-1223672947/1250000000) (-4868795259/5000000000) (imul_py (-4881914283/5000000000) (-1220393191/1250000000) pt61.1 hd12.1 (by norm_num)) (imul_px (-2555501/1000000000) (2555501/1000000000) pt61.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (2044833059/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1137982789/5000000000) := sin_encl2 _ (1497/512) (iadd (2044833059/10000000000) (1137982789/5000000000) (imul_nn (2160323749/10000000000) (270059361/1250000000) pt61.2 hd12.1 (by norm_num)) (imul_nx (-11549069/1000000000) (11549069/1000000000) pt61.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2419447357/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-590093319/2500000000) := imul_px (-2419447357/10000000000) (-590093319/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (495663613/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (562505173/10000000000) := imul_nn (495663613/10000000000) (562505173/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-987964273/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-604857931/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (5929169359/2000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (6081205419/2000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3885293/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (990985/4194304) := rpow_mid 13 (by norm_num) rp63 rp64 h1 h2
  have hx13 : (3151809/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3177535/1048576) := imul_nn (3151809/1048576) (3177535/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (6181/2048) (12863/1048576) (by norm_num) hx13
  have hc13 : (-2484729473/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9907942017/10000000000) := cos_encl2 _ (6181/2048) (isub (-2484729473/2500000000) (-9907942017/10000000000) (imul_py (-4961901647/5000000000) (-1984611323/2000000000) pt62.1 hd13.1 (by norm_num)) (imul_px (-7557299/5000000000) (7557299/5000000000) pt62.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (277573581/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (67692993/500000000) := sin_encl2 _ (6181/2048) (iadd (277573581/2500000000) (67692993/500000000) (imul_nn (616015369/5000000000) (616061723/5000000000) pt62.2 hd13.1 (by norm_num)) (imul_nx (-60868207/5000000000) (60868207/5000000000) pt62.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-1174130267/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-573624041/2500000000) := imul_px (-1174130267/5000000000) (-573624041/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (51424727/2000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (63975087/2000000000) := imul_nn (51424727/2000000000) (63975087/2000000000) hp13 hs13 (by norm_num)
  have hS13 : (-108104727/250000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1752106013/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (2990297043/1000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (3072590253/1000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_nx (188214513/1250000000) (1891832723/10000000000) hM hS13 (by norm_num)
  have e2 := imul_nn (2190158967/625000000) (9073743091/2500000000) hT hI13 (by norm_num)
  have e3 := icmul (-15263693471/5000000000) (-7457112533/2500000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (3010436317/5000000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (1671670991/2000000000) := iadd (3010436317/5000000000) (1671670991/2000000000) (iadd (4568532447/1250000000) (38186805087/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-5107948351/10000000000) (-4106498467/10000000000) hT hS13 (by norm_num)
  have f2 := imul_py (-13442582357/10000000000) (-6424466303/5000000000) hM hI13 (by norm_num)
  have f3 := icmul (668521451/2000000000) (831676131/2000000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (8956509/25000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (1198695327/2000000000) := isub (8956509/25000000) (1198695327/2000000000) (isub (1548196851/2000000000) (933608389/1000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3010436317/5000000000)^2 ≤ PRe 13 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (8956509/25000000)^2 ≤ PIm 13 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 13 σ t (9/16) (73/128) (189/160) (990985/4194304) (3010436317/5000000000) (8956509/25000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx3 (σ t : ℝ) (h1 : (73/128) ≤ σ) (h2 : σ ≤ (37/64)) (h3 : (75/64) ≤ t) (h4 : t ≤ (189/160)) : ZC σ t := by
  refine ⟨11, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (75/64) ≤ t ∧ t ≤ (189/160) := ⟨h3, h4⟩
  have hM : (-55/128) ≤ σ - 1 ∧ σ - 1 ≤ (-27/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11237943/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11298969/16777216) := rpow_mid 2 (by norm_num) rp33 rp34 h1 h2
  have hx2 : (425763/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (429277/524288) := imul_nn (425763/524288) (429277/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (835/1024) (1757/524288) (by norm_num) hx2
  have hc2 : (6831120359/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1375990771/2000000000) := cos_encl2 _ (835/1024) (isub (6831120359/10000000000) (1375990771/2000000000) (imul_nn (3427758929/5000000000) (1713889089/2500000000) pt51.1 hd2.1 (by norm_num)) (imul_px (-24397499/10000000000) (24397499/10000000000) pt51.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (7257187103/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (292127073/400000000) := sin_encl2 _ (835/1024) (iadd (7257187103/10000000000) (292127073/400000000) (imul_nn (7280161523/10000000000) (1456040481/2000000000) pt51.2 hd2.1 (by norm_num)) (imul_px (-1148721/500000000) (1148721/500000000) pt51.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (915142789/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2316724817/5000000000) := imul_nn (915142789/2000000000) (2316724817/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (2430553883/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (983695609/2000000000) := imul_nn (2430553883/5000000000) (983695609/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (2915142789/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7316724817/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2430553883/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (983695609/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8889637/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4483135/8388608) := rpow_mid 3 (by norm_num) rp35 rp36 h1 h2
  have hx3 : (1349753/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1360775/1048576) := imul_nn (1349753/1048576) (1360775/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2647/2048) (5511/1048576) (by norm_num) hx3
  have hc3 : (1348397259/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (279790161/1000000000) := cos_encl2 _ (2647/2048) (isub (1348397259/5000000000) (279790161/1000000000) (imul_nn (2747329091/10000000000) (2747367037/10000000000) pt52.1 hd3.1 (by norm_num)) (imul_px (-50534573/10000000000) (50534573/10000000000) pt52.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9600622839/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2407408577/2500000000) := sin_encl2 _ (2647/2048) (iadd (9600622839/10000000000) (2407408577/2500000000) (imul_nn (4807531087/5000000000) (9615194973/10000000000) pt52.2 hd3.1 (by norm_num)) (imul_px (-2887867/2000000000) (2887867/2000000000) pt52.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1428933401/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (747643151/5000000000) := imul_nn (1428933401/10000000000) (747643151/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (5087021113/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5146378351/10000000000) := imul_nn (5087021113/10000000000) (5146378351/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (8002323673/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (252011499/156250000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (9948128879/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2516214099/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7527553/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (951191/2097152) := rpow_mid 4 (by norm_num) rp37 rp38 h1 h2
  have hx4 : (1703053/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1717107/1048576) := imul_nn (1703053/1048576) (1717107/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (835/512) (7027/1048576) (by norm_num) hx4
  have hc4 : (-667163263/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-533362081/10000000000) := cos_encl2 _ (835/512) (isub (-667163263/10000000000) (-533362081/10000000000) (imul_py (-150067353/2500000000) (-150063983/2500000000) pt53.1 hd4.1 (by norm_num)) (imul_px (-66893851/10000000000) (66893851/10000000000) pt53.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9977720741/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4992995131/5000000000) := sin_encl2 _ (835/512) (iadd (9977720741/10000000000) (4992995131/5000000000) (imul_nn (9981743429/10000000000) (4990983787/5000000000) pt53.2 hd4.1 (by norm_num)) (imul_nx (-125709/312500000) (125709/312500000) pt53.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-151300357/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-239307363/10000000000) := imul_px (-151300357/5000000000) (-239307363/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (559596879/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (566159729/1250000000) := imul_nn (559596879/1250000000) (566159729/1250000000) hp4 hs4 (by norm_num)
  have hS4 : (1962755829/1250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (15889428573/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14424903911/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3648533557/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6616491/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6700215/16777216) := rpow_mid 5 (by norm_num) rp39 rp40 h1 h2
  have hx5 : (1977573/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1993499/1048576) := imul_nn (1977573/1048576) (1993499/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1939/1024) (7963/1048576) (by norm_num) hx5
  have hc5 : (-648771349/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-3099725679/10000000000) := cos_encl2 _ (1939/1024) (isub (-648771349/2000000000) (-3099725679/10000000000) (imul_py (-3171836943/10000000000) (-3171745481/10000000000) pt54.1 hd5.1 (by norm_num)) (imul_px (-36009901/5000000000) (36009901/5000000000) pt54.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (472964023/500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (380309139/400000000) := sin_encl2 _ (1939/1024) (iadd (472964023/500000000) (380309139/400000000) (imul_nn (1896673547/2000000000) (23709103/25000000) pt54.2 hd5.1 (by norm_num)) (imul_nx (-963491/400000000) (963491/400000000) pt54.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-259095879/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1222449961/10000000000) := imul_px (-259095879/2000000000) (-1222449961/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (3730490447/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (3797043857/10000000000) := imul_nn (3730490447/10000000000) (3797043857/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (14406567237/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (3666744653/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (9077697179/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (3678235617/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (2977289/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6038523/16777216) := rpow_mid 6 (by norm_num) rp41 rp42 h1 h2
  have hx6 : (34395/16384) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (34677/16384) := imul_nn (34395/16384) (34677/16384) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4317/2048) (141/16384) (by norm_num) hx6
  have hc6 : (-2595262519/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-5042452691/10000000000) := cos_encl2 _ (4317/2048) (isub (-2595262519/5000000000) (-5042452691/10000000000) (imul_py (-2558291801/5000000000) (-5116394127/10000000000) pt55.1 hd6.1 (by norm_num)) (imul_px (-18485359/2500000000) (18485359/2500000000) pt55.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (8547538643/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (8635923011/10000000000) := sin_encl2 _ (4317/2048) (iadd (8547538643/10000000000) (8635923011/10000000000) (imul_nn (4295785871/5000000000) (1073986239/1250000000) pt55.2 hd6.1 (by norm_num)) (imul_nx (-44033099/10000000000) (44033099/10000000000) pt55.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-186819463/1000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-894834931/5000000000) := imul_px (-186819463/1000000000) (-894834931/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (379212093/1250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3108276113/10000000000) := imul_nn (379212093/1250000000) (3108276113/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (12538372607/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (10301847/8000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (10594545551/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (10749727099/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5446875/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2765159/8388608) := rpow_mid 7 (by norm_num) rp43 rp44 h1 h2
  have hx7 : (1195567/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1205201/524288) := imul_nn (1195567/524288) (1205201/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4689/2048) (4817/524288) (by norm_num) hx7
  have hc7 : (-6653626573/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1303010113/2000000000) := cos_encl2 _ (4689/2048) (isub (-6653626573/10000000000) (-1303010113/2000000000) (imul_py (-263379101/400000000) (-6584199613/10000000000) pt56.1 hd7.1 (by norm_num)) (imul_px (-8643631/1250000000) (8643631/1250000000) pt56.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (3732725269/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1896690147/2500000000) := sin_encl2 _ (4689/2048) (iadd (3732725269/5000000000) (1896690147/2500000000) (imul_nn (1881486683/2500000000) (3763132197/5000000000) pt56.2 hd7.1 (by norm_num)) (imul_nx (-30248097/5000000000) (30248097/5000000000) pt56.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-2193252493/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-2115170123/10000000000) := imul_px (-2193252493/10000000000) (-2115170123/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (96949043/400000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2500843921/10000000000) := imul_nn (96949043/400000000) (2500843921/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (5172560057/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (10762138627/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (23612817177/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (24000298119/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (157569/524288) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1281199/4194304) := rpow_mid 8 (by norm_num) rp45 rp46 h1 h2
  have hx8 : (2555217/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2576047/1048576) := imul_nn (2555217/1048576) (2576047/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (5011/2048) (10415/1048576) (by norm_num) hx8
  have hc8 : (-309812477/400000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3808874193/5000000000) := cos_encl2 _ (5011/2048) (isub (-309812477/400000000) (-3808874193/5000000000) (imul_py (-120026869/156250000) (-1536268139/2000000000) pt57.1 hd8.1 (by norm_num)) (imul_px (-63592309/10000000000) (63592309/10000000000) pt57.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (6325821131/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (3239367293/5000000000) := sin_encl2 _ (5011/2048) (iadd (6325821131/10000000000) (3239367293/5000000000) (imul_nn (128042399/200000000) (6402435767/10000000000) pt57.2 hd8.1 (by norm_num)) (imul_nx (-76298819/10000000000) (76298819/10000000000) pt57.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2365895723/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2289430609/10000000000) := imul_px (-2365895723/10000000000) (-2289430609/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (950578031/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (79160197/400000000) := imul_nn (950578031/5000000000) (79160197/400000000) hp8 hs8 (by norm_num)
  have hS8 : (7979224391/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (4236354009/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (25513973239/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (6494825761/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (588787/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4791855/16777216) := rpow_mid 9 (by norm_num) rp47 rp48 h1 h2
  have hx9 : (1349753/524288) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1360775/524288) := imul_nn (1349753/524288) (1360775/524288) hT hL9 (by norm_num)
  have hd9 := dtrig _ (2647/1024) (5511/524288) (by norm_num) hx9
  have hc9 : (-4272964841/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1686878203/2000000000) := cos_encl2 _ (2647/1024) (isub (-4272964841/5000000000) (-1686878203/2000000000) (imul_py (-4245197437/5000000000) (-8489925823/10000000000) pt58.1 hd9.1 (by norm_num)) (imul_px (-6941851/1250000000) (6941851/1250000000) pt58.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (1038751229/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (5372539867/10000000000) := sin_encl2 _ (2647/1024) (iadd (1038751229/2000000000) (5372539867/10000000000) (imul_nn (1320750517/2500000000) (660411743/1250000000) pt58.2 hd9.1 (by norm_num)) (imul_nx (-89245923/10000000000) (89245923/10000000000) pt58.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-1220430609/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1184000917/5000000000) := imul_px (-1220430609/5000000000) (-1184000917/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (729087853/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (767243863/5000000000) := imul_nn (729087853/5000000000) (767243863/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (5538363173/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (763088273/1250000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (5394429789/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (2751379077/1000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1107987/4194304) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (282025/1048576) := rpow_mid 10 (by norm_num) rp49 rp50 h1 h2
  have hx10 : (707275/262144) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (713013/262144) := imul_nn (707275/262144) (713013/262144) hT hL10 (by norm_num)
  have hd10 := dtrig _ (1387/512) (2869/262144) (by norm_num) hx10
  have hc10 : (-72997093/80000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-9032326529/10000000000) := cos_encl2 _ (1387/512) (isub (-72997093/80000000) (-9032326529/10000000000) (imul_py (-9078753439/10000000000) (-1815641943/2000000000) pt59.1 hd10.1 (by norm_num)) (imul_px (-22941593/5000000000) (22941593/5000000000) pt59.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (4092789889/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2145881691/5000000000) := sin_encl2 _ (1387/512) (iadd (4092789889/10000000000) (2145881691/5000000000) (imul_nn (2096075547/5000000000) (4192402177/10000000000) pt59.2 hd10.1 (by norm_num)) (imul_nx (-19872241/2000000000) (19872241/2000000000) pt59.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2454162259/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2386021703/10000000000) := imul_px (-2454162259/10000000000) (-2386021703/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (270292639/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (288578169/2500000000) := imul_nn (270292639/2500000000) (288578169/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (1542100457/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3718684481/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (28053319501/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (14334051723/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1048587/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4273669/16777216) := rpow_mid 11 (by norm_num) rp65 rp66 h1 h2
  have hx11 : (2946533/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2970139/1048576) := imul_nn (2946533/1048576) (2970139/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (2889/1024) (11803/1048576) (by norm_num) hx11
  have hc11 : (-9526839483/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-118191959/125000000) := cos_encl2 _ (2889/1024) (isub (-9526839483/10000000000) (-118191959/125000000) (imul_py (-2372849687/2500000000) (-1898159491/2000000000) pt60.1 hd11.1 (by norm_num)) (imul_px (-7088147/2000000000) (7088147/2000000000) pt60.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (380188817/1250000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (325538451/1000000000) := sin_encl2 _ (2889/1024) (iadd (380188817/1250000000) (325538451/1000000000) (imul_nn (314834779/1000000000) (393568407/1250000000) pt60.2 hd11.1 (by norm_num)) (imul_nx (-53418627/5000000000) (53418627/5000000000) pt60.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2426776801/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2363863977/10000000000) := imul_px (-2426776801/10000000000) (-2363863977/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (76038561/1000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (414622899/5000000000) := imul_nn (76038561/1000000000) (414622899/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (657424113/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (169352563/1250000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (28813705111/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (7374337311/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have e1 := imul_py (-145537359/2500000000) (-277350797/10000000000) hM hS11 (by norm_num)
  have e2 := imul_nn (8441515169/2500000000) (6968748759/2000000000) hT hI11 (by norm_num)
  have e3 := icmul (-26694544811/10000000000) (-26002503747/10000000000) (((11:ℕ)):ℝ) (by positivity) hr11 (by norm_num)
  have hPR : (6489366429/10000000000) ≤ PRe 11 σ t ∧ PRe 11 σ t ≤ (8563889251/10000000000) := iadd (6489366429/10000000000) (8563889251/10000000000) (iadd (829597781/250000000) (17283196499/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (385209441/5000000000) (1600381721/10000000000) hT hS11 (by norm_num)
  have f2 := imul_py (-6337321127/5000000000) (-12155781843/10000000000) hM hI11 (by norm_num)
  have f3 := icmul (836424171/1000000000) (4560851889/5000000000) (((11:ℕ)):ℝ) (by positivity) hi11 (by norm_num)
  have hPI : (3804496947/10000000000) ≤ PIm 11 σ t ∧ PIm 11 σ t ≤ (1182156453/2000000000) := isub (3804496947/10000000000) (1182156453/2000000000) (isub (517048029/400000000) (571000959/400000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6489366429/10000000000)^2 ≤ PRe 11 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3804496947/10000000000)^2 ≤ PIm 11 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 11 σ t (73/128) (37/64) (189/160) (4273669/16777216) (6489366429/10000000000) (3804496947/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp11.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx4 (σ t : ℝ) (h1 : (37/64) ≤ σ) (h2 : σ ≤ (19/32)) (h3 : (93/80) ≤ t) (h4 : t ≤ (75/64)) : ZC σ t := by
  refine ⟨13, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (93/80) ≤ t ∧ t ≤ (75/64) := ⟨h3, h4⟩
  have hM : (-27/64) ≤ σ - 1 ∧ σ - 1 ≤ (-13/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2809487/4194304) := rpow_mid 2 (by norm_num) rp67 rp68 h1 h2
  have hx2 : (844925/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (851843/1048576) := imul_nn (844925/1048576) (851843/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1657/2048) (3459/1048576) (by norm_num) hx2
  have hc2 : (3438860499/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (6925501757/10000000000) := cos_encl2 _ (1657/2048) (isub (3438860499/5000000000) (6925501757/10000000000) (imul_nn (6901592601/10000000000) (3450815077/5000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-23871603/10000000000) (23871603/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (5635729/7812500) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (7259306131/10000000000) := sin_encl2 _ (1657/2048) (iadd (5635729/7812500) (7259306131/10000000000) (imul_nn (3618249969/5000000000) (7236539313/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-11383409/5000000000) (11383409/5000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2278651417/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2319467921/5000000000) := imul_nn (2278651417/5000000000) (2319467921/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (597493821/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4862529327/10000000000) := imul_nn (597493821/1250000000) (4862529327/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (7278651417/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7319467921/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (597493821/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4862529327/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4444821/8388608) := rpow_mid 3 (by norm_num) rp69 rp70 h1 h2
  have hx3 : (1339049/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1349975/1048576) := imul_nn (1339049/1048576) (1349975/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1313/1024) (5463/1048576) (by norm_num) hx3
  have hc3 : (1397915269/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (361969901/1250000000) := cos_encl2 _ (1313/1024) (isub (1397915269/5000000000) (361969901/1250000000) (imul_nn (2845775561/10000000000) (569162837/2000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-49945023/10000000000) (49945023/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1914312433/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9601345217/10000000000) := sin_encl2 _ (1313/1024) (iadd (1914312433/2000000000) (9601345217/10000000000) (imul_nn (4793194319/5000000000) (1198314843/1250000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-14826473/10000000000) (14826473/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1456196511/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1534358423/10000000000) := imul_nn (1456196511/10000000000) (1534358423/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (4985307673/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5087406737/10000000000) := imul_nn (4985307673/10000000000) (5087406737/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (3202699869/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (3234658853/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (9765258241/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (155467751/156250000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3763779/8388608) := rpow_mid 4 (by norm_num) rp71 rp72 h1 h2
  have hx4 : (844925/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (851843/524288) := imul_nn (844925/524288) (851843/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1657/1024) (3459/524288) (by norm_num) hx4
  have hc4 : (-107880287/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-326071/8000000) := cos_encl2 _ (1657/1024) (isub (-107880287/2000000000) (-326071/8000000) (imul_py (-236750123/5000000000) (-473489939/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-65901189/10000000000) (65901189/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (1997088453/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9991907513/10000000000) := sin_encl2 _ (1657/1024) (iadd (1997088453/2000000000) (9991907513/10000000000) (imul_nn (624285387/625000000) (4994391793/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_nx (-3123927/10000000000) (3123927/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-48403449/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-35791419/2000000000) := imul_px (-48403449/2000000000) (-35791419/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (1096059293/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (448314329/1000000000) := imul_nn (1096059293/2500000000) (448314329/1000000000) hp4 hs4 (by norm_num)
  have hS4 : (157714821/100000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1599433717/1000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14149495413/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7216539677/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (413531/1048576) := rpow_mid 5 (by norm_num) rp73 rp74 h1 h2
  have hx5 : (980825/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (988839/524288) := imul_nn (980825/524288) (988839/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3847/2048) (4007/524288) (by norm_num) hx5
  have hc5 : (-3100767537/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-147749987/500000000) := cos_encl2 _ (3847/2048) (isub (-3100767537/10000000000) (-147749987/500000000) (imul_py (-189245491/625000000) (-3027839421/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-72839681/10000000000) (72839681/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9507144111/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2388426457/2500000000) := sin_encl2 _ (3847/2048) (iadd (9507144111/10000000000) (2388426457/2500000000) (imul_nn (1906057159/2000000000) (595660259/625000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-5785421/2500000000) (5785421/2500000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-152857721/1250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1136432967/10000000000) := imul_px (-152857721/1250000000) (-1136432967/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (1828127401/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (470966521/1250000000) := imul_nn (1828127401/5000000000) (470966521/1250000000) hp5 hs5 (by norm_num)
  have hS5 : (3637155083/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (14857904203/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (3561150043/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9100405761/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5954583/16777216) := rpow_mid 6 (by norm_num) rp75 rp76 h1 h2
  have hx6 : (2184077/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2201715/1048576) := imul_nn (2184077/1048576) (2201715/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4283/2048) (8819/1048576) (by norm_num) hx6
  have hc6 : (-630776549/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4900104269/10000000000) := cos_encl2 _ (4283/2048) (isub (-630776549/1250000000) (-4900104269/10000000000) (imul_py (-2486623139/5000000000) (-4973070383/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-36483057/5000000000) (36483057/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4316755603/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (1743494513/2000000000) := sin_encl2 _ (4283/2048) (iadd (4316755603/5000000000) (1743494513/2000000000) (imul_nn (1735067693/2000000000) (4337822653/5000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-41827259/10000000000) (41827259/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-895502881/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-845566697/5000000000) := imul_px (-895502881/5000000000) (-845566697/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (744903491/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (386751547/1250000000) := imul_nn (744903491/2500000000) (386751547/1250000000) hp6 hs6 (by norm_num)
  have hS6 : (1275761457/1000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (13166770809/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (20785364179/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (10647411949/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (170215/524288) := rpow_mid 7 (by norm_num) rp77 rp78 h1 h2
  have hx7 : (2372005/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2391643/1048576) := imul_nn (2372005/1048576) (2391643/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (1163/512) (9819/1048576) (by norm_num) hx7
  have hc7 : (-651901711/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-6375575873/10000000000) := cos_encl2 _ (1163/512) (isub (-651901711/1000000000) (-6375575873/10000000000) (imul_py (-6447437831/10000000000) (-402947197/625000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-71579279/10000000000) (71579279/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (7583277761/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (7704362169/10000000000) := sin_encl2 _ (1163/512) (iadd (7583277761/10000000000) (7704362169/10000000000) (imul_nn (1528730479/2000000000) (1528797507/2000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-30187317/5000000000) (30187317/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1058229921/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-2007900909/10000000000) := imul_px (-1058229921/5000000000) (-2007900909/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1194125097/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (500258639/2000000000) := imul_nn (1194125097/5000000000) (500258639/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (1330144341/1250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (111588699/100000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (23173614373/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (23796117093/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4881013/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5042213/16777216) := rpow_mid 8 (by norm_num) rp79 rp80 h1 h2
  have hx8 : (316847/131072) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (319441/131072) := imul_nn (316847/131072) (319441/131072) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4971/2048) (1297/131072) (by norm_num) hx8
  have hc8 : (-7620041503/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3745009169/5000000000) := cos_encl2 _ (4971/2048) (isub (-7620041503/10000000000) (-3745009169/5000000000) (imul_py (-1888803717/2500000000) (-7554844973/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-12965327/2000000000) (12965327/2000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (6476156639/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (6625999991/10000000000) := sin_encl2 _ (4971/2048) (iadd (6476156639/10000000000) (6625999991/10000000000) (imul_nn (818864743/1250000000) (3275619343/5000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-14952261/2000000000) (14952261/2000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-572530513/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2179078869/10000000000) := imul_px (-572530513/2500000000) (-2179078869/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (75364601/400000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1991373497/10000000000) := imul_nn (75364601/400000000) (1991373497/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (2087758169/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (8979791031/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (12528864699/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2578749059/1000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (142229/524288) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4710301/16777216) := rpow_mid 9 (by norm_num) rp81 rp82 h1 h2
  have hx9 : (1339049/524288) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1349975/524288) := imul_nn (1339049/524288) (1349975/524288) hT hL9 (by norm_num)
  have hd9 := dtrig _ (1313/512) (5463/524288) (by norm_num) hx9
  have hc9 : (-8437122027/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1664591937/2000000000) := cos_encl2 _ (1313/512) (isub (-8437122027/10000000000) (-1664591937/2000000000) (imul_py (-335210733/400000000) (-8379813387/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-28426851/5000000000) (28426851/5000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (5368672899/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (1385902827/2500000000) := sin_encl2 _ (1313/512) (iadd (5368672899/10000000000) (1385902827/2500000000) (imul_nn (5455994001/10000000000) (2728145103/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-43660551/5000000000) (43660551/5000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-296096387/1250000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1128927453/5000000000) := imul_px (-296096387/1250000000) (-1128927453/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (1456415133/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1556401127/10000000000) := imul_nn (1456415133/10000000000) (1556401127/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (299113079/500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (53775489/80000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (26514144531/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (27343891717/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2137665/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4431953/16777216) := rpow_mid 10 (by norm_num) rp83 rp84 h1 h2
  have hx10 : (2806679/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2829417/1048576) := imul_nn (2806679/1048576) (2829417/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (43/16) (11369/1048576) (by norm_num) hx10
  have hc10 : (-9034153567/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-4469253139/5000000000) := cos_encl2 _ (43/16) (isub (-9034153567/10000000000) (-4469253139/5000000000) (imul_py (-898659403/1000000000) (-1797213163/2000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-47559537/10000000000) (47559537/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (1072194401/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (4483906549/10000000000) := sin_encl2 _ (43/16) (iadd (1072194401/2500000000) (4483906549/10000000000) (imul_nn (2193106581/5000000000) (4386470991/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-48717779/5000000000) (48717779/5000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-477301407/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2277795317/10000000000) := imul_px (-477301407/2000000000) (-2277795317/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1092907163/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1184491103/10000000000) := imul_nn (1092907163/10000000000) (1184491103/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (719150909/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (555517601/1250000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (13803525847/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1426419141/500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2020053/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4194353/16777216) := rpow_mid 11 (by norm_num) rp85 rp86 h1 h2
  have hx11 : (2922961/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2946607/1048576) := imul_nn (2922961/1048576) (2946607/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (1433/512) (11823/1048576) (by norm_num) hx11
  have hc11 : (-9456186659/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-9379797247/10000000000) := cos_encl2 _ (1433/512) (isub (-9456186659/10000000000) (-9379797247/10000000000) (imul_py (-294321603/312500000) (-941769261/1000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-37895363/10000000000) (37895363/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (650902649/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (3467114847/10000000000) := sin_encl2 _ (1433/512) (iadd (650902649/2000000000) (3467114847/10000000000) (imul_nn (134428289/400000000) (3360920867/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-5309699/500000000) (5309699/500000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2364074283/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2258740373/10000000000) := imul_px (-2364074283/10000000000) (-2258740373/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (15674327/200000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (433394419/5000000000) := imul_nn (15674327/200000000) (433394419/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (615840131/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (437080087/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (7097692011/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (14697585829/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1918341/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1994291/8388608) := rpow_mid 12 (by norm_num) rp87 rp88 h1 h2
  have hx12 : (3029025/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (3053535/1048576) := imul_nn (3029025/1048576) (3053535/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (1485/512) (12255/1048576) (by norm_num) hx12
  have hc12 : (-4869216443/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9681934879/10000000000) := cos_encl2 _ (1485/512) (isub (-4869216443/5000000000) (-9681934879/10000000000) (imul_py (-9710515479/10000000000) (-4854926143/5000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-27917407/10000000000) (27917407/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (1137523831/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (2502189807/10000000000) := sin_encl2 _ (1485/512) (iadd (1137523831/5000000000) (2502189807/10000000000) (imul_nn (597134291/2500000000) (477740061/2000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-56744751/5000000000) (56744751/5000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2315195687/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2214104251/10000000000) := imul_px (-2315195687/10000000000) (-2214104251/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (520267153/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (297432817/5000000000) := imul_nn (520267153/10000000000) (297432817/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-43340617/400000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-3587977/1250000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (28911035197/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (7497509323/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3658607/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3808217/16777216) := rpow_mid 13 (by norm_num) rp90 rp91 h1 h2
  have hx13 : (1563167/524288) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1575905/524288) := imul_nn (1563167/524288) (1575905/524288) hT hL13 (by norm_num)
  have hd13 := dtrig _ (6131/2048) (6369/524288) (by norm_num) hx13
  have hc13 : (-990867393/1000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2468032951/2500000000) := cos_encl2 _ (6131/2048) (isub (-990867393/1000000000) (-2468032951/2500000000) (imul_py (-9890767767/10000000000) (-9890037967/10000000000) pt89.1 hd13.1 (by norm_num)) (imul_px (-17906163/10000000000) (17906163/10000000000) pt89.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (676875847/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (1594164641/10000000000) := sin_encl2 _ (6131/2048) (iadd (676875847/5000000000) (1594164641/10000000000) (imul_nn (736951893/5000000000) (1474012549/10000000000) pt89.2 hd13.1 (by norm_num)) (imul_nx (-30038023/2500000000) (30038023/2500000000) pt89.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-1124572173/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-538203873/2500000000) := imul_px (-1124572173/5000000000) (-538203873/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (18450787/625000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (180927661/5000000000) := imul_nn (18450787/625000000) (180927661/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-3332659771/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-545379827/2500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (29206247789/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (15175946307/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_nx (443121109/5000000000) (1405965841/10000000000) hM hS13 (by norm_num)
  have e2 := imul_nn (16976131527/5000000000) (17784312079/5000000000) hT hI13 (by norm_num)
  have e3 := icmul (-14619438249/5000000000) (-6996650349/2500000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (2799814387/5000000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (8987988603/10000000000) := iadd (2799814387/5000000000) (8987988603/10000000000) (iadd (4354813159/1250000000) (36974589999/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-390546067/1000000000) (-507203239/2000000000) hT hS13 (by norm_num)
  have f2 := imul_py (-12804704697/10000000000) (-2966259541/2500000000) hM hI13 (by norm_num)
  have f3 := icmul (239860231/625000000) (2352059593/5000000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (813864577/2500000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (3215462403/5000000000) := isub (813864577/2500000000) (3215462403/5000000000) (isub (3979788747/5000000000) (5134344251/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (2799814387/5000000000)^2 ≤ PRe 13 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (813864577/2500000000)^2 ≤ PIm 13 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 13 σ t (37/64) (19/32) (75/64) (3808217/16777216) (2799814387/5000000000) (813864577/2500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx5 (σ t : ℝ) (h1 : (37/64) ≤ σ) (h2 : σ ≤ (19/32)) (h3 : (75/64) ≤ t) (h4 : t ≤ (189/160)) : ZC σ t := by
  refine ⟨14, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (75/64) ≤ t ∧ t ≤ (189/160) := ⟨h3, h4⟩
  have hM : (-27/64) ≤ σ - 1 ∧ σ - 1 ≤ (-13/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2809487/4194304) := rpow_mid 2 (by norm_num) rp67 rp68 h1 h2
  have hx2 : (425763/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (429277/524288) := imul_nn (425763/524288) (429277/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (835/1024) (1757/524288) (by norm_num) hx2
  have hc2 : (6831120359/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1375990771/2000000000) := cos_encl2 _ (835/1024) (isub (6831120359/10000000000) (1375990771/2000000000) (imul_nn (3427758929/5000000000) (1713889089/2500000000) pt51.1 hd2.1 (by norm_num)) (imul_px (-24397499/10000000000) (24397499/10000000000) pt51.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (7257187103/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (292127073/400000000) := sin_encl2 _ (835/1024) (iadd (7257187103/10000000000) (292127073/400000000) (imul_nn (7280161523/10000000000) (1456040481/2000000000) pt51.2 hd2.1 (by norm_num)) (imul_px (-1148721/500000000) (1148721/500000000) pt51.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1131606101/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4608426313/10000000000) := imul_nn (1131606101/2500000000) (4608426313/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (2404371983/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (978383081/2000000000) := imul_nn (2404371983/5000000000) (978383081/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (3631606101/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14608426313/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2404371983/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (978383081/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4444821/8388608) := rpow_mid 3 (by norm_num) rp69 rp70 h1 h2
  have hx3 : (1349753/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1360775/1048576) := imul_nn (1349753/1048576) (1360775/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2647/2048) (5511/1048576) (by norm_num) hx3
  have hc3 : (1348397259/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (279790161/1000000000) := cos_encl2 _ (2647/2048) (isub (1348397259/5000000000) (279790161/1000000000) (imul_nn (2747329091/10000000000) (2747367037/10000000000) pt52.1 hd3.1 (by norm_num)) (imul_px (-50534573/10000000000) (50534573/10000000000) pt52.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9600622839/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2407408577/2500000000) := sin_encl2 _ (2647/2048) (iadd (9600622839/10000000000) (2407408577/2500000000) (imul_nn (4807531087/5000000000) (9615194973/10000000000) pt52.2 hd3.1 (by norm_num)) (imul_px (-2887867/2000000000) (2887867/2000000000) pt52.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1404614019/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1482507209/10000000000) := imul_nn (1404614019/10000000000) (1482507209/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (5000443803/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5102396107/10000000000) := imul_nn (5000443803/10000000000) (5102396107/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (15931038423/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8045466761/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (9809187769/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1249288939/1250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3763779/8388608) := rpow_mid 4 (by norm_num) rp71 rp72 h1 h2
  have hx4 : (1703053/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1717107/1048576) := imul_nn (1703053/1048576) (1717107/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (835/512) (7027/1048576) (by norm_num) hx4
  have hc4 : (-667163263/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-533362081/10000000000) := cos_encl2 _ (835/512) (isub (-667163263/10000000000) (-533362081/10000000000) (imul_py (-150067353/2500000000) (-150063983/2500000000) pt53.1 hd4.1 (by norm_num)) (imul_px (-66893851/10000000000) (66893851/10000000000) pt53.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9977720741/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4992995131/5000000000) := sin_encl2 _ (835/512) (iadd (9977720741/10000000000) (4992995131/5000000000) (imul_nn (9981743429/10000000000) (4990983787/5000000000) pt53.2 hd4.1 (by norm_num)) (imul_nx (-125709/312500000) (125709/312500000) pt53.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-74835273/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-117089749/5000000000) := imul_px (-74835273/2500000000) (-117089749/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (4380846937/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2240244177/5000000000) := imul_nn (4380846937/10000000000) (2240244177/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (15631697331/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1982094253/1250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (7095017353/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7237399933/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (413531/1048576) := rpow_mid 5 (by norm_num) rp73 rp74 h1 h2
  have hx5 : (1977573/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1993499/1048576) := imul_nn (1977573/1048576) (1993499/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1939/1024) (7963/1048576) (by norm_num) hx5
  have hc5 : (-648771349/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-3099725679/10000000000) := cos_encl2 _ (1939/1024) (isub (-648771349/2000000000) (-3099725679/10000000000) (imul_py (-3171836943/10000000000) (-3171745481/10000000000) pt54.1 hd5.1 (by norm_num)) (imul_px (-36009901/5000000000) (36009901/5000000000) pt54.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (472964023/500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (380309139/400000000) := sin_encl2 _ (1939/1024) (iadd (472964023/500000000) (380309139/400000000) (imul_nn (1896673547/2000000000) (23709103/25000000) pt54.2 hd5.1 (by norm_num)) (imul_nx (-963491/400000000) (963491/400000000) pt54.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-1249309/9765625) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1192091627/10000000000) := imul_px (-1249309/9765625) (-1192091627/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (909461853/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (37495999/100000000) := imul_nn (909461853/2500000000) (37495999/100000000) hp5 hs5 (by norm_num)
  have hS5 : (2870480983/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (14664662397/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (8913941059/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9112199883/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5954583/16777216) := rpow_mid 6 (by norm_num) rp75 rp76 h1 h2
  have hx6 : (34395/16384) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (34677/16384) := imul_nn (34395/16384) (34677/16384) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4317/2048) (141/16384) (by norm_num) hx6
  have hc6 : (-2595262519/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-5042452691/10000000000) := cos_encl2 _ (4317/2048) (isub (-2595262519/5000000000) (-5042452691/10000000000) (imul_py (-2558291801/5000000000) (-5116394127/10000000000) pt55.1 hd6.1 (by norm_num)) (imul_px (-18485359/2500000000) (18485359/2500000000) pt55.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (8547538643/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (8635923011/10000000000) := sin_encl2 _ (4317/2048) (iadd (8547538643/10000000000) (8635923011/10000000000) (imul_nn (4295785871/5000000000) (1073986239/1250000000) pt55.2 hd6.1 (by norm_num)) (imul_nx (-44033099/10000000000) (44033099/10000000000) pt55.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1842225323/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-870130477/5000000000) := imul_px (-1842225323/10000000000) (-870130477/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (737485737/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3065068743/10000000000) := imul_nn (737485737/2500000000) (3065068743/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1563772449/1250000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (12924401443/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (10388912533/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (21289468509/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (170215/524288) := rpow_mid 7 (by norm_num) rp77 rp78 h1 h2
  have hx7 : (1195567/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1205201/524288) := imul_nn (1195567/524288) (1205201/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4689/2048) (4817/524288) (by norm_num) hx7
  have hc7 : (-6653626573/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1303010113/2000000000) := cos_encl2 _ (4689/2048) (isub (-6653626573/10000000000) (-1303010113/2000000000) (imul_py (-263379101/400000000) (-6584199613/10000000000) pt56.1 hd7.1 (by norm_num)) (imul_px (-8643631/1250000000) (8643631/1250000000) pt56.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (3732725269/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1896690147/2500000000) := sin_encl2 _ (4689/2048) (iadd (3732725269/5000000000) (1896690147/2500000000) (imul_nn (1881486683/2500000000) (3763132197/5000000000) pt56.2 hd7.1 (by norm_num)) (imul_nx (-30248097/5000000000) (30248097/5000000000) pt56.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1080081031/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-2051826567/10000000000) := imul_px (-1080081031/5000000000) (-2051826567/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (73473191/312500000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2463112743/10000000000) := imul_nn (73473191/312500000) (2463112743/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1035001753/1000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2718143719/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (11564483589/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (5938145313/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4881013/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5042213/16777216) := rpow_mid 8 (by norm_num) rp79 rp80 h1 h2
  have hx8 : (2555217/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2576047/1048576) := imul_nn (2555217/1048576) (2576047/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (5011/2048) (10415/1048576) (by norm_num) hx8
  have hc8 : (-309812477/400000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3808874193/5000000000) := cos_encl2 _ (5011/2048) (isub (-309812477/400000000) (-3808874193/5000000000) (imul_py (-120026869/156250000) (-1536268139/2000000000) pt57.1 hd8.1 (by norm_num)) (imul_px (-63592309/10000000000) (63592309/10000000000) pt57.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (6325821131/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (3239367293/5000000000) := sin_encl2 _ (5011/2048) (iadd (6325821131/10000000000) (3239367293/5000000000) (imul_nn (128042399/200000000) (6402435767/10000000000) pt57.2 hd8.1 (by norm_num)) (imul_nx (-76298819/10000000000) (76298819/10000000000) pt57.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2327770739/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1108119753/5000000000) := imul_px (-2327770739/10000000000) (-1108119753/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (920188879/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1947114453/10000000000) := imul_nn (920188879/5000000000) (1947114453/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (8022246791/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (865633537/1000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (3121168117/1250000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (5139939141/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (142229/524288) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4710301/16777216) := rpow_mid 9 (by norm_num) rp81 rp82 h1 h2
  have hx9 : (1349753/524288) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1360775/524288) := imul_nn (1349753/524288) (1360775/524288) hT hL9 (by norm_num)
  have hd9 := dtrig _ (2647/1024) (5511/524288) (by norm_num) hx9
  have hc9 : (-4272964841/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1686878203/2000000000) := cos_encl2 _ (2647/1024) (isub (-4272964841/5000000000) (-1686878203/2000000000) (imul_py (-4245197437/5000000000) (-8489925823/10000000000) pt58.1 hd9.1 (by norm_num)) (imul_px (-6941851/1250000000) (6941851/1250000000) pt58.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (1038751229/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (5372539867/10000000000) := sin_encl2 _ (2647/1024) (iadd (1038751229/2000000000) (5372539867/10000000000) (imul_nn (1320750517/2500000000) (660411743/1250000000) pt58.2 hd9.1 (by norm_num)) (imul_nx (-89245923/10000000000) (89245923/10000000000) pt58.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-1199659739/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2288084029/10000000000) := imul_px (-1199659739/5000000000) (-2288084029/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (704481833/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (60334873/400000000) := imul_nn (704481833/5000000000) (60334873/400000000) hp9 hs9 (by norm_num)
  have hS9 : (5622927313/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (6368251341/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (13189154301/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (2720806753/1000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2137665/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4431953/16777216) := rpow_mid 10 (by norm_num) rp83 rp84 h1 h2
  have hx10 : (707275/262144) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (713013/262144) := imul_nn (707275/262144) (713013/262144) hT hL10 (by norm_num)
  have hd10 := dtrig _ (1387/512) (2869/262144) (by norm_num) hx10
  have hc10 : (-72997093/80000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-9032326529/10000000000) := cos_encl2 _ (1387/512) (isub (-72997093/80000000) (-9032326529/10000000000) (imul_py (-9078753439/10000000000) (-1815641943/2000000000) pt59.1 hd10.1 (by norm_num)) (imul_px (-22941593/5000000000) (22941593/5000000000) pt59.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (4092789889/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2145881691/5000000000) := sin_encl2 _ (1387/512) (iadd (4092789889/10000000000) (2145881691/5000000000) (imul_nn (2096075547/5000000000) (4192402177/10000000000) pt59.2 hd10.1 (by norm_num)) (imul_nx (-19872241/2000000000) (19872241/2000000000) pt59.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2410409491/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2301703487/10000000000) := imul_px (-2410409491/10000000000) (-2301703487/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1042963707/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1133733607/10000000000) := imul_nn (1042963707/10000000000) (1133733607/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (1606258911/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2033273927/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (27421272309/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (28341801137/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2020053/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4194353/16777216) := rpow_mid 11 (by norm_num) rp85 rp86 h1 h2
  have hx11 : (2946533/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2970139/1048576) := imul_nn (2946533/1048576) (2970139/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (2889/1024) (11803/1048576) (by norm_num) hx11
  have hc11 : (-9526839483/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-118191959/125000000) := cos_encl2 _ (2889/1024) (isub (-9526839483/10000000000) (-118191959/125000000) (imul_py (-2372849687/2500000000) (-1898159491/2000000000) pt60.1 hd11.1 (by norm_num)) (imul_px (-7088147/2000000000) (7088147/2000000000) pt60.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (380188817/1250000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (325538451/1000000000) := sin_encl2 _ (2889/1024) (iadd (380188817/1250000000) (325538451/1000000000) (imul_nn (314834779/1000000000) (393568407/1250000000) pt60.2 hd11.1 (by norm_num)) (imul_nx (-53418627/5000000000) (53418627/5000000000) pt60.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-74429303/312500000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2276935781/10000000000) := imul_px (-74429303/312500000) (-2276935781/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (732423363/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (203463909/2500000000) := imul_nn (732423363/10000000000) (203463909/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (415390063/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1789612073/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3519211959/1250000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (29155656773/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1918341/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1994291/8388608) := rpow_mid 12 (by norm_num) rp87 rp88 h1 h2
  have hx12 : (3053453/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (3078259/1048576) := imul_nn (3053453/1048576) (3078259/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (1497/512) (12403/1048576) (by norm_num) hx12
  have hc12 : (-1223672947/1250000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4868795259/5000000000) := cos_encl2 _ (1497/512) (isub (-1223672947/1250000000) (-4868795259/5000000000) (imul_py (-4881914283/5000000000) (-1220393191/1250000000) pt61.1 hd12.1 (by norm_num)) (imul_px (-2555501/1000000000) (2555501/1000000000) pt61.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (2044833059/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1137982789/5000000000) := sin_encl2 _ (1497/512) (iadd (2044833059/10000000000) (1137982789/5000000000) (imul_nn (2160323749/10000000000) (270059361/1250000000) pt61.2 hd12.1 (by norm_num)) (imul_nx (-11549069/1000000000) (11549069/1000000000) pt61.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2327308603/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2226831809/10000000000) := imul_px (-2327308603/10000000000) (-2226831809/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (467620741/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (108216707/2000000000) := imul_nn (467620741/10000000000) (108216707/2000000000) hp12 hs12 (by norm_num)
  have hS12 : (-1496528477/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-54652467/1250000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (28621316413/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (7424185077/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3658607/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3808217/16777216) := rpow_mid 13 (by norm_num) rp90 rp91 h1 h2
  have hx13 : (3151809/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3177535/1048576) := imul_nn (3151809/1048576) (3177535/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (6181/2048) (12863/1048576) (by norm_num) hx13
  have hc13 : (-2484729473/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9907942017/10000000000) := cos_encl2 _ (6181/2048) (isub (-2484729473/2500000000) (-9907942017/10000000000) (imul_py (-4961901647/5000000000) (-1984611323/2000000000) pt62.1 hd13.1 (by norm_num)) (imul_px (-7557299/5000000000) (7557299/5000000000) pt62.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (277573581/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (67692993/500000000) := sin_encl2 _ (6181/2048) (iadd (277573581/2500000000) (67692993/500000000) (imul_nn (616015369/5000000000) (616061723/5000000000) pt62.2 hd13.1 (by norm_num)) (imul_nx (-60868207/5000000000) (60868207/5000000000) pt62.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-451201869/2000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-135039039/625000000) := imul_px (-451201869/2000000000) (-135039039/625000000) hp13 hc13 (by norm_num)
  have hi13 : (4842437/200000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (307309159/10000000000) := imul_nn (4842437/200000000) (307309159/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1876268911/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-64946109/250000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (28863438263/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (30004049467/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (437639/2097152) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3648505/16777216) := rpow_mid 14 (by norm_num) rp93 rp94 h1 h2
  have hx14 : (3242799/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3268817/1048576) := imul_nn (3242799/1048576) (3268817/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (6359/2048) (13009/1048576) (by norm_num) hx14
  have hc14 : (-999783971/1000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1997597639/2000000000) := cos_encl2 _ (6359/2048) (isub (-999783971/1000000000) (-1997597639/2000000000) (imul_py (-9993298489/10000000000) (-1249066177/1250000000) pt92.1 hd14.1 (by norm_num)) (imul_px (-4541221/10000000000) (4541221/10000000000) pt92.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (121015769/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (490020411/10000000000) := sin_encl2 _ (6359/2048) (iadd (121015769/5000000000) (490020411/10000000000) (imul_nn (366011889/10000000000) (18302003/500000000) pt92.2 hd14.1 (by norm_num)) (imul_nx (-123980351/10000000000) (123980351/10000000000) pt92.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-543552163/2500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-521079679/2500000000) := imul_px (-543552163/2500000000) (-521079679/2500000000) hp14 hc14 (by norm_num)
  have hi14 : (10101551/2000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (106563683/10000000000) := imul_nn (10101551/2000000000) (106563683/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-2963373237/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-1170540769/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (14456973009/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (602212263/200000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_nx (1902128749/10000000000) (2500346169/10000000000) hM hS14 (by norm_num)
  have e2 := imul_nn (33883530489/10000000000) (4446020223/1250000000) hT hI14 (by norm_num)
  have e3 := icmul (-3804865141/1250000000) (-3647557753/1250000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (534673811/1000000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (8888045929/10000000000) := iadd (534673811/1000000000) (8888045929/10000000000) (iadd (17892829619/5000000000) (38068507953/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-7000969273/10000000000) (-2743454927/5000000000) hT hS14 (by norm_num)
  have f2 := imul_py (-12702914923/10000000000) (-11746290569/10000000000) hM hI14 (by norm_num)
  have f3 := icmul (70710857/1000000000) (745945781/5000000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (1626714867/5000000000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (6508896499/10000000000) := isub (1626714867/5000000000) (6508896499/10000000000) (isub (296582581/625000000) (7216005069/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (534673811/1000000000)^2 ≤ PRe 14 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1626714867/5000000000)^2 ≤ PIm 14 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 14 σ t (37/64) (19/32) (189/160) (3648505/16777216) (534673811/1000000000) (1626714867/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

theorem cover (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (19/32)) (h3 : (93/80) ≤ t) (h4 : t ≤ (189/160)) : ZC σ t := by
  rcases le_total σ (37/64) with g1 | g1
  · 
    rcases le_total t (75/64) with g2 | g2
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
    rcases le_total t (75/64) with g5 | g5
    · 
      exact bx4 σ t g1 h2 h3 g5
    · 
      exact bx5 σ t g1 h2 g5 h4

theorem zeta_ne_zero_rect (s : ℂ) : (9/16) ≤ s.re → s.re ≤ (19/32) → (93/80) ≤ |s.im| → |s.im| ≤ (189/160) → riemannZeta s ≠ 0 := by
  intro h1 h2 h0 h3
  exact zeta_of_ZC s (by linarith) (by linarith) (cover s.re |s.im| h1 h2 h0 h3)

end RB_T120_c89
end EM

#print axioms EM.RB_T120_c89.zeta_ne_zero_rect
