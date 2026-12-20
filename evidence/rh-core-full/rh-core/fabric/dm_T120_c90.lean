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

namespace RB_T120_c90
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

theorem pt0 : ((3402814777/5000000000) ≤ Real.cos (421/512) ∧ Real.cos (421/512) ≤ (1361125911/2000000000)) ∧ ((7326896093/10000000000) ≤ Real.sin (421/512) ∧ Real.sin (421/512) ≤ (3663448047/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (2824741/4194304) ≤ (((2:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (73/128) 73 128 (2824741/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (11360321/16777216) :=
  rpow_hi 2 (by norm_num) (9/16) 72 128 (11360321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((165539439/625000000) ≤ Real.cos (667/512) ∧ Real.cos (667/512) ≤ (105945241/400000000)) ∧ ((2410715061/2500000000) ≤ Real.sin (667/512) ∧ Real.sin (667/512) ≤ (1928572049/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (8966265/16777216) ≤ (((3:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (73/128) 73 128 (8966265/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4521779/8388608) :=
  rpow_hi 3 (by norm_num) (9/16) 72 128 (4521779/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((-18295291/250000000) ≤ Real.cos (3367/2048) ∧ Real.cos (3367/2048) ≤ (-731811639/10000000000)) ∧ ((4986593319/5000000000) ≤ Real.sin (3367/2048) ∧ Real.sin (3367/2048) ≤ (9973186639/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (7609523/16777216) ≤ (((4:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (73/128) 73 128 (7609523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3846195/8388608) :=
  rpow_hi 4 (by norm_num) (9/16) 72 128 (3846195/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-207188707/625000000) ≤ Real.cos (3909/2048) ∧ Real.cos (3909/2048) ≤ (-3315019311/10000000000)) ∧ ((9434545403/10000000000) ≤ Real.sin (3909/2048) ∧ Real.sin (3909/2048) ≤ (2358636351/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (3350105/8388608) ≤ (((5:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (73/128) 73 128 (3350105/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6784993/16777216) :=
  rpow_hi 5 (by norm_num) (9/16) 72 128 (6784993/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((-1315665837/2500000000) ≤ Real.cos (17/8) ∧ Real.cos (17/8) ≤ (-5262663347/10000000000)) ∧ ((4251598949/5000000000) ≤ Real.sin (17/8) ∧ Real.sin (17/8) ≤ (8503197899/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (3019259/8388608) ≤ (((6:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (73/128) 73 128 (3019259/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6123645/16777216) :=
  rpow_hi 6 (by norm_num) (9/16) 72 128 (6123645/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-6719368137/10000000000) ≤ Real.cos (2363/1024) ∧ Real.cos (2363/1024) ≤ (-839921017/1250000000)) ∧ ((462880299/625000000) ≤ Real.sin (2363/1024) ∧ Real.sin (2363/1024) ≤ (1481216957/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (5530313/16777216) ≤ (((7:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (73/128) 73 128 (5530313/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (5615035/16777216) :=
  rpow_hi 7 (by norm_num) (9/16) 72 128 (5615035/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-1561058823/2000000000) ≤ Real.cos (5051/2048) ∧ Real.cos (5051/2048) ≤ (-3902647057/5000000000)) ∧ ((625119059/1000000000) ≤ Real.sin (5051/2048) ∧ Real.sin (5051/2048) ≤ (6251190591/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (5124791/16777216) ≤ (((8:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (73/128) 73 128 (5124791/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1302183/4194304) :=
  rpow_hi 8 (by norm_num) (9/16) 72 128 (1302183/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((-2149860973/2500000000) ≤ Real.cos (5337/2048) ∧ Real.cos (5337/2048) ≤ (-8599443891/10000000000)) ∧ ((5103877423/10000000000) ≤ Real.sin (5337/2048) ∧ Real.sin (5337/2048) ≤ (318992339/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (2395925/8388608) ≤ (((9:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (73/128) 73 128 (2395925/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4874821/16777216) :=
  rpow_hi 9 (by norm_num) (9/16) 72 128 (4874821/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((-4584336363/5000000000) ≤ Real.cos (5593/2048) ∧ Real.cos (5593/2048) ≤ (-366746909/400000000)) ∧ ((3991921899/10000000000) ≤ Real.sin (5593/2048) ∧ Real.sin (5593/2048) ≤ (39919219/100000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (4512395/16777216) ≤ (((10:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (73/128) 73 128 (4512395/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1148577/4194304) :=
  rpow_hi 10 (by norm_num) (9/16) 72 128 (1148577/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-191194361/200000000) ≤ Real.cos (91/32) ∧ Real.cos (91/32) ≤ (-9559718049/10000000000)) ∧ ((366823161/1250000000) ≤ Real.sin (91/32) ∧ Real.sin (91/32) ≤ (2934585289/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (8347/32768) ≤ (((11:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (73/128) 73 128 (8347/32768) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4354485/16777216) :=
  rpow_hi 11 (by norm_num) (9/16) 72 128 (4354485/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-2452708599/2500000000) ≤ Real.cos (6035/2048) ∧ Real.cos (6035/2048) ≤ (-1962166879/2000000000)) ∧ ((967926709/5000000000) ≤ Real.sin (6035/2048) ∧ Real.sin (6035/2048) ≤ (1935853419/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (4066765/16777216) ≤ (((12:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (73/128) 73 128 (4066765/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4146491/16777216) :=
  rpow_hi 12 (by norm_num) (9/16) 72 128 (4146491/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-9950439727/10000000000) ≤ Real.cos (3115/1024) ∧ Real.cos (3115/1024) ≤ (-4975219863/5000000000)) ∧ ((994358707/10000000000) ≤ Real.sin (3115/1024) ∧ Real.sin (3115/1024) ≤ (248589677/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (3885293/16777216) ≤ (((13:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (73/128) 73 128 (3885293/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (990985/4194304) :=
  rpow_hi 13 (by norm_num) (9/16) 72 128 (990985/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((-4999657203/5000000000) ≤ Real.cos (3205/1024) ∧ Real.cos (3205/1024) ≤ (-1999862881/2000000000)) ∧ ((58547867/5000000000) ≤ Real.sin (3205/1024) ∧ Real.sin (3205/1024) ≤ (23419147/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (465563/2097152) ≤ (((14:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (73/128) 73 128 (465563/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3802097/16777216) :=
  rpow_hi 14 (by norm_num) (9/16) 72 128 (3802097/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp39 : (11237943/16777216) ≤ (((2:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (37/64) 74 128 (11237943/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp40 : (((2:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (11298969/16777216) :=
  rpow_hi 2 (by norm_num) (73/128) 73 128 (11298969/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (8889637/16777216) ≤ (((3:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (37/64) 74 128 (8889637/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp42 : (((3:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (4483135/8388608) :=
  rpow_hi 3 (by norm_num) (73/128) 73 128 (4483135/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp43 : (7527553/16777216) ≤ (((4:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (37/64) 74 128 (7527553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((4:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (951191/2097152) :=
  rpow_hi 4 (by norm_num) (73/128) 73 128 (951191/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp45 : (6616491/16777216) ≤ (((5:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (37/64) 74 128 (6616491/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp46 : (((5:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (6700215/16777216) :=
  rpow_hi 5 (by norm_num) (73/128) 73 128 (6700215/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (2977289/8388608) ≤ (((6:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (37/64) 74 128 (2977289/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp48 : (((6:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (6038523/16777216) :=
  rpow_hi 6 (by norm_num) (73/128) 73 128 (6038523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp49 : (5446875/16777216) ≤ (((7:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (37/64) 74 128 (5446875/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((7:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (2765159/8388608) :=
  rpow_hi 7 (by norm_num) (73/128) 73 128 (2765159/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp51 : (157569/524288) ≤ (((8:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (37/64) 74 128 (157569/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp52 : (((8:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (1281199/4194304) :=
  rpow_hi 8 (by norm_num) (73/128) 73 128 (1281199/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (588787/2097152) ≤ (((9:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (37/64) 74 128 (588787/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp54 : (((9:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (4791855/16777216) :=
  rpow_hi 9 (by norm_num) (73/128) 73 128 (4791855/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp55 : (1107987/4194304) ≤ (((10:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (37/64) 74 128 (1107987/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((10:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (282025/1048576) :=
  rpow_hi 10 (by norm_num) (73/128) 73 128 (282025/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp57 : (1048587/4194304) ≤ (((11:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (37/64) 74 128 (1048587/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp58 : (((11:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (4273669/16777216) :=
  rpow_hi 11 (by norm_num) (73/128) 73 128 (4273669/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt59 : ((6758984141/10000000000) ≤ Real.cos (1697/2048) ∧ Real.cos (1697/2048) ≤ (3379492071/5000000000)) ∧ ((736994799/1000000000) ≤ Real.sin (1697/2048) ∧ Real.sin (1697/2048) ≤ (7369947991/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt60 : ((2549616531/10000000000) ≤ Real.cos (2689/2048) ∧ Real.cos (2689/2048) ≤ (637404133/2500000000)) ∧ ((9669511649/10000000000) ≤ Real.sin (2689/2048) ∧ Real.sin (2689/2048) ≤ (193390233/200000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt61 : ((-215806669/2500000000) ≤ Real.cos (1697/1024) ∧ Real.cos (1697/1024) ≤ (-34529067/400000000)) ∧ ((9962672317/10000000000) ≤ Real.sin (1697/1024) ∧ Real.sin (1697/1024) ≤ (4981336159/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt62 : ((-3457442157/10000000000) ≤ Real.cos (985/512) ∧ Real.cos (985/512) ≤ (-864360539/2500000000)) ∧ ((4691644001/5000000000) ≤ Real.sin (985/512) ∧ Real.sin (985/512) ≤ (9383288003/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt63 : ((-216123921/400000000) ≤ Real.cos (2193/1024) ∧ Real.cos (2193/1024) ≤ (-675387253/1250000000)) ∧ ((525916357/625000000) ≤ Real.sin (2193/1024) ∧ Real.sin (2193/1024) ≤ (8414661713/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt64 : ((-3427810607/5000000000) ≤ Real.cos (1191/512) ∧ Real.cos (1191/512) ≤ (-6855621213/10000000000)) ∧ ((7280141329/10000000000) ≤ Real.sin (1191/512) ∧ Real.sin (1191/512) ≤ (728014133/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt65 : ((-1584582591/2000000000) ≤ Real.cos (2545/1024) ∧ Real.cos (2545/1024) ≤ (-3961456477/5000000000)) ∧ ((3050715093/5000000000) ≤ Real.sin (2545/1024) ∧ Real.sin (2545/1024) ≤ (6101430187/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt66 : ((-2175574411/2500000000) ≤ Real.cos (5379/2048) ∧ Real.cos (5379/2048) ≤ (-8702297643/10000000000)) ∧ ((4926460769/10000000000) ≤ Real.sin (5379/2048) ∧ Real.sin (5379/2048) ≤ (492646077/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt67 : ((-9252314127/10000000000) ≤ Real.cos (5637/2048) ∧ Real.cos (5637/2048) ≤ (-4626157063/5000000000)) ∧ ((237127037/625000000) ≤ Real.sin (5637/2048) ∧ Real.sin (5637/2048) ≤ (3794032593/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt68 : ((-9623214737/10000000000) ≤ Real.cos (2935/1024) ∧ Real.cos (2935/1024) ≤ (-601450921/625000000)) ∧ ((2719142903/10000000000) ≤ Real.sin (2935/1024) ∧ Real.sin (2935/1024) ≤ (339892863/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt69 : ((-1231688413/1250000000) ≤ Real.cos (6083/2048) ∧ Real.cos (6083/2048) ≤ (-9853507303/10000000000)) ∧ ((426350341/2500000000) ≤ Real.sin (6083/2048) ∧ Real.sin (6083/2048) ≤ (341080273/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt70 : ((-9971380373/10000000000) ≤ Real.cos (6279/2048) ∧ Real.cos (6279/2048) ≤ (-2492845093/2500000000)) ∧ ((756024783/10000000000) ≤ Real.sin (6279/2048) ∧ Real.sin (6279/2048) ≤ (47251549/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt71 : ((-399967721/400000000) ≤ Real.cos (1615/512) ∧ Real.cos (1615/512) ≤ (-156237391/156250000)) ∧ ((-127038797/10000000000) ≤ Real.sin (1615/512) ∧ Real.sin (1615/512) ≤ (-31759699/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt72 : ((-9954696433/10000000000) ≤ Real.cos (6629/2048) ∧ Real.cos (6629/2048) ≤ (-622168527/625000000)) ∧ ((-9507991/100000000) ≤ Real.sin (6629/2048) ∧ Real.sin (6629/2048) ≤ (-950799099/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp73 : (27975/131072) ≤ (((15:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (73/128) 73 128 (27975/131072) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((15:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1828685/8388608) :=
  rpow_hi 15 (by norm_num) (9/16) 72 128 (1828685/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt75 : ((-1970361323/2000000000) ≤ Real.cos (6787/2048) ∧ Real.cos (6787/2048) ≤ (-4925903307/5000000000)) ∧ ((-857599327/5000000000) ≤ Real.sin (6787/2048) ∧ Real.sin (6787/2048) ≤ (-1715198653/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp76 : (3451397/16777216) ≤ (((16:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (73/128) 73 128 (3451397/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (((16:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1763489/8388608) :=
  rpow_hi 16 (by norm_num) (9/16) 72 128 (1763489/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt78 : ((-4850533659/5000000000) ≤ Real.cos (867/256) ∧ Real.cos (867/256) ≤ (-9701067317/10000000000)) ∧ ((-2426786537/10000000000) ≤ Real.sin (867/256) ∧ Real.sin (867/256) ≤ (-303348317/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp79 : (416763/2097152) ≤ (((17:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (73/128) 73 128 (416763/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (((17:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3408731/16777216) :=
  rpow_hi 17 (by norm_num) (9/16) 72 128 (3408731/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt81 : ((-4756322571/5000000000) ≤ Real.cos (1769/512) ∧ Real.cos (1769/512) ≤ (-9512645141/10000000000)) ∧ ((-1541880541/5000000000) ≤ Real.sin (1769/512) ∧ Real.sin (1769/512) ≤ (-3083761081/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp82 : (3227171/16777216) ≤ (((18:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 18 (by norm_num) (73/128) 73 128 (3227171/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (((18:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1650439/8388608) :=
  rpow_hi 18 (by norm_num) (9/16) 72 128 (1650439/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt84 : ((-9294272787/10000000000) ≤ Real.cos (901/256) ∧ Real.cos (901/256) ≤ (-4647136393/5000000000)) ∧ ((-3690053301/10000000000) ≤ Real.sin (901/256) ∧ Real.sin (901/256) ≤ (-36900533/100000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp85 : (3129179/16777216) ≤ (((19:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 19 (by norm_num) (73/128) 73 128 (3129179/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (((19:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (200125/1048576) :=
  rpow_hi 19 (by norm_num) (9/16) 72 128 (200125/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt87 : ((-9049806733/10000000000) ≤ Real.cos (3667/1024) ∧ Real.cos (3667/1024) ≤ (-2262451683/2500000000)) ∧ ((-2127263389/5000000000) ≤ Real.sin (3667/1024) ∧ Real.sin (3667/1024) ≤ (-4254526777/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp88 : (1519483/8388608) ≤ (((20:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 20 (by norm_num) (73/128) 73 128 (1519483/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (((20:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3110935/16777216) :=
  rpow_hi 20 (by norm_num) (9/16) 72 128 (3110935/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt90 : ((-4393730829/5000000000) ≤ Real.cos (7453/2048) ∧ Real.cos (7453/2048) ≤ (-8787461657/10000000000)) ∧ ((-4772894051/10000000000) ≤ Real.sin (7453/2048) ∧ Real.sin (7453/2048) ≤ (-95457881/200000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp91 : (2955571/16777216) ≤ (((21:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 21 (by norm_num) (73/128) 73 128 (2955571/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (((21:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1513359/8388608) :=
  rpow_hi 21 (by norm_num) (9/16) 72 128 (1513359/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt93 : ((-4254154879/5000000000) ≤ Real.cos (7567/2048) ∧ Real.cos (7567/2048) ≤ (-8508309757/10000000000)) ∧ ((-1050878967/2000000000) ≤ Real.sin (7567/2048) ∧ Real.sin (7567/2048) ≤ (-2627197417/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp94 : (719547/4194304) ≤ (((22:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 22 (by norm_num) (73/128) 73 128 (719547/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (((22:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (2948543/16777216) :=
  rpow_hi 22 (by norm_num) (9/16) 72 128 (2948543/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt96 : ((-8216741223/10000000000) ≤ Real.cos (1919/512) ∧ Real.cos (1919/512) ≤ (-4108370611/5000000000)) ∧ ((-5699575747/10000000000) ≤ Real.sin (1919/512) ∧ Real.sin (1919/512) ≤ (-2849787873/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp97 : (2806139/16777216) ≤ (((23:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 23 (by norm_num) (73/128) 73 128 (2806139/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (((23:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (718933/4194304) :=
  rpow_hi 23 (by norm_num) (9/16) 72 128 (718933/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt99 : ((-7916841897/10000000000) ≤ Real.cos (1945/512) ∧ Real.cos (1945/512) ≤ (-989605237/1250000000)) ∧ ((-3054652779/5000000000) ≤ Real.sin (1945/512) ∧ Real.sin (1945/512) ≤ (-6109305557/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp100 : (2738847/16777216) ≤ (((24:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 24 (by norm_num) (73/128) 73 128 (2738847/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (((24:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (2807705/16777216) :=
  rpow_hi 24 (by norm_num) (9/16) 72 128 (2807705/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt102 : ((-7609218747/10000000000) ≤ Real.cos (985/256) ∧ Real.cos (985/256) ≤ (-3804609373/5000000000)) ∧ ((-3244217551/5000000000) ≤ Real.sin (985/256) ∧ Real.sin (985/256) ≤ (-6488435101/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp103 : (668955/4194304) ≤ (((25:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 25 (by norm_num) (73/128) 73 128 (668955/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (((25:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (85749/524288) :=
  rpow_hi 25 (by norm_num) (9/16) 72 128 (85749/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt105 : ((-3648413257/5000000000) ≤ Real.cos (997/256) ∧ Real.cos (997/256) ≤ (-7296826513/10000000000)) ∧ ((-3418929761/5000000000) ≤ Real.sin (997/256) ∧ Real.sin (997/256) ≤ (-6837859521/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp106 : (2616631/16777216) ≤ (((26:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 26 (by norm_num) (73/128) 73 128 (2616631/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp107 : (((26:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1342047/8388608) :=
  rpow_hi 26 (by norm_num) (9/16) 72 128 (1342047/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt108 : ((-279295967/400000000) ≤ Real.cos (2017/512) ∧ Real.cos (2017/512) ≤ (-3491199587/5000000000)) ∧ ((-7158638263/10000000000) ≤ Real.sin (2017/512) ∧ Real.sin (2017/512) ≤ (-3579319131/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp109 : (2560913/16777216) ≤ (((27:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 27 (by norm_num) (73/128) 73 128 (2560913/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (((27:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (2627715/16777216) :=
  rpow_hi 27 (by norm_num) (9/16) 72 128 (2627715/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt111 : ((-26034421/39062500) ≤ Real.cos (8157/2048) ∧ Real.cos (8157/2048) ≤ (-266592471/400000000)) ∧ ((-298208743/400000000) ≤ Real.sin (8157/2048) ∧ Real.sin (8157/2048) ≤ (-3727609287/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp112 : (313543/2097152) ≤ (((28:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 28 (by norm_num) (73/128) 73 128 (313543/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (((28:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1287253/8388608) :=
  rpow_hi 28 (by norm_num) (9/16) 72 128 (1287253/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt114 : ((-6345967523/10000000000) ≤ Real.cos (8243/2048) ∧ Real.cos (8243/2048) ≤ (-3172983761/5000000000)) ∧ ((-3864217133/5000000000) ≤ Real.sin (8243/2048) ∧ Real.sin (8243/2048) ≤ (-1545686853/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp115 : (614661/4194304) ≤ (((29:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 29 (by norm_num) (73/128) 73 128 (614661/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp116 : (((29:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (2524187/16777216) :=
  rpow_hi 29 (by norm_num) (9/16) 72 128 (2524187/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt117 : ((-6027629541/10000000000) ≤ Real.cos (4163/1024) ∧ Real.cos (4163/1024) ≤ (-301381477/500000000)) ∧ ((-7979203101/10000000000) ≤ Real.sin (4163/1024) ∧ Real.sin (4163/1024) ≤ (-79792031/100000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp118 : (602891/4194304) ≤ (((30:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 30 (by norm_num) (73/128) 73 128 (602891/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp119 : (((30:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (2476507/16777216) :=
  rpow_hi 30 (by norm_num) (9/16) 72 128 (2476507/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt120 : ((-713927881/1250000000) ≤ Real.cos (4203/1024) ∧ Real.cos (4203/1024) ≤ (-5711423047/10000000000)) ∧ ((-8208510631/10000000000) ≤ Real.sin (4203/1024) ∧ Real.sin (4203/1024) ≤ (-820851063/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp121 : (2366885/16777216) ≤ (((31:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 31 (by norm_num) (73/128) 73 128 (2366885/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp122 : (((31:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (2431249/16777216) :=
  rpow_hi 31 (by norm_num) (9/16) 72 128 (2431249/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt123 : ((-5394727981/10000000000) ≤ Real.cos (2121/512) ∧ Real.cos (2121/512) ≤ (-269736399/500000000)) ∧ ((-4210015143/5000000000) ≤ Real.sin (2121/512) ∧ Real.sin (2121/512) ≤ (-1684006057/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp124 : (2324415/16777216) ≤ (((32:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 32 (by norm_num) (73/128) 73 128 (2324415/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp125 : (((32:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (2388215/16777216) :=
  rpow_hi 32 (by norm_num) (9/16) 72 128 (2388215/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt126 : ((-5082829137/10000000000) ≤ Real.cos (8559/2048) ∧ Real.cos (8559/2048) ≤ (-317676821/625000000)) ∧ ((-8611901531/10000000000) ≤ Real.sin (8559/2048) ∧ Real.sin (8559/2048) ≤ (-861190153/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp127 : (1141989/8388608) ≤ (((33:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 33 (by norm_num) (73/128) 73 128 (1141989/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp128 : (((33:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (2347233/16777216) :=
  rpow_hi 33 (by norm_num) (9/16) 72 128 (2347233/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt129 : ((-59605087/125000000) ≤ Real.cos (8633/2048) ∧ Real.cos (8633/2048) ≤ (-4768406959/10000000000)) ∧ ((-878989733/1000000000) ≤ Real.sin (8633/2048) ∧ Real.sin (8633/2048) ≤ (-8789897329/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp130 : (2245421/16777216) ≤ (((34:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 34 (by norm_num) (73/128) 73 128 (2245421/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp131 : (((34:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (2308147/16777216) :=
  rpow_hi 34 (by norm_num) (9/16) 72 128 (2308147/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt132 : ((-4465244433/10000000000) ≤ Real.cos (8703/2048) ∧ Real.cos (8703/2048) ≤ (-279077777/625000000)) ∧ ((-4473857177/5000000000) ≤ Real.sin (8703/2048) ∧ Real.sin (8703/2048) ≤ (-8947714353/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp133 : (2208605/16777216) ≤ (((35:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 35 (by norm_num) (73/128) 73 128 (2208605/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp134 : (((35:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (2270817/16777216) :=
  rpow_hi 35 (by norm_num) (9/16) 72 128 (2270817/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt135 : ((-1040326587/2500000000) ≤ Real.cos (2193/512) ∧ Real.cos (2193/512) ≤ (-4161306347/10000000000)) ∧ ((-284157763/312500000) ≤ Real.sin (2193/512) ∧ Real.sin (2193/512) ≤ (-1818609683/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp136 : (2173405/16777216) ≤ (((36:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 36 (by norm_num) (73/128) 73 128 (2173405/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp137 : (((36:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (2235117/16777216) :=
  rpow_hi 36 (by norm_num) (9/16) 72 128 (2235117/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt138 : ((-3857150597/10000000000) ≤ Real.cos (1105/256) ∧ Real.cos (1105/256) ≤ (-964287649/2500000000)) ∧ ((-9226179561/10000000000) ≤ Real.sin (1105/256) ∧ Real.sin (1105/256) ≤ (-230654489/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp139 : (2139707/16777216) ≤ (((37:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 37 (by norm_num) (73/128) 73 128 (2139707/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp140 : (((37:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (2200933/16777216) :=
  rpow_hi 37 (by norm_num) (9/16) 72 128 (2200933/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt141 : ((-3562434147/10000000000) ≤ Real.cos (8905/2048) ∧ Real.cos (8905/2048) ≤ (-1781217073/5000000000)) ∧ ((-9343931879/10000000000) ≤ Real.sin (8905/2048) ∧ Real.sin (8905/2048) ≤ (-4671965939/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp142 : (1053705/8388608) ≤ (((38:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 38 (by norm_num) (73/128) 73 128 (1053705/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp143 : (((38:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (542041/4194304) :=
  rpow_hi 38 (by norm_num) (9/16) 72 128 (542041/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt144 : ((-327335867/1000000000) ≤ Real.cos (1121/256) ∧ Real.cos (1121/256) ≤ (-3273358669/10000000000)) ∧ ((-9449080539/10000000000) ≤ Real.sin (1121/256) ∧ Real.sin (1121/256) ≤ (-4724540269/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp145 : (2076421/16777216) ≤ (((39:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 39 (by norm_num) (73/128) 73 128 (2076421/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp146 : (((39:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (2136715/16777216) :=
  rpow_hi 39 (by norm_num) (9/16) 72 128 (2136715/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt147 : ((-1492923171/5000000000) ≤ Real.cos (4515/1024) ∧ Real.cos (4515/1024) ≤ (-2985846341/10000000000)) ∧ ((-9543831601/10000000000) ≤ Real.sin (4515/1024) ∧ Real.sin (4515/1024) ≤ (-23859579/25000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp148 : (1023327/8388608) ≤ (((40:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 40 (by norm_num) (73/128) 73 128 (1023327/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp149 : (((40:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (2106501/16777216) :=
  rpow_hi 40 (by norm_num) (9/16) 72 128 (2106501/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt150 : ((-2700299499/10000000000) ≤ Real.cos (9091/2048) ∧ Real.cos (9091/2048) ≤ (-1350149749/5000000000)) ∧ ((-4814259617/5000000000) ≤ Real.sin (9091/2048) ∧ Real.sin (9091/2048) ≤ (-9628519233/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp151 : (1009017/8388608) ≤ (((41:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 41 (by norm_num) (73/128) 73 128 (1009017/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp152 : (((41:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (2077445/16777216) :=
  rpow_hi 41 (by norm_num) (9/16) 72 128 (2077445/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp153 : (3988577/16777216) ≤ (((12:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (37/64) 74 128 (3988577/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp154 : (((12:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (2033385/8388608) :=
  rpow_hi 12 (by norm_num) (73/128) 73 128 (2033385/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp155 : (2794313/4194304) ≤ (((2:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (75/128) 75 128 (2794313/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp156 : (((2:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (2809487/4194304) :=
  rpow_hi 2 (by norm_num) (37/64) 74 128 (2809487/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp157 : (8813665/16777216) ≤ (((3:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (75/128) 75 128 (8813665/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp158 : (((3:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (4444821/8388608) :=
  rpow_hi 3 (by norm_num) (37/64) 74 128 (4444821/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp159 : (3723233/8388608) ≤ (((4:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (75/128) 75 128 (3723233/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp160 : (((4:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (3763779/8388608) :=
  rpow_hi 4 (by norm_num) (37/64) 74 128 (3763779/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp161 : (6533817/16777216) ≤ (((5:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (75/128) 75 128 (6533817/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp162 : (((5:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (413531/1048576) :=
  rpow_hi 5 (by norm_num) (37/64) 74 128 (413531/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp163 : (2935903/8388608) ≤ (((6:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (75/128) 75 128 (2935903/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp164 : (((6:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (5954583/16777216) :=
  rpow_hi 6 (by norm_num) (37/64) 74 128 (5954583/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp165 : (5364695/16777216) ≤ (((7:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (75/128) 75 128 (5364695/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp166 : (((7:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (170215/524288) :=
  rpow_hi 7 (by norm_num) (37/64) 74 128 (170215/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp167 : (1240239/4194304) ≤ (((8:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (75/128) 75 128 (1240239/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp168 : (((8:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (5042213/16777216) :=
  rpow_hi 8 (by norm_num) (37/64) 74 128 (5042213/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp169 : (2315065/8388608) ≤ (((9:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (75/128) 75 128 (2315065/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp170 : (((9:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (4710301/16777216) :=
  rpow_hi 9 (by norm_num) (37/64) 74 128 (4710301/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp171 : (4352935/16777216) ≤ (((10:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (75/128) 75 128 (4352935/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp172 : (((10:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (4431953/16777216) :=
  rpow_hi 10 (by norm_num) (37/64) 74 128 (4431953/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp173 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (19/32) 76 128 (1389611/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp174 : (((2:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (11177257/16777216) :=
  rpow_hi 2 (by norm_num) (75/128) 75 128 (11177257/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp175 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (19/32) 76 128 (4369171/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp176 : (((3:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (4406835/8388608) :=
  rpow_hi 3 (by norm_num) (75/128) 75 128 (4406835/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp177 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (19/32) 76 128 (7366253/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp178 : (((4:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (7446471/16777216) :=
  rpow_hi 4 (by norm_num) (75/128) 75 128 (7446471/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp179 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (19/32) 76 128 (6452177/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp180 : (((5:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (3266911/8388608) :=
  rpow_hi 5 (by norm_num) (75/128) 75 128 (3266911/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp181 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (19/32) 76 128 (5790185/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp182 : (((6:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (5871811/16777216) :=
  rpow_hi 6 (by norm_num) (75/128) 75 128 (5871811/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp183 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (19/32) 76 128 (1320939/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp184 : (((7:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (1341175/4194304) :=
  rpow_hi 7 (by norm_num) (75/128) 75 128 (1341175/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp185 : (4881013/16777216) ≤ (((8:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (19/32) 76 128 (4881013/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp186 : (((8:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (4960961/16777216) :=
  rpow_hi 8 (by norm_num) (75/128) 75 128 (4960961/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp187 : (142229/524288) ≤ (((9:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (19/32) 76 128 (142229/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp188 : (((9:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (4630135/16777216) :=
  rpow_hi 9 (by norm_num) (75/128) 75 128 (4630135/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (73/128)) (h3 : (189/160) ≤ t) (h4 : t ≤ (381/320)) : ZC σ t := by
  refine ⟨14, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (189/160) ≤ t ∧ t ≤ (381/320) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-55/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2824741/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (858553/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (865863/1048576) := imul_nn (858553/1048576) (865863/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (421/512) (3655/1048576) (by norm_num) hx2
  have hc2 : (1695012249/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (26684253/39062500) := cos_encl2 _ (421/512) (isub (1695012249/2500000000) (26684253/39062500) (imul_nn (6805588209/10000000000) (1361125911/2000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-25539213/10000000000) (25539213/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (7303129337/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (7350618339/10000000000) := sin_encl2 _ (421/512) (iadd (7303129337/10000000000) (7350618339/10000000000) (imul_nn (3663425791/5000000000) (3663448047/5000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-4744449/2000000000) (4744449/2000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (570770573/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4625574947/10000000000) := imul_nn (570770573/1250000000) (4625574947/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (2459221943/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4977308743/10000000000) := imul_nn (2459221943/5000000000) (4977308743/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1820770573/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14625574947/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2459221943/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4977308743/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8966265/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1360457/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1371575/1048576) := imul_nn (1360457/1048576) (1371575/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (667/512) (5559/1048576) (by norm_num) hx3
  have hc3 : (519494483/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2699752413/10000000000) := cos_encl2 _ (667/512) (isub (519494483/2000000000) (2699752413/10000000000) (imul_nn (2648593803/10000000000) (105945241/400000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-12780347/2500000000) (12780347/2500000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9628683081/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4828450949/5000000000) := sin_encl2 _ (667/512) (iadd (9628683081/10000000000) (4828450949/5000000000) (imul_nn (4821362367/5000000000) (1928572049/2000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-14041653/10000000000) (14041653/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (347042471/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1455269309/10000000000) := imul_nn (347042471/2500000000) (1455269309/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1029173423/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1041087537/2000000000) := imul_nn (1029173423/2000000000) (1041087537/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (3988583617/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (502526383/312500000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (10064311001/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2545686607/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7609523/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1717073/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1730735/1048576) := imul_nn (1717073/1048576) (1730735/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3367/2048) (6831/1048576) (by norm_num) hx4
  have hc4 : (-99597807/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-333412647/5000000000) := cos_encl2 _ (3367/2048) (isub (-99597807/1250000000) (-333412647/5000000000) (imul_py (-18295291/250000000) (-73179611/1000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-1015169/156250000) (1015169/156250000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9968207587/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4988977031/5000000000) := sin_encl2 _ (3367/2048) (iadd (9968207587/10000000000) (4988977031/5000000000) (imul_nn (997297501/1000000000) (9973186639/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_nx (-4767423/10000000000) (4767423/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-45665811/1250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-37805903/1250000000) := imul_px (-45665811/1250000000) (-37805903/1250000000) hp4 hc4 (by norm_num)
  have hi4 : (4521209293/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (571864203/1250000000) := imul_nn (4521209293/10000000000) (571864203/1250000000) hp4 hs4 (by norm_num)
  have hS4 : (779450399/500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1972299629/1250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (7292760147/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3689415013/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3350105/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1993495/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2009321/1048576) := imul_nn (1993495/1048576) (2009321/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3909/2048) (7913/1048576) (by norm_num) hx5
  have hc5 : (-3386216401/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-3243727829/10000000000) := cos_encl2 _ (3909/2048) (isub (-3386216401/10000000000) (-3243727829/10000000000) (imul_py (-207188707/625000000) (-1657462459/5000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-71197089/10000000000) (71197089/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (1176157527/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9459561949/10000000000) := sin_encl2 _ (3909/2048) (iadd (1176157527/1250000000) (9459561949/10000000000) (imul_nn (9434276761/10000000000) (2358636351/2500000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-5003309/2000000000) (5003309/2000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-1369443809/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1295426943/10000000000) := imul_px (-1369443809/10000000000) (-1295426943/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (3757716381/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (956402147/2500000000) := imul_nn (3757716381/10000000000) (956402147/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (14219564171/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (14482970089/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (733729467/400000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (116145429/62500000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3019259/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (2219327/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2237121/1048576) := imul_nn (2219327/1048576) (2237121/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (17/8) (8897/1048576) (by norm_num) hx6
  have hc6 : (-2667405813/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-40549419/78125000) := cos_encl2 _ (17/8) (isub (-2667405813/5000000000) (-40549419/78125000) (imul_py (-1315665837/2500000000) (-526247391/1000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-36074139/5000000000) (36074139/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (1691647791/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4273925379/5000000000) := sin_encl2 _ (17/8) (iadd (1691647791/2000000000) (4273925379/5000000000) (imul_nn (4251445907/5000000000) (8503197899/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-44652859/10000000000) (44652859/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-973596947/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1868121311/10000000000) := imul_px (-973596947/5000000000) (-1868121311/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (47567513/156250000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3119945739/10000000000) := imul_nn (47567513/156250000) (3119945739/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (12272370277/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (6307424389/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (21387557507/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (21703214379/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5530313/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5615035/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (2410031/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2429393/1048576) := imul_nn (2410031/1048576) (2429393/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2363/1024) (9681/1048576) (by norm_num) hx7
  have hc7 : (-6787744971/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1662676231/2500000000) := cos_encl2 _ (2363/1024) (isub (-6787744971/10000000000) (-1662676231/2500000000) (imul_py (-6719368137/10000000000) (-3359540879/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-34188417/5000000000) (34188417/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (734373243/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (7468121493/10000000000) := sin_encl2 _ (2363/1024) (iadd (734373243/1000000000) (7468121493/10000000000) (imul_nn (3702884569/5000000000) (1481216957/2000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-15509177/2500000000) (15509177/2500000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1135868597/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-2192287439/10000000000) := imul_px (-1135868597/5000000000) (-2192287439/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1210365859/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1249723541/5000000000) := imul_nn (1210365859/5000000000) (1249723541/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (10000633083/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (10422561339/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (952331569/400000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (24202661461/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5124791/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1302183/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (2575659/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2596565/1048576) := imul_nn (2575659/1048576) (2596565/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (5051/2048) (10453/1048576) (by norm_num) hx8
  have hc8 : (-7867610719/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-96782371/125000000) := cos_encl2 _ (5051/2048) (isub (-7867610719/10000000000) (-96782371/125000000) (imul_py (-1561058823/2000000000) (-1951226571/2500000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-15579151/2500000000) (15579151/2500000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3086535447/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (6328999677/10000000000) := sin_encl2 _ (5051/2048) (iadd (3086535447/5000000000) (6328999677/10000000000) (imul_nn (312543999/500000000) (6251190591/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-38904543/5000000000) (38904543/5000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2442614777/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2365061873/10000000000) := imul_px (-2442614777/10000000000) (-2365061873/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (1885634551/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (491232621/2500000000) := imul_nn (1885634551/10000000000) (491232621/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (3779009153/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (4028749733/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (401467559/156250000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (5233518389/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2395925/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4874821/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (2721549/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2743539/1048576) := imul_nn (2721549/1048576) (2743539/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5337/2048) (10995/1048576) (by norm_num) hx9
  have hc9 : (-108162017/125000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8545453673/10000000000) := cos_encl2 _ (5337/2048) (isub (-108162017/125000000) (-8545453673/10000000000) (imul_py (-2149860973/2500000000) (-8598971141/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-13379367/2500000000) (13379367/2500000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (626678261/1250000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (324628011/625000000) := sin_encl2 _ (5337/2048) (iadd (626678261/1250000000) (324628011/625000000) (imul_nn (127589921/250000000) (318992339/625000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-704459/78125000) (704459/78125000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-502844307/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1220361357/5000000000) := imul_px (-502844307/2000000000) (-1220361357/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (1431917297/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (377298223/2500000000) := imul_nn (1431917297/10000000000) (377298223/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (5043796771/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (351048547/625000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (27125841073/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (27676784837/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4512395/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1148577/4194304) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (2852051/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2875181/1048576) := imul_nn (2852051/1048576) (2875181/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5593/2048) (11565/1048576) (by norm_num) hx10
  have hc10 : (-1842540121/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-2281021797/2500000000) := cos_encl2 _ (5593/2048) (isub (-1842540121/2000000000) (-2281021797/2500000000) (imul_py (-4584336363/5000000000) (-9168115067/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-44027879/10000000000) (44027879/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (3890555577/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (255815339/625000000) := sin_encl2 _ (5593/2048) (iadd (3890555577/10000000000) (255815339/625000000) (imul_nn (3991679101/10000000000) (39919219/100000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-25280881/2500000000) (25280881/2500000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2522825247/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-1227005881/5000000000) := imul_px (-2522825247/10000000000) (-1227005881/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (130800333/1250000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (56042407/500000000) := imul_nn (130800333/1250000000) (56042407/500000000) hp10 hs10 (by norm_num)
  have hS10 : (630242881/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (316276499/1000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (28172243737/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (28797632977/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (8347/32768) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4354485/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (2970097/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2993679/1048576) := imul_nn (2970097/1048576) (2993679/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (91/32) (11791/1048576) (by norm_num) hx11
  have hc11 : (-4796358399/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-297691091/312500000) := cos_encl2 _ (91/32) (isub (-4796358399/5000000000) (-297691091/312500000) (imul_py (-191194361/200000000) (-477955683/500000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-8249687/2500000000) (8249687/2500000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (353362861/1250000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (3042082157/10000000000) := sin_encl2 _ (91/32) (iadd (353362861/1250000000) (3042082157/10000000000) (imul_nn (733599939/2500000000) (2934585289/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-26874217/2500000000) (26874217/2500000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2489765967/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2426589391/10000000000) := imul_px (-2489765967/10000000000) (-2426589391/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (720097607/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (157912983/2000000000) := imul_nn (720097607/10000000000) (157912983/2000000000) hp11 hs11 (by norm_num)
  have hS11 : (31205557/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (736175599/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (902885667/312500000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (7396799473/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4066765/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4146491/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (3077531/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (3102309/1048576) := imul_nn (3077531/1048576) (3102309/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (6035/2048) (12389/1048576) (by norm_num) hx12
  have hc12 : (-4916853321/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2446819343/2500000000) := cos_encl2 _ (6035/2048) (isub (-4916853321/5000000000) (-2446819343/2500000000) (imul_py (-2452708599/2500000000) (-4905074809/5000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-11436123/5000000000) (11436123/5000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (1819802593/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (16414153/80000000) := sin_encl2 _ (6035/2048) (iadd (1819802593/10000000000) (16414153/80000000) (imul_nn (1935718299/10000000000) (1935853419/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-57957853/5000000000) (57957853/5000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-151900113/625000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1186208637/5000000000) := imul_px (-151900113/625000000) (-1186208637/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (22055833/500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (31693437/625000000) := imul_nn (22055833/500000000) (31693437/625000000) hp12 hs12 (by norm_num)
  have hS12 : (-2399196251/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-65449667/400000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (7333364501/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (7523573221/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3885293/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (990985/4194304) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (49641/16384) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (50039/16384) := imul_nn (49641/16384) (50039/16384) hT hL13 (by norm_num)
  have hd13 := dtrig _ (3115/1024) (199/16384) (by norm_num) hx13
  have hc13 : (-2490629301/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4968814139/5000000000) := cos_encl2 _ (3115/1024) (isub (-2490629301/2500000000) (-4968814139/5000000000) (imul_py (-9950439727/10000000000) (-1989941151/2000000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-12077477/10000000000) (12077477/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (873427357/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (1115216711/10000000000) := sin_encl2 _ (3115/1024) (iadd (873427357/10000000000) (1115216711/10000000000) (imul_nn (12428567/125000000) (248589677/2500000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-120858003/10000000000) (120858003/10000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-94153453/400000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2301370953/10000000000) := imul_px (-94153453/400000000) (-2301370953/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (1618157/80000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (1317457/50000000) := imul_nn (1618157/80000000) (1317457/50000000) hp13 hs13 (by norm_num)
  have hS13 : (-37133067/78125000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-984403157/2500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (29535727629/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (7589446071/2500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (465563/2097152) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3802097/16777216) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14 : (204301/65536) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (205939/65536) := imul_nn (204301/65536) (205939/65536) hT hL14 (by norm_num)
  have hd14 := dtrig _ (3205/1024) (819/65536) (by norm_num) hx14
  have hc14 : (-5000388873/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9997070249/10000000000) := cos_encl2 _ (3205/1024) (isub (-5000388873/5000000000) (-9997070249/10000000000) (imul_py (-4999657203/5000000000) (-9998533589/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_px (-73167/500000000) (73167/500000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (-314973/400000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (4841133/200000000) := sin_encl2 _ (3205/1024) (iadd (-314973/400000000) (4841133/200000000) (imul_nn (11708659/1000000000) (23419147/2000000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-24992183/2000000000) (24992183/2000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-1133201333/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-110966349/500000000) := imul_px (-1133201333/5000000000) (-110966349/500000000) hp14 hc14 (by norm_num)
  have hi14 : (-1784501/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (27427759/5000000000) := imul_px (-1784501/10000000000) (27427759/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-3509717621/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-769617451/1250000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (3691742891/1250000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (15206319901/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_nx (2645559987/10000000000) (3071002919/10000000000) hM hS14 (by norm_num)
  have e2 := imul_nn (34886970319/10000000000) (7242009853/2000000000) hT hI14 (by norm_num)
  have e3 := icmul (-7932409331/2500000000) (-776764443/250000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (2901446491/5000000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (256577327/312500000) := iadd (2901446491/5000000000) (256577327/312500000) (iadd (18766265153/5000000000) (4910131523/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-4178757543/5000000000) (-7272884911/10000000000) hT hS14 (by norm_num)
  have f2 := imul_py (-6652764957/5000000000) (-12690366187/10000000000) hM hI14 (by norm_num)
  have f3 := icmul (-12491507/5000000000) (191994313/2500000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (3564873849/10000000000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (6057628017/10000000000) := isub (3564873849/10000000000) (6057628017/10000000000) (isub (4332851101/10000000000) (6032645003/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (2901446491/5000000000)^2 ≤ PRe 14 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3564873849/10000000000)^2 ≤ PIm 14 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 14 σ t (9/16) (73/128) (381/320) (3802097/16777216) (2901446491/5000000000) (3564873849/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx1 (σ t : ℝ) (h1 : (73/128) ≤ σ) (h2 : σ ≤ (37/64)) (h3 : (189/160) ≤ t) (h4 : t ≤ (381/320)) : ZC σ t := by
  refine ⟨11, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (189/160) ≤ t ∧ t ≤ (381/320) := ⟨h3, h4⟩
  have hM : (-55/128) ≤ σ - 1 ∧ σ - 1 ≤ (-27/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11237943/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11298969/16777216) := rpow_mid 2 (by norm_num) rp39 rp40 h1 h2
  have hx2 : (858553/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (865863/1048576) := imul_nn (858553/1048576) (865863/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (421/512) (3655/1048576) (by norm_num) hx2
  have hc2 : (1695012249/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (26684253/39062500) := cos_encl2 _ (421/512) (isub (1695012249/2500000000) (26684253/39062500) (imul_nn (6805588209/10000000000) (1361125911/2000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-25539213/10000000000) (25539213/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (7303129337/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (7350618339/10000000000) := sin_encl2 _ (421/512) (iadd (7303129337/10000000000) (7350618339/10000000000) (imul_nn (3663425791/5000000000) (3663448047/5000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-4744449/2000000000) (4744449/2000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (454150463/1000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4600594291/10000000000) := imul_nn (454150463/1000000000) (4600594291/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (2445940709/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4950428531/10000000000) := imul_nn (2445940709/5000000000) (4950428531/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1454150463/1000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14600594291/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2445940709/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4950428531/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8889637/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4483135/8388608) := rpow_mid 3 (by norm_num) rp41 rp42 h1 h2
  have hx3 : (1360457/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1371575/1048576) := imul_nn (1360457/1048576) (1371575/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (667/512) (5559/1048576) (by norm_num) hx3
  have hc3 : (519494483/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2699752413/10000000000) := cos_encl2 _ (667/512) (isub (519494483/2000000000) (2699752413/10000000000) (imul_nn (2648593803/10000000000) (105945241/400000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-12780347/2500000000) (12780347/2500000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9628683081/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4828450949/5000000000) := sin_encl2 _ (667/512) (iadd (9628683081/10000000000) (4828450949/5000000000) (imul_nn (4821362367/5000000000) (1928572049/2000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-14041653/10000000000) (14041653/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1376306229/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (180354037/1250000000) := imul_nn (1376306229/10000000000) (180354037/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (1020377843/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2580475503/5000000000) := imul_nn (1020377843/2000000000) (2580475503/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (15917810859/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16043426587/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (9993770633/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10111379537/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7527553/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (951191/2097152) := rpow_mid 4 (by norm_num) rp43 rp44 h1 h2
  have hx4 : (1717073/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1730735/1048576) := imul_nn (1717073/1048576) (1730735/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3367/2048) (6831/1048576) (by norm_num) hx4
  have hc4 : (-99597807/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-333412647/5000000000) := cos_encl2 _ (3367/2048) (isub (-99597807/1250000000) (-333412647/5000000000) (imul_py (-18295291/250000000) (-73179611/1000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-1015169/156250000) (1015169/156250000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9968207587/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4988977031/5000000000) := sin_encl2 _ (3367/2048) (iadd (9968207587/10000000000) (4988977031/5000000000) (imul_nn (997297501/1000000000) (9973186639/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_nx (-4767423/10000000000) (4767423/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-90347803/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-149594627/5000000000) := imul_px (-90347803/2500000000) (-149594627/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (4472506697/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1131408227/2500000000) := imul_nn (4472506697/10000000000) (1131408227/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (15556419647/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (15744237333/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1446627733/1000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2927402489/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6616491/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6700215/16777216) := rpow_mid 5 (by norm_num) rp45 rp46 h1 h2
  have hx5 : (1993495/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2009321/1048576) := imul_nn (1993495/1048576) (2009321/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3909/2048) (7913/1048576) (by norm_num) hx5
  have hc5 : (-3386216401/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-3243727829/10000000000) := cos_encl2 _ (3909/2048) (isub (-3386216401/10000000000) (-3243727829/10000000000) (imul_py (-207188707/625000000) (-1657462459/5000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-71197089/10000000000) (71197089/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (1176157527/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9459561949/10000000000) := sin_encl2 _ (3909/2048) (iadd (1176157527/1250000000) (9459561949/10000000000) (imul_nn (9434276761/10000000000) (2358636351/2500000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-5003309/2000000000) (5003309/2000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-1352332707/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1279240607/10000000000) := imul_px (-1352332707/10000000000) (-1279240607/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (463845473/1250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (944451971/2500000000) := imul_nn (463845473/1250000000) (944451971/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (710204347/500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (7232498363/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (9088520557/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (18414820329/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (2977289/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6038523/16777216) := rpow_mid 6 (by norm_num) rp47 rp48 h1 h2
  have hx6 : (2219327/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2237121/1048576) := imul_nn (2219327/1048576) (2237121/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (17/8) (8897/1048576) (by norm_num) hx6
  have hc6 : (-2667405813/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-40549419/78125000) := cos_encl2 _ (17/8) (isub (-2667405813/5000000000) (-40549419/78125000) (imul_py (-1315665837/2500000000) (-526247391/1000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-36074139/5000000000) (36074139/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (1691647791/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4273925379/5000000000) := sin_encl2 _ (17/8) (iadd (1691647791/2000000000) (4273925379/5000000000) (imul_nn (4251445907/5000000000) (8503197899/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-44652859/10000000000) (44652859/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-960063419/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-921076501/5000000000) := imul_px (-960063419/5000000000) (-921076501/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (3002002453/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1538288397/5000000000) := imul_nn (3002002453/10000000000) (1538288397/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (6141980051/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3155710931/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (21179043567/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (21491397123/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5446875/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2765159/8388608) := rpow_mid 7 (by norm_num) rp49 rp50 h1 h2
  have hx7 : (2410031/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2429393/1048576) := imul_nn (2410031/1048576) (2429393/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2363/1024) (9681/1048576) (by norm_num) hx7
  have hc7 : (-6787744971/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1662676231/2500000000) := cos_encl2 _ (2363/1024) (isub (-6787744971/10000000000) (-1662676231/2500000000) (imul_py (-6719368137/10000000000) (-3359540879/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-34188417/5000000000) (34188417/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (734373243/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (7468121493/10000000000) := sin_encl2 _ (2363/1024) (iadd (734373243/1000000000) (7468121493/10000000000) (imul_nn (3702884569/5000000000) (1481216957/2000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-15509177/2500000000) (15509177/2500000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1118731147/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-2159211539/10000000000) := imul_px (-1118731147/5000000000) (-2159211539/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (238420919/1000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2461736603/10000000000) := imul_nn (238420919/1000000000) (2461736603/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (627906113/625000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2092726437/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (23563252757/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (11976566863/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (157569/524288) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1281199/4194304) := rpow_mid 8 (by norm_num) rp51 rp52 h1 h2
  have hx8 : (2575659/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2596565/1048576) := imul_nn (2575659/1048576) (2596565/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (5051/2048) (10453/1048576) (by norm_num) hx8
  have hc8 : (-7867610719/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-96782371/125000000) := cos_encl2 _ (5051/2048) (isub (-7867610719/10000000000) (-96782371/125000000) (imul_py (-1561058823/2000000000) (-1951226571/2500000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-15579151/2500000000) (15579151/2500000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3086535447/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (6328999677/10000000000) := sin_encl2 _ (5051/2048) (iadd (3086535447/5000000000) (6328999677/10000000000) (imul_nn (312543999/500000000) (6251190591/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-38904543/5000000000) (38904543/5000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1201626657/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2326950289/10000000000) := imul_px (-1201626657/5000000000) (-2326950289/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (115953041/625000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (966633327/5000000000) := imul_nn (115953041/625000000) (966633327/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (3821622247/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1017085237/1250000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (25418501413/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1294320019/500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (588787/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4791855/16777216) := rpow_mid 9 (by norm_num) rp53 rp54 h1 h2
  have hx9 : (2721549/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2743539/1048576) := imul_nn (2721549/1048576) (2743539/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5337/2048) (10995/1048576) (by norm_num) hx9
  have hc9 : (-108162017/125000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8545453673/10000000000) := cos_encl2 _ (5337/2048) (isub (-108162017/125000000) (-8545453673/10000000000) (imul_py (-2149860973/2500000000) (-8598971141/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-13379367/2500000000) (13379367/2500000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (626678261/1250000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (324628011/625000000) := sin_encl2 _ (5337/2048) (iadd (626678261/1250000000) (324628011/625000000) (imul_nn (127589921/250000000) (318992339/625000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-704459/78125000) (704459/78125000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-494286253/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-299897911/1250000000) := imul_px (-494286253/2000000000) (-299897911/1250000000) hp9 hc9 (by norm_num)
  have hi9 : (1407547047/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (741753749/5000000000) := imul_nn (1407547047/10000000000) (741753749/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (5171813229/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (358593663/625000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (1341302423/500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (13684953939/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1107987/4194304) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (282025/1048576) := rpow_mid 10 (by norm_num) rp55 rp56 h1 h2
  have hx10 : (2852051/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2875181/1048576) := imul_nn (2852051/1048576) (2875181/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5593/2048) (11565/1048576) (by norm_num) hx10
  have hc10 : (-1842540121/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-2281021797/2500000000) := cos_encl2 _ (5593/2048) (isub (-1842540121/2000000000) (-2281021797/2500000000) (imul_py (-4584336363/5000000000) (-9168115067/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-44027879/10000000000) (44027879/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (3890555577/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (255815339/625000000) := sin_encl2 _ (5593/2048) (iadd (3890555577/10000000000) (255815339/625000000) (imul_nn (3991679101/10000000000) (39919219/100000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-25280881/2500000000) (25280881/2500000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2477847947/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-602565407/2500000000) := imul_px (-2477847947/10000000000) (-602565407/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (1027747393/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (550432747/5000000000) := imul_nn (1027747393/10000000000) (550432747/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (1346982641/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (166361849/500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (27853795853/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (7117693343/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1048587/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4273669/16777216) := rpow_mid 11 (by norm_num) rp57 rp58 h1 h2
  have hx11 : (2970097/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2993679/1048576) := imul_nn (2970097/1048576) (2993679/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (91/32) (11791/1048576) (by norm_num) hx11
  have hc11 : (-4796358399/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-297691091/312500000) := cos_encl2 _ (91/32) (isub (-4796358399/5000000000) (-297691091/312500000) (imul_py (-191194361/200000000) (-477955683/500000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-8249687/2500000000) (8249687/2500000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (353362861/1250000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (3042082157/10000000000) := sin_encl2 _ (91/32) (iadd (353362861/1250000000) (3042082157/10000000000) (imul_nn (733599939/2500000000) (2934585289/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-26874217/2500000000) (26874217/2500000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-610889441/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2381553711/10000000000) := imul_px (-610889441/2500000000) (-2381553711/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (141346627/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (387455589/5000000000) := imul_nn (141346627/2000000000) (387455589/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (125203759/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (945683269/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (7140132247/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (584913691/200000000) := SI_step 10 hI10 hi11 (by norm_num)
  have e1 := imul_py (-10158707/250000000) (-105640671/10000000000) hM hS11 (by norm_num)
  have e2 := imul_nn (33737124867/10000000000) (1088145099/312500000) hT hI11 (by norm_num)
  have e3 := icmul (-6719783851/2500000000) (-26197090821/10000000000) (((11:ℕ)):ℝ) (by positivity) hr11 (by norm_num)
  have hPR : (6451641183/10000000000) ≤ PRe 11 σ t ∧ PRe 11 σ t ≤ (2129477919/2500000000) := iadd (6451641183/10000000000) (2129477919/2500000000) (iadd (33330776587/10000000000) (34715002497/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (7394847/250000000) (1125954143/10000000000) hT hS11 (by norm_num)
  have f2 := imul_py (-12566505081/10000000000) (-6024486583/5000000000) hM hI11 (by norm_num)
  have f3 := icmul (1554812897/2000000000) (4262011479/5000000000) (((11:ℕ)):ℝ) (by positivity) hi11 (by norm_num)
  have hPI : (477593011/1250000000) ≤ PIm 11 σ t ∧ PIm 11 σ t ≤ (5918394739/10000000000) := isub (477593011/1250000000) (5918394739/10000000000) (isub (6172383523/5000000000) (1711557403/1250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6451641183/10000000000)^2 ≤ PRe 11 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (477593011/1250000000)^2 ≤ PIm 11 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 11 σ t (73/128) (37/64) (381/320) (4273669/16777216) (6451641183/10000000000) (477593011/1250000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp11.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx2 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (73/128)) (h3 : (381/320) ≤ t) (h4 : t ≤ (6/5)) : ZC σ t := by
  refine ⟨41, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (381/320) ≤ t ∧ t ≤ (6/5) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-55/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2824741/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (865367/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (872361/1048576) := imul_nn (865367/1048576) (872361/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1697/2048) (3497/1048576) (by norm_num) hx2
  have hc2 : (6734367783/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (211986341/312500000) := cos_encl2 _ (1697/2048) (isub (6734367783/10000000000) (211986341/312500000) (imul_nn (6758946553/10000000000) (3379492071/5000000000) pt59.1 hd2.1 (by norm_num)) (imul_px (-2457877/1000000000) (2457877/1000000000) pt59.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3673682899/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (7392489197/10000000000) := sin_encl2 _ (1697/2048) (iadd (3673682899/5000000000) (7392489197/10000000000) (imul_nn (1842476751/2500000000) (7369947991/10000000000) pt59.2 hd2.1 (by norm_num)) (imul_px (-11270603/5000000000) (11270603/5000000000) pt59.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (566924953/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2296669847/5000000000) := imul_nn (566924953/1250000000) (2296669847/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (618529481/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (500566067/1000000000) := imul_nn (618529481/1250000000) (500566067/1000000000) hp2 hs2 (by norm_num)
  have hS2 : (1816924953/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7296669847/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (618529481/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (500566067/1000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8966265/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1371161/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1382375/1048576) := imul_nn (1371161/1048576) (1382375/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2689/2048) (5607/1048576) (by norm_num) hx3
  have hc3 : (499574953/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2601321847/10000000000) := cos_encl2 _ (2689/2048) (isub (499574953/2000000000) (2601321847/10000000000) (imul_nn (31869751/125000000) (637404133/2500000000) pt60.1 hd3.1 (by norm_num)) (imul_px (-10341063/2000000000) (10341063/2000000000) pt60.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4827869983/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2420786273/2500000000) := sin_encl2 _ (2689/2048) (iadd (4827869983/5000000000) (2420786273/2500000000) (imul_nn (302167919/312500000) (193390233/200000000) pt60.2 hd3.1 (by norm_num)) (imul_px (-6816721/5000000000) (6816721/5000000000) pt60.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1334941809/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (43819109/312500000) := imul_nn (1334941809/10000000000) (43819109/312500000) hp3 hc3 (by norm_num)
  have hi3 : (2580163577/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2609791883/5000000000) := imul_nn (2580163577/5000000000) (2609791883/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (15870341433/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (7997775591/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (5054281501/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2556311109/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7609523/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (865367/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (872361/524288) := imul_nn (865367/524288) (872361/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1697/1024) (3497/524288) (by norm_num) hx4
  have hc4 : (-929677683/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-398378233/5000000000) := cos_encl2 _ (1697/1024) (isub (-929677683/10000000000) (-398378233/5000000000) (imul_py (-215806669/2500000000) (-863207473/10000000000) pt61.1 hd4.1 (by norm_num)) (imul_px (-66451007/10000000000) (66451007/10000000000) pt61.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9956692981/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9968430039/10000000000) := sin_encl2 _ (1697/1024) (iadd (9956692981/10000000000) (9968430039/10000000000) (imul_nn (4981225351/5000000000) (4981336159/5000000000) pt61.2 hd4.1 (by norm_num)) (imul_nx (-5757721/10000000000) (5757721/10000000000) pt61.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-426259239/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-72275837/2000000000) := imul_px (-426259239/10000000000) (-72275837/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (903197339/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4570546839/10000000000) := imul_nn (903197339/2000000000) (4570546839/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (7722041097/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (15634171997/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14624549697/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (591831651/400000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3350105/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (251165/131072) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (253155/131072) := imul_nn (251165/131072) (253155/131072) hT hL5 (by norm_num)
  have hd5 := dtrig _ (985/512) (995/131072) (by norm_num) hx5
  have hc5 : (-176433651/500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-3386111671/10000000000) := cos_encl2 _ (985/512) (isub (-176433651/500000000) (-3386111671/10000000000) (imul_py (-3457442157/10000000000) (-1728671267/5000000000) pt62.1 hd5.1 (by norm_num)) (imul_px (-71230863/10000000000) (71230863/10000000000) pt62.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (1169596417/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9409534303/10000000000) := sin_encl2 _ (985/512) (iadd (1169596417/1250000000) (9409534303/10000000000) (imul_nn (2345754409/2500000000) (9383288003/10000000000) pt62.2 hd5.1 (by norm_num)) (imul_nx (-262463/100000000) (262463/100000000) pt62.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-713527851/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-84518117/625000000) := imul_px (-713527851/5000000000) (-84518117/625000000) hp5 hc5 (by norm_num)
  have hi5 : (3736754231/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (3805376553/10000000000) := imul_nn (3736754231/10000000000) (3805376553/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (3504256623/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (114255057/80000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2295162991/1250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (4650291957/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3019259/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (559177/262144) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (563639/262144) := imul_nn (559177/262144) (563639/262144) hT hL6 (by norm_num)
  have hd6 := dtrig _ (2193/1024) (2231/262144) (by norm_num) hx6
  have hc6 : (-2737355879/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-5331288617/10000000000) := cos_encl2 _ (2193/1024) (isub (-2737355879/5000000000) (-5331288617/10000000000) (imul_py (-216123921/400000000) (-108058047/200000000) pt63.1 hd6.1 (by norm_num)) (imul_px (-71613733/10000000000) (71613733/10000000000) pt63.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (523023339/625000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (8460645263/10000000000) := sin_encl2 _ (2193/1024) (iadd (523023339/625000000) (8460645263/10000000000) (imul_nn (4207178487/5000000000) (8414661713/10000000000) pt63.2 hd6.1 (by norm_num)) (imul_nx (-919671/200000000) (919671/200000000) pt63.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-999128559/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1918857233/10000000000) := imul_px (-999128559/5000000000) (-1918857233/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (94124253/312500000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (617623187/2000000000) := imul_nn (94124253/312500000) (617623187/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (6009384687/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3090756223/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (2671660003/1250000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (21689283763/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5530313/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5615035/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (151837/65536) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (153059/65536) := imul_nn (151837/65536) (153059/65536) hT hL7 (by norm_num)
  have hd7 := dtrig _ (1191/512) (611/65536) (by norm_num) hx7
  have hc7 : (-6923494847/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-212107801/312500000) := cos_encl2 _ (1191/512) (isub (-6923494847/10000000000) (-212107801/312500000) (imul_py (-3427810607/5000000000) (-1371064653/2000000000) pt64.1 hd7.1 (by norm_num)) (imul_px (-67873633/10000000000) (67873633/10000000000) pt64.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (144318183/200000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (7344057111/10000000000) := sin_encl2 _ (1191/512) (iadd (144318183/200000000) (7344057111/10000000000) (imul_nn (7279824931/10000000000) (728014133/1000000000) pt64.2 hd7.1 (by norm_num)) (imul_nx (-63915781/10000000000) (63915781/10000000000) pt64.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-144823141/625000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-2237362917/10000000000) := imul_px (-144823141/625000000) (-2237362917/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2378597031/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1228962473/5000000000) := imul_nn (2378597031/10000000000) (1228962473/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (4850799559/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (405026479/400000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (4750375411/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (24147208709/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5124791/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1302183/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (2595617/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2616543/1048576) := imul_nn (2595617/1048576) (2616543/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (2545/1024) (10463/1048576) (by norm_num) hx8
  have hc8 : (-3991897411/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7861636659/10000000000) := cos_encl2 _ (2545/1024) (isub (-3991897411/5000000000) (-7861636659/10000000000) (imul_py (-1584582591/2000000000) (-3961259263/5000000000) pt65.1 hd8.1 (by norm_num)) (imul_px (-60881867/10000000000) (60881867/10000000000) pt65.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (6022069279/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (1236097469/2000000000) := sin_encl2 _ (2545/1024) (iadd (6022069279/10000000000) (1236097469/2000000000) (imul_nn (6101126437/10000000000) (6101430187/10000000000) pt65.2 hd8.1 (by norm_num)) (imul_nx (-39528579/5000000000) (39528579/5000000000) pt65.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2478685831/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-600356531/2500000000) := imul_px (-2478685831/10000000000) (-600356531/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (919754697/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1918822659/10000000000) := imul_nn (919754697/5000000000) (1918822659/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (7222913287/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (7724235851/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (25591386449/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (3258253921/1250000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2395925/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4874821/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (685787/262144) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (691237/262144) := imul_nn (685787/262144) (691237/262144) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5379/2048) (2725/262144) (by norm_num) hx9
  have hc9 : (-8753508451/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8650616663/10000000000) := cos_encl2 _ (5379/2048) (isub (-8753508451/10000000000) (-8650616663/10000000000) (imul_py (-2175574411/2500000000) (-870182747/1000000000) pt66.1 hd9.1 (by norm_num)) (imul_px (-51210807/10000000000) (51210807/10000000000) pt66.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (4835733779/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (501692159/1000000000) := sin_encl2 _ (5379/2048) (iadd (4835733779/10000000000) (501692159/1000000000) (imul_nn (4926194599/10000000000) (492646077/1000000000) pt66.2 hd9.1 (by norm_num)) (imul_nx (-4523041/500000000) (4523041/500000000) pt66.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-317929587/1250000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2470759001/10000000000) := imul_px (-317929587/1250000000) (-2470759001/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (1381165439/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1457726641/10000000000) := imul_nn (1381165439/10000000000) (1457726641/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (4679476591/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (105069537/200000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (1685784493/625000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (27523758009/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4512395/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1148577/4194304) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (2874687/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2897601/1048576) := imul_nn (2874687/1048576) (2897601/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5637/2048) (11457/1048576) (by norm_num) hx10
  have hc10 : (-9293768663/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-4605153653/5000000000) := cos_encl2 _ (5637/2048) (isub (-9293768663/10000000000) (-4605153653/5000000000) (imul_py (-9252314127/10000000000) (-4625880921/5000000000) pt67.1 hd10.1 (by norm_num)) (imul_px (-5181817/1250000000) (5181817/1250000000) pt67.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (3692713053/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (194756283/500000000) := sin_encl2 _ (5637/2048) (iadd (3692713053/10000000000) (194756283/500000000) (imul_nn (94845153/250000000) (3794032593/10000000000) pt67.2 hd10.1 (by norm_num)) (imul_nx (-101093067/10000000000) (101093067/10000000000) pt67.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-1272512547/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2477201499/10000000000) := imul_px (-1272512547/5000000000) (-2477201499/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (496595499/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1066649377/10000000000) := imul_nn (496595499/5000000000) (1066649377/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2134451497/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2776275351/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (13982871443/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (14295203693/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (8347/32768) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4354485/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (2993629/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (3017251/1048576) := imul_nn (2993629/1048576) (3017251/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (2935/1024) (11811/1048576) (by norm_num) hx11
  have hc11 : (-2413460687/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1918395251/2000000000) := cos_encl2 _ (2935/1024) (isub (-2413460687/2500000000) (-1918395251/2000000000) (imul_py (-9623214737/10000000000) (-4811302133/5000000000) pt68.1 hd11.1 (by norm_num)) (imul_px (-30628011/10000000000) (30628011/10000000000) pt68.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (1305287993/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1413768663/5000000000) := sin_encl2 _ (2935/1024) (iadd (1305287993/5000000000) (1413768663/5000000000) (imul_nn (339871301/1250000000) (339892863/1250000000) pt68.2 hd11.1 (by norm_num)) (imul_nx (-54197211/5000000000) (54197211/5000000000) pt68.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-156601941/625000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-488673253/2000000000) := imul_px (-156601941/625000000) (-488673253/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (664992607/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (366940167/5000000000) := imul_nn (664992607/10000000000) (366940167/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (-371179559/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (166454543/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (28630735493/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (733107193/250000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4066765/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4146491/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (3102255/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (3126737/1048576) := imul_nn (3102255/1048576) (3126737/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (6083/2048) (12241/1048576) (by norm_num) hx12
  have hc12 : (-2468354009/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-196658543/200000000) := cos_encl2 _ (6083/2048) (isub (-2468354009/2500000000) (-196658543/200000000) (imul_py (-1231688413/1250000000) (-4926417941/5000000000) pt69.1 hd12.1 (by norm_num)) (imul_px (-4977183/2500000000) (4977183/2500000000) pt69.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (1590256029/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1820430493/10000000000) := sin_encl2 _ (6083/2048) (iadd (1590256029/10000000000) (1820430493/10000000000) (imul_nn (1705285157/10000000000) (341080273/2000000000) pt69.2 hd12.1 (by norm_num)) (imul_nx (-14378641/1250000000) (14378641/1250000000) pt69.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2440215989/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2383482693/10000000000) := imul_px (-2440215989/10000000000) (-2383482693/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (385475013/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (449919621/10000000000) := imul_nn (385475013/10000000000) (449919621/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-702848887/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-2050573607/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (14508105253/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (29774207341/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3885293/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (990985/4194304) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (1601119/524288) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1613729/524288) := imul_nn (1601119/524288) (1613729/524288) hT hL13 (by norm_num)
  have hd13 := dtrig _ (6279/2048) (6305/524288) (by norm_num) hx13
  have hc13 : (-9980472201/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-996156751/1000000000) := cos_encl2 _ (6279/2048) (isub (-9980472201/10000000000) (-996156751/1000000000) (imul_py (-9971380373/10000000000) (-4985329669/5000000000) pt70.1 hd13.1 (by norm_num)) (imul_px (-2272957/2500000000) (2272957/2500000000) pt70.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (636055957/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (875938941/10000000000) := sin_encl2 _ (6279/2048) (iadd (636055957/10000000000) (875938941/10000000000) (imul_nn (377985057/5000000000) (47251549/625000000) pt70.2 hd13.1 (by norm_num)) (imul_nx (-119914157/10000000000) (119914157/10000000000) pt70.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-1179039269/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2306914837/10000000000) := imul_px (-1179039269/5000000000) (-2306914837/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (73649399/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (8278297/400000000) := imul_nn (73649399/5000000000) (8278297/400000000) hp13 hs13 (by norm_num)
  have hS13 : (-2584737043/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1089372111/2500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (3645438663/1250000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (14990582383/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (465563/2097152) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3802097/16777216) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14 : (3294337/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3320703/1048576) := imul_nn (3294337/1048576) (3320703/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (1615/512) (13183/1048576) (by norm_num) hx14
  have hc14 : (-5000395097/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-4998402803/5000000000) := cos_encl2 _ (1615/512) (isub (-5000395097/5000000000) (-4998402803/5000000000) (imul_py (-399967721/400000000) (-399936111/400000000) pt71.1 hd14.1 (by norm_num)) (imul_nx (-1597169/10000000000) (1597169/10000000000) pt71.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (-252751537/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-263203/2000000000) := sin_encl2 _ (1615/512) (iadd (-252751537/10000000000) (-263203/2000000000) (imul_py (-127038797/10000000000) (-25405751/2000000000) pt71.2 hd14.1 (by norm_num)) (imul_nx (-6285637/500000000) (6285637/500000000) pt71.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-2266405487/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-221926823/1000000000) := imul_px (-2266405487/10000000000) (-221926823/1000000000) hp14 hc14 (by norm_num)
  have hi14 : (-57279221/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-36519/1250000000) := imul_px (-57279221/10000000000) (-36519/1250000000) hp14 hs14 (by norm_num)
  have hS14 : (-7435879573/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-3288378337/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (29106230083/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (14990436307/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (27975/131072) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1828685/8388608) := rpow_mid 15 (by norm_num) rp73 rp74 h1 h2
  have hx15 : (845145/262144) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (851879/262144) := imul_nn (845145/262144) (851879/262144) hT hL15 (by norm_num)
  have hd15 := dtrig _ (6629/2048) (3367/262144) (by norm_num) hx15
  have hc15 : (-9966908579/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-994166317/1000000000) := cos_encl2 _ (6629/2048) (isub (-9966908579/10000000000) (-994166317/1000000000) (imul_py (-9954696433/10000000000) (-2488468829/2500000000) pt72.1 hd15.1 (by norm_num)) (imul_nx (-6106073/5000000000) (6106073/5000000000) pt72.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (-43146323/400000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-822861697/10000000000) := sin_encl2 _ (6629/2048) (iadd (-43146323/400000000) (-822861697/10000000000) (imul_py (-9507991/100000000) (-29710021/312500000) pt72.2 hd15.1 (by norm_num)) (imul_nx (-5114359/400000000) (5114359/400000000) pt72.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-135796787/625000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-424374431/2000000000) := imul_px (-135796787/625000000) (-424374431/2000000000) hp15 hc15 (by norm_num)
  have hi15 : (-47028681/2000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-87812637/5000000000) := imul_px (-47028681/2000000000) (-87812637/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (-1921725633/2000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-8698628829/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (14435543339/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (1490262367/500000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3451397/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1763489/8388608) := rpow_mid 16 (by norm_num) rp76 rp77 h1 h2
  have hx16 : (865291/262144) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (872181/262144) := imul_nn (865291/262144) (872181/262144) hT hL16 (by norm_num)
  have hd16 := dtrig _ (6787/2048) (3445/262144) (by norm_num) hx16
  have hc16 : (-78994777/80000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-2457103847/2500000000) := cos_encl2 _ (6787/2048) (isub (-78994777/80000000) (-2457103847/2500000000) (imul_py (-1970361323/2000000000) (-4925477949/5000000000) pt75.1 hd16.1 (by norm_num)) (imul_nx (-2254051/1000000000) (2254051/1000000000) pt75.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-115291717/625000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-63423269/400000000) := sin_encl2 _ (6787/2048) (iadd (-115291717/625000000) (-63423269/400000000) (imul_py (-857599327/5000000000) (-1715050543/10000000000) pt75.2 hd16.1 (by norm_num)) (imul_nx (-64734409/5000000000) (64734409/5000000000) pt75.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-83033097/400000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-3949013/19531250) := imul_px (-83033097/400000000) (-3949013/19531250) hp16 hc16 (by norm_num)
  have hi16 : (-3102351/80000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-1304739/40000000) := imul_px (-3102351/80000000) (-1304739/40000000) hp16 hs16 (by norm_num)
  have hS16 : (-1168445559/1000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-2144104697/2000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (28483292803/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (2947906259/1000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (416763/2097152) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3408731/16777216) := rpow_mid 17 (by norm_num) rp79 rp80 h1 h2
  have hx17 : (3537155/1048576) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (3565309/1048576) := imul_nn (3537155/1048576) (3565309/1048576) hT hL17 (by norm_num)
  have hd17 := dtrig _ (867/256) (14077/1048576) (by norm_num) hx17
  have hc17 : (-486682331/500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-1208451727/1250000000) := cos_encl2 _ (867/256) (isub (-486682331/500000000) (-1208451727/1250000000) (imul_py (-4850533659/5000000000) (-4850096559/5000000000) pt78.1 hd17.1 (by norm_num)) (imul_nx (-16289651/5000000000) (16289651/5000000000) pt78.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-1278511069/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-287041531/1250000000) := sin_encl2 _ (867/256) (iadd (-1278511069/5000000000) (-287041531/1250000000) (imul_py (-2426786537/10000000000) (-2426567849/10000000000) pt78.2 hd17.1 (by norm_num)) (imul_nx (-130235601/10000000000) (130235601/10000000000) pt78.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-1977645337/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-15369811/80000000) := imul_px (-1977645337/10000000000) (-15369811/80000000) hp17 hc17 (by norm_num)
  have hi17 : (-519526043/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-456345709/10000000000) := imul_px (-519526043/10000000000) (-456345709/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (-13662100927/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-632087493/500000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (699094169/250000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (29022716881/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3227171/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1650439/8388608) := rpow_mid 18 (by norm_num) rp82 rp83 h1 h2
  have hx18 : (3608515/1048576) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (3637309/1048576) := imul_nn (3608515/1048576) (3637309/1048576) hT hL18 (by norm_num)
  have hd18 := dtrig _ (1769/512) (14397/1048576) (by norm_num) hx18
  have hc18 : (-4777492667/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-4734704157/5000000000) := cos_encl2 _ (1769/512) (isub (-4777492667/5000000000) (-4734704157/5000000000) (imul_py (-4756322571/5000000000) (-4755874253/5000000000) pt81.1 hd18.1 (by norm_num)) (imul_nx (-1323131/312500000) (1323131/312500000) pt81.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-401796271/1250000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-184553833/625000000) := sin_encl2 _ (1769/512) (iadd (-401796271/1250000000) (-184553833/625000000) (imul_py (-1541880541/5000000000) (-1541735207/5000000000) pt81.2 hd18.1 (by norm_num)) (imul_nx (-65304543/5000000000) (65304543/5000000000) pt81.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-469980253/2500000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-72859287/400000000) := imul_px (-469980253/2500000000) (-72859287/400000000) hp18 hc18 (by norm_num)
  have hi18 : (-632419811/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-567995813/10000000000) := imul_px (-632419811/10000000000) (-567995813/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (-15542021939/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-2892646407/2000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (27331346949/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (7113680267/2500000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3129179/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (200125/1048576) := rpow_mid 19 (by norm_num) rp85 rp86 h1 h2
  have hx19 : (229751/65536) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (231561/65536) := imul_nn (229751/65536) (231561/65536) hT hL19 (by norm_num)
  have hd19 := dtrig _ (901/256) (905/65536) (by norm_num) hx19
  have hc19 : (-9345229487/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-577651869/625000000) := cos_encl2 _ (901/256) (isub (-9345229487/10000000000) (-577651869/625000000) (imul_py (-9294272787/10000000000) (-2323346651/2500000000) pt84.1 hd19.1 (by norm_num)) (imul_nx (-509567/100000000) (509567/100000000) pt84.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-3818399811/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1780677477/5000000000) := sin_encl2 _ (901/256) (iadd (-3818399811/10000000000) (-1780677477/5000000000) (imul_py (-3690053301/10000000000) (-461212683/1250000000) pt84.2 hd19.1 (by norm_num)) (imul_nx (-12834651/1000000000) (12834651/1000000000) pt84.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-1783575107/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1723838899/10000000000) := imul_px (-1783575107/10000000000) (-1723838899/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-145751431/2000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-664241143/10000000000) := imul_px (-145751431/2000000000) (-664241143/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-8662798523/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-8093535467/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (13301294897/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (1111619197/400000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (1519483/8388608) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3110935/16777216) := rpow_mid 20 (by norm_num) rp88 rp89 h1 h2
  have hx20 : (1870027/524288) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (1884981/524288) := imul_nn (1870027/524288) (1884981/524288) hT hL20 (by norm_num)
  have hd20 := dtrig _ (3667/1024) (7477/524288) (by norm_num) hx20
  have hc20 : (-1822096317/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-898821159/1000000000) := cos_encl2 _ (3667/1024) (isub (-1822096317/2000000000) (-898821159/1000000000) (imul_py (-9049806733/10000000000) (-4524443221/5000000000) pt87.1 hd20.1 (by norm_num)) (imul_nx (-15168713/2500000000) (15168713/2500000000) pt87.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-547948537/1250000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-4125032609/10000000000) := sin_encl2 _ (3667/1024) (iadd (-547948537/1250000000) (-4125032609/10000000000) (imul_py (-2127263389/5000000000) (-4254094127/10000000000) pt87.2 hd20.1 (by norm_num)) (imul_nx (-64530759/5000000000) (64530759/5000000000) pt87.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (-1689321759/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1628093089/10000000000) := imul_px (-1689321759/10000000000) (-1628093089/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-406416007/5000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-747193923/10000000000) := imul_px (-406416007/5000000000) (-747193923/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-3802983761/2000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-17815164023/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (1289487889/500000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (13521643001/5000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (2955571/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1513359/8388608) := rpow_mid 21 (by norm_num) rp91 rp92 h1 h2
  have hx21 : (1900483/524288) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1915453/524288) := imul_nn (1900483/524288) (1915453/524288) hT hL21 (by norm_num)
  have hd21 := dtrig _ (7453/2048) (7485/524288) (by norm_num) hx21
  have hc21 : (-4427800951/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-8718425889/10000000000) := cos_encl2 _ (7453/2048) (isub (-4427800951/5000000000) (-8718425889/10000000000) (imul_py (-4393730829/5000000000) (-8786566133/10000000000) pt90.1 hd21.1 (by norm_num)) (imul_nx (-17035061/2500000000) (17035061/2500000000) pt90.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21 : (-19134173/39062500) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-464695341/1000000000) := sin_encl2 _ (7453/2048) (iadd (-19134173/39062500) (-464695341/1000000000) (imul_py (-4772894051/10000000000) (-4772407647/10000000000) pt90.2 hd21.1 (by norm_num)) (imul_nx (-125454237/10000000000) (125454237/10000000000) pt90.1 hd21.2 (by norm_num)) (by norm_num))
  have hr21 : (-1597607713/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-767944059/5000000000) := imul_px (-1597607713/10000000000) (-767944059/5000000000) hp21 hc21 (by norm_num)
  have hi21 : (-13807713/156250000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-818634077/10000000000) := imul_px (-13807713/156250000) (-818634077/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-10306263259/5000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-19351052141/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (6226516037/2500000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (1048986077/400000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (719547/4194304) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (2948543/16777216) := rpow_mid 22 (by norm_num) rp94 rp95 h1 h2
  have hx22 : (3859045/1048576) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (3889563/1048576) := imul_nn (3859045/1048576) (3889563/1048576) hT hL22 (by norm_num)
  have hd22 := dtrig _ (7567/2048) (15259/1048576) (by norm_num) hx22
  have hc22 : (-2146193081/2500000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (-8430946313/10000000000) := cos_encl2 _ (7567/2048) (isub (-2146193081/2500000000) (-8430946313/10000000000) (imul_py (-4254154879/5000000000) (-8507408879/10000000000) pt93.1 hd22.1 (by norm_num)) (imul_nx (-38231283/5000000000) (38231283/5000000000) pt93.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22 : (-5378208749/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-5130024573/10000000000) := sin_encl2 _ (7567/2048) (iadd (-5378208749/10000000000) (-5130024573/10000000000) (imul_py (-1050878967/2000000000) (-5253838487/10000000000) pt93.2 hd22.1 (by norm_num)) (imul_nx (-61906957/5000000000) (61906957/5000000000) pt93.1 hd22.2 (by norm_num)) (by norm_num))
  have hr22 : (-377186691/2500000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (-9039733/62500000) := imul_px (-377186691/2500000000) (-9039733/62500000) hp22 hc22 (by norm_num)
  have hi22 : (-94520329/1000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-44003651/500000000) := imul_px (-94520329/1000000000) (-44003651/500000000) hp22 hs22 (by norm_num)
  have hS22 : (-11060636641/5000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-20797409421/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (11980430429/5000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (5068915781/2000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (2806139/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (718933/4194304) := rpow_mid 23 (by norm_num) rp97 rp98 h1 h2
  have hx23 : (3914541/1048576) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (3945683/1048576) := imul_nn (3914541/1048576) (3945683/1048576) hT hL23 (by norm_num)
  have hd23 := dtrig _ (1919/512) (15571/1048576) (by norm_num) hx23
  have hc23 : (-8301378001/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (-254099953/312500000) := cos_encl2 _ (1919/512) (isub (-8301378001/10000000000) (-254099953/312500000) (imul_py (-8216741223/10000000000) (-4107917637/5000000000) pt96.1 hd23.1 (by norm_num)) (imul_nx (-42318389/5000000000) (42318389/5000000000) pt96.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23 : (-181924737/312500000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-1115386299/2000000000) := sin_encl2 _ (1919/512) (iadd (-181924737/312500000) (-1115386299/2000000000) (imul_py (-5699575747/10000000000) (-1424736833/2500000000) pt96.2 hd23.1 (by norm_num)) (imul_nx (-122015837/10000000000) (122015837/10000000000) pt96.1 hd23.2 (by norm_num)) (by norm_num))
  have hr23 : (-1422914169/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (-170001933/1250000000) := imul_px (-1422914169/10000000000) (-170001933/1250000000) hp23 hc23 (by norm_num)
  have hi23 : (-498930729/5000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-932791529/10000000000) := imul_px (-498930729/5000000000) (-932791529/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (-23544187451/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (-4431484977/2000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (114814997/50000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (1525736711/625000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (2738847/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (2807705/16777216) := rpow_mid 24 (by norm_num) rp100 rp101 h1 h2
  have hx24 : (3967675/1048576) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (3999045/1048576) := imul_nn (3967675/1048576) (3999045/1048576) hT hL24 (by norm_num)
  have hd24 := dtrig _ (1945/512) (15685/1048576) (by norm_num) hx24
  have hc24 : (-4004113611/5000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (-7824570861/10000000000) := cos_encl2 _ (1945/512) (isub (-4004113611/5000000000) (-7824570861/10000000000) (imul_py (-7916841897/10000000000) (-3957978093/5000000000) pt99.1 hd24.1 (by norm_num)) (imul_nx (-3655413/400000000) (3655413/400000000) pt99.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24 : (-6227728701/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (-239607957/400000000) := sin_encl2 _ (1945/512) (iadd (-6227728701/10000000000) (-239607957/400000000) (imul_py (-3054652779/5000000000) (-1527155517/2500000000) pt99.2 hd24.1 (by norm_num)) (imul_nx (-118423143/10000000000) (118423143/10000000000) pt99.1 hd24.2 (by norm_num)) (by norm_num))
  have hr24 : (-670097459/5000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (-1277345563/10000000000) := imul_px (-670097459/5000000000) (-1277345563/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (-260556117/2500000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (-977888009/10000000000) := imul_px (-260556117/2500000000) (-977888009/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (-24884382369/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (-1464673153/625000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (5480193733/2500000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (23433899367/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (668955/4194304) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (85749/524288) := rpow_mid 25 (by norm_num) rp103 rp104 h1 h2
  have hx25 : (251165/65536) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (253155/65536) := imul_nn (251165/65536) (253155/65536) hT hL25 (by norm_num)
  have hd25 := dtrig _ (985/256) (995/65536) (by norm_num) hx25
  have hc25 : (-3853864691/5000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (-7509831117/10000000000) := cos_encl2 _ (985/256) (isub (-3853864691/5000000000) (-7509831117/10000000000) (imul_py (-7609218747/10000000000) (-951042719/1250000000) pt102.1 hd25.1 (by norm_num)) (imul_nx (-19702127/2000000000) (19702127/2000000000) pt102.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25 : (-6603962029/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (-1274432071/2000000000) := sin_encl2 _ (985/256) (iadd (-6603962029/10000000000) (-1274432071/2000000000) (imul_py (-3244217551/5000000000) (-3243843641/5000000000) pt102.2 hd25.1 (by norm_num)) (imul_nx (-115526927/10000000000) (115526927/10000000000) pt102.1 hd25.2 (by norm_num)) (by norm_num))
  have hr25 : (-630312049/5000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (-299438183/2500000000) := imul_px (-630312049/5000000000) (-299438183/2500000000) hp25 hc25 (by norm_num)
  have hi25 : (-1080099373/10000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (-508152071/5000000000) := imul_px (-1080099373/10000000000) (-508152071/5000000000) hp25 hs25 (by norm_num)
  have hS25 : (-26145006467/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (-1231626159/500000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (20840675559/10000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (896703809/400000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (2616631/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (1342047/8388608) := rpow_mid 26 (by norm_num) rp106 rp107 h1 h2
  have hx26 : (4067605/1048576) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (4099819/1048576) := imul_nn (4067605/1048576) (4099819/1048576) hT hL26 (by norm_num)
  have hd26 := dtrig _ (997/256) (16107/1048576) (by norm_num) hx26
  have hc26 : (-7401861727/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-3595465219/5000000000) := cos_encl2 _ (997/256) (isub (-7401861727/10000000000) (-3595465219/5000000000) (imul_py (-3648413257/5000000000) (-7295965651/10000000000) pt105.1 hd26.1 (by norm_num)) (imul_nx (-105035213/10000000000) (105035213/10000000000) pt105.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26 : (-138998897/200000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (-3362483739/5000000000) := sin_encl2 _ (997/256) (iadd (-138998897/200000000) (-3362483739/5000000000) (imul_py (-3418929761/5000000000) (-3418526403/5000000000) pt105.2 hd26.1 (by norm_num)) (imul_nx (-7005333/625000000) (7005333/625000000) pt105.1 hd26.2 (by norm_num)) (by norm_num))
  have hr26 : (-592091461/5000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-1121521681/10000000000) := imul_px (-592091461/5000000000) (-1121521681/10000000000) hp26 hc26 (by norm_num)
  have hi26 : (-27797081/250000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (-262212133/2500000000) := imul_px (-27797081/250000000) (-262212133/2500000000) hp26 hs26 (by norm_num)
  have hS26 : (-27329189389/10000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (-25754044861/10000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (19728792319/10000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (21368746693/10000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (2560913/16777216) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (2627715/16777216) := rpow_mid 27 (by norm_num) rp109 rp110 h1 h2
  have hx27 : (4114509/1048576) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (4147123/1048576) := imul_nn (4114509/1048576) (4147123/1048576) hT hL27 (by norm_num)
  have hd27 := dtrig _ (2017/512) (16307/1048576) (by norm_num) hx27
  have hc27 : (-7093727219/10000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-6870226779/10000000000) := cos_encl2 _ (2017/512) (isub (-7093727219/10000000000) (-6870226779/10000000000) (imul_py (-279295967/400000000) (-6981554823/10000000000) pt108.1 hd27.1 (by norm_num)) (imul_nx (-27832011/2500000000) (27832011/2500000000) pt108.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27 : (-7267225513/10000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (-7049185349/10000000000) := sin_encl2 _ (2017/512) (iadd (-7267225513/10000000000) (-7049185349/10000000000) (imul_py (-7158638263/10000000000) (-7157772599/10000000000) pt108.2 hd27.1 (by norm_num)) (imul_nx (-434349/40000000) (434349/40000000) pt108.1 hd27.2 (by norm_num)) (by norm_num))
  have hr27 : (-277762017/2500000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-1048687283/10000000000) := imul_px (-277762017/2500000000) (-1048687283/10000000000) hp27 hc27 (by norm_num)
  have hi27 : (-284555517/2500000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (-269000983/2500000000) := imul_px (-284555517/2500000000) (-269000983/2500000000) hp27 hs27 (by norm_num)
  have hS27 : (-28440237457/10000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (-1675170759/625000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (18590570251/10000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (20292742761/10000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (313543/2097152) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (1287253/8388608) := rpow_mid 28 (by norm_num) rp112 rp113 h1 h2
  have hx28 : (1039971/262144) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (1048221/262144) := imul_nn (1039971/262144) (1048221/262144) hT hL28 (by norm_num)
  have hd28 := dtrig _ (8157/2048) (4125/262144) (by norm_num) hx28
  have hc28 : (-6782124309/10000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-1309334821/2000000000) := cos_encl2 _ (8157/2048) (isub (-6782124309/10000000000) (-1309334821/2000000000) (imul_py (-26034421/39062500) (-3331993319/5000000000) pt111.1 hd28.1 (by norm_num)) (imul_nx (-117312533/10000000000) (117312533/10000000000) pt111.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28 : (-3780046781/5000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (-7349420593/10000000000) := sin_encl2 _ (8157/2048) (iadd (-3780046781/5000000000) (-7349420593/10000000000) (imul_py (-298208743/400000000) (-372714779/500000000) pt111.2 hd28.1 (by norm_num)) (imul_nx (-104874987/10000000000) (104874987/10000000000) pt111.1 hd28.2 (by norm_num)) (by norm_num))
  have hr28 : (-1040734037/10000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-978786391/10000000000) := imul_px (-1040734037/10000000000) (-978786391/10000000000) hp28 hc28 (by norm_num)
  have hi28 : (-72507211/625000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (-549402089/5000000000) := imul_px (-72507211/625000000) (-549402089/5000000000) hp28 hs28 (by norm_num)
  have hS28 : (-14740485747/5000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (-5556303707/2000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (139443639/80000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (19193938583/10000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (614661/4194304) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (2524187/16777216) := rpow_mid 29 (by norm_num) rp115 rp116 h1 h2
  have hx29 : (4203793/1048576) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (4237039/1048576) := imul_nn (4203793/1048576) (4237039/1048576) hT hL29 (by norm_num)
  have hd29 := dtrig _ (8243/2048) (16623/1048576) (by norm_num) hx29
  have hc29 : (-6468485837/10000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-1555662947/2500000000) := cos_encl2 _ (8243/2048) (isub (-6468485837/10000000000) (-1555662947/2500000000) (imul_py (-6345967523/10000000000) (-3172585051/5000000000) pt114.1 hd29.1 (by norm_num)) (imul_nx (-61259157/5000000000) (61259157/5000000000) pt114.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29 : (-3914518217/5000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (-7626860959/10000000000) := sin_encl2 _ (8243/2048) (iadd (-3914518217/5000000000) (-7626860959/10000000000) (imul_py (-3864217133/5000000000) (-7727463127/10000000000) pt114.2 hd29.1 (by norm_num)) (imul_nx (-12575271/1250000000) (12575271/1250000000) pt114.1 hd29.2 (by norm_num)) (by norm_num))
  have hr29 : (-973204843/10000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-227977119/2500000000) := imul_px (-973204843/10000000000) (-227977119/2500000000) hp29 hc29 (by norm_num)
  have hi29 : (-1177904129/10000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (-1117690559/10000000000) := imul_px (-1177904129/10000000000) (-1117690559/10000000000) hp29 hs29 (by norm_num)
  have hS29 : (-30454176337/10000000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (-28693427011/10000000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (8126275373/5000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (2259531003/1250000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (602891/4194304) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (2476507/16777216) := rpow_mid 30 (by norm_num) rp118 rp119 h1 h2
  have hx30 : (4246127/1048576) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (4279697/1048576) := imul_nn (4246127/1048576) (4279697/1048576) hT hL30 (by norm_num)
  have hd30 := dtrig _ (4163/1024) (16785/1048576) (by norm_num) hx30
  have hc30 : (-769419503/1250000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-1474782701/2500000000) := cos_encl2 _ (4163/1024) (isub (-769419503/1250000000) (-1474782701/2500000000) (imul_py (-6027629541/10000000000) (-6026857287/10000000000) pt117.1 hd30.1 (by norm_num)) (imul_nx (-127726483/10000000000) (127726483/10000000000) pt117.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30 : (-25236531/31250000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-1576338799/2000000000) := sin_encl2 _ (4163/1024) (iadd (-25236531/31250000) (-1576338799/2000000000) (imul_py (-7979203101/10000000000) (-3989090407/5000000000) pt117.2 hd30.1 (by norm_num)) (imul_nx (-96486819/10000000000) (96486819/10000000000) pt117.1 hd30.2 (by norm_num)) (by norm_num))
  have hr30 : (-227150057/2500000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-847943513/10000000000) := imul_px (-227150057/2500000000) (-847943513/10000000000) hp30 hc30 (by norm_num)
  have hi30 : (-4768253/40000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-113291797/1000000000) := imul_px (-4768253/40000000) (-113291797/1000000000) hp30 hs30 (by norm_num)
  have hS30 : (-6272555313/2000000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-7385342631/2500000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (1882560937/1250000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (8471665027/5000000000) := SI_step 29 hI29 hi30 (by norm_num)
  have hL31 := logb31
  have hp31 : (2366885/16777216) ≤ (((31:ℕ)):ℝ)^(-σ) ∧ (((31:ℕ)):ℝ)^(-σ) ≤ (2431249/16777216) := rpow_mid 31 (by norm_num) rp121 rp122 h1 h2
  have hx31 : (1071697/262144) ≤ t * Real.log (((31:ℕ)):ℝ) ∧ t * Real.log (((31:ℕ)):ℝ) ≤ (1080239/262144) := imul_nn (1071697/262144) (1080239/262144) hT hL31 (by norm_num)
  have hd31 := dtrig _ (4203/1024) (4271/262144) (by norm_num) hx31
  have hc31 : (-5845160799/10000000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ≤ (-5576927253/10000000000) := cos_encl2 _ (4203/1024) (isub (-5845160799/10000000000) (-5576927253/10000000000) (imul_py (-713927881/1250000000) (-1427666251/2500000000) pt120.1 hd31.1 (by norm_num)) (imul_nx (-133737751/10000000000) (133737751/10000000000) pt120.2 hd31.2 (by norm_num)) (by norm_num))
  have hs31 : (-8301564403/10000000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ≤ (-253573981/312500000) := sin_encl2 _ (4203/1024) (iadd (-8301564403/10000000000) (-253573981/312500000) (imul_py (-8208510631/10000000000) (-2051855291/2500000000) pt120.2 hd31.1 (by norm_num)) (imul_nx (-23263443/2500000000) (23263443/2500000000) pt120.1 hd31.2 (by norm_num)) (by norm_num))
  have hr31 : (-105880509/1250000000) ≤ rr 31 σ t ∧ rr 31 σ t ≤ (-39338903/500000000) := imul_px (-105880509/1250000000) (-39338903/500000000) hp31 hc31 (by norm_num)
  have hi31 : (-9398521/78125000) ≤ ii 31 σ t ∧ ii 31 σ t ≤ (-286188341/2500000000) := imul_px (-9398521/78125000) (-286188341/2500000000) hp31 hs31 (by norm_num)
  have hS31 : (-32209820637/10000000000) ≤ SR 31 σ t ∧ SR 31 σ t ≤ (-3791018573/1250000000) := SR_step 30 hS30 hr31 (by norm_num)
  have hI31 : (1732184601/1250000000) ≤ SI 31 σ t ∧ SI 31 σ t ≤ (1579857669/1000000000) := SI_step 30 hI30 hi31 (by norm_num)
  have hL32 := logb32
  have hp32 : (2324415/16777216) ≤ (((32:ℕ)):ℝ)^(-σ) ∧ (((32:ℕ)):ℝ)^(-σ) ≤ (2388215/16777216) := rpow_mid 32 (by norm_num) rp124 rp125 h1 h2
  have hx32 : (4326711/1048576) ≤ t * Real.log (((32:ℕ)):ℝ) ∧ t * Real.log (((32:ℕ)):ℝ) ≤ (4360905/1048576) := imul_nn (4326711/1048576) (4360905/1048576) hT hL32 (by norm_num)
  have hd32 := dtrig _ (2121/512) (17097/1048576) (by norm_num) hx32
  have hc32 : (-5532016321/10000000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ≤ (-262836127/500000000) := cos_encl2 _ (2121/512) (isub (-5532016321/10000000000) (-262836127/500000000) (imul_py (-5394727981/10000000000) (-4214071/7812500) pt123.1 hd32.1 (by norm_num)) (imul_nx (-6864417/500000000) (6864417/500000000) pt123.2 hd32.2 (by norm_num)) (by norm_num))
  have hs32 : (-8507991163/10000000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ≤ (-4165475083/5000000000) := sin_encl2 _ (2121/512) (iadd (-8507991163/10000000000) (-4165475083/5000000000) (imul_py (-4210015143/5000000000) (-8418911043/10000000000) pt123.2 hd32.1 (by norm_num)) (imul_nx (-87960877/10000000000) (87960877/10000000000) pt123.1 hd32.2 (by norm_num)) (by norm_num))
  have hr32 : (-787475369/10000000000) ≤ rr 32 σ t ∧ rr 32 σ t ≤ (-145659503/2000000000) := imul_px (-787475369/10000000000) (-145659503/2000000000) hp32 hc32 (by norm_num)
  have hi32 : (-1211101539/10000000000) ≤ ii 32 σ t ∧ ii 32 σ t ≤ (-1154219241/10000000000) := imul_px (-1211101539/10000000000) (-1154219241/10000000000) hp32 hs32 (by norm_num)
  have hS32 : (-16498648003/5000000000) ≤ SR 32 σ t ∧ SR 32 σ t ≤ (-31056446099/10000000000) := SR_step 31 hS31 hr32 (by norm_num)
  have hI32 : (12646375269/10000000000) ≤ SI 32 σ t ∧ SI 32 σ t ≤ (14644357449/10000000000) := SI_step 31 hI31 hi32 (by norm_num)
  have hL33 := logb33
  have hp33 : (1141989/8388608) ≤ (((33:ℕ)):ℝ)^(-σ) ∧ (((33:ℕ)):ℝ)^(-σ) ≤ (2347233/16777216) := rpow_mid 33 (by norm_num) rp127 rp128 h1 h2
  have hx33 : (4364791/1048576) ≤ t * Real.log (((33:ℕ)):ℝ) ∧ t * Real.log (((33:ℕ)):ℝ) ≤ (4399625/1048576) := imul_nn (4364791/1048576) (4399625/1048576) hT hL33 (by norm_num)
  have hd33 := dtrig _ (8559/2048) (17417/1048576) (by norm_num) hx33
  have hc33 : (-1306468519/2500000000) ≤ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ≤ (-1234770757/2500000000) := cos_encl2 _ (8559/2048) (isub (-1306468519/2500000000) (-1234770757/2500000000) (imul_py (-5082829137/10000000000) (-5082127967/10000000000) pt126.1 hd33.1 (by norm_num)) (imul_nx (-143044939/10000000000) (143044939/10000000000) pt126.2 hd33.2 (by norm_num)) (by norm_num))
  have hs33 : (-8696328063/10000000000) ≤ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ≤ (-8526286999/10000000000) := sin_encl2 _ (8559/2048) (iadd (-8696328063/10000000000) (-8526286999/10000000000) (imul_py (-8611901531/10000000000) (-8610713531/10000000000) pt126.2 hd33.1 (by norm_num)) (imul_nx (-21106633/2500000000) (21106633/2500000000) pt126.1 hd33.2 (by norm_num)) (by norm_num))
  have hr33 : (-365565541/5000000000) ≤ rr 33 σ t ∧ rr 33 σ t ≤ (-84048189/1250000000) := imul_px (-365565541/5000000000) (-84048189/1250000000) hp33 hc33 (by norm_num)
  have hi33 : (-60833419/500000000) ≤ ii 33 σ t ∧ ii 33 σ t ≤ (-580366013/5000000000) := imul_px (-60833419/500000000) (-580366013/5000000000) hp33 hs33 (by norm_num)
  have hS33 : (-2108026693/625000000) ≤ SR 33 σ t ∧ SR 33 σ t ≤ (-31728831611/10000000000) := SR_step 32 hS32 hr33 (by norm_num)
  have hI33 : (11429706889/10000000000) ≤ SI 33 σ t ∧ SI 33 σ t ≤ (13483625423/10000000000) := SI_step 32 hI32 hi33 (by norm_num)
  have hL34 := logb34
  have hp34 : (2245421/16777216) ≤ (((34:ℕ)):ℝ)^(-σ) ∧ (((34:ℕ)):ℝ)^(-σ) ≤ (2308147/16777216) := rpow_mid 34 (by norm_num) rp130 rp131 h1 h2
  have hx34 : (2201261/524288) ≤ t * Real.log (((34:ℕ)):ℝ) ∧ t * Real.log (((34:ℕ)):ℝ) ≤ (2218835/524288) := imul_nn (2201261/524288) (2218835/524288) hT hL34 (by norm_num)
  have hd34 := dtrig _ (8633/2048) (8787/524288) (by norm_num) hx34
  have hc34 : (-2457862259/5000000000) ≤ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ≤ (-2310209847/5000000000) := cos_encl2 _ (8633/2048) (isub (-2457862259/5000000000) (-2310209847/5000000000) (imul_py (-59605087/125000000) (-1191934313/2500000000) pt129.1 hd34.1 (by norm_num)) (imul_nx (-73658779/5000000000) (73658779/5000000000) pt129.2 hd34.2 (by norm_num)) (by norm_num))
  have hs34 : (-8869815223/10000000000) ≤ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ≤ (-2177186231/2500000000) := sin_encl2 _ (8633/2048) (iadd (-8869815223/10000000000) (-2177186231/2500000000) (imul_py (-878989733/1000000000) (-8788662817/10000000000) pt129.2 hd34.1 (by norm_num)) (imul_nx (-79917893/10000000000) (79917893/10000000000) pt129.1 hd34.2 (by norm_num)) (by norm_num))
  have hr34 : (-676287103/10000000000) ≤ rr 34 σ t ∧ rr 34 σ t ≤ (-309192759/5000000000) := imul_px (-676287103/10000000000) (-309192759/5000000000) hp34 hc34 (by norm_num)
  have hi34 : (-1220276201/10000000000) ≤ ii 34 σ t ∧ ii 34 σ t ≤ (-36423651/312500000) := imul_px (-1220276201/10000000000) (-36423651/312500000) hp34 hs34 (by norm_num)
  have hS34 : (-34404714191/10000000000) ≤ SR 34 σ t ∧ SR 34 σ t ≤ (-32347217129/10000000000) := SR_step 33 hS33 hr34 (by norm_num)
  have hI34 : (319044709/312500000) ≤ SI 34 σ t ∧ SI 34 σ t ≤ (12318068591/10000000000) := SI_step 33 hI33 hi34 (by norm_num)
  have hL35 := logb35
  have hp35 : (2208605/16777216) ≤ (((35:ℕ)):ℝ)^(-σ) ∧ (((35:ℕ)):ℝ)^(-σ) ≤ (2270817/16777216) := rpow_mid 35 (by norm_num) rp133 rp134 h1 h2
  have hx35 : (69347/16384) ≤ t * Real.log (((35:ℕ)):ℝ) ∧ t * Real.log (((35:ℕ)):ℝ) ≤ (69901/16384) := imul_nn (69347/16384) (69901/16384) hT hL35 (by norm_num)
  have hd35 := dtrig _ (8703/2048) (277/16384) (by norm_num) hx35
  have hc35 : (-2308260549/5000000000) ≤ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ≤ (-4313329599/10000000000) := cos_encl2 _ (8703/2048) (isub (-2308260549/5000000000) (-4313329599/10000000000) (imul_py (-4465244433/10000000000) (-558075783/1250000000) pt132.1 hd35.1 (by norm_num)) (imul_nx (-30255333/2000000000) (30255333/2000000000) pt132.2 hd35.2 (by norm_num)) (by norm_num))
  have hs35 : (-9023207073/10000000000) ≤ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ≤ (-2217735709/2500000000) := sin_encl2 _ (8703/2048) (iadd (-9023207073/10000000000) (-2217735709/2500000000) (imul_py (-4473857177/5000000000) (-1789287111/2000000000) pt132.2 hd35.1 (by norm_num)) (imul_nx (-75492719/10000000000) (75492719/10000000000) pt132.1 hd35.2 (by norm_num)) (by norm_num))
  have hr35 : (-624851859/10000000000) ≤ rr 35 σ t ∧ rr 35 σ t ≤ (-11356403/200000000) := imul_px (-624851859/10000000000) (-11356403/200000000) hp35 hc35 (by norm_num)
  have hi35 : (-1192678/9765625) ≤ ii 35 σ t ∧ ii 35 σ t ≤ (-7298741/62500000) := imul_px (-1192678/9765625) (-7298741/62500000) hp35 hs35 (by norm_num)
  have hS35 : (-700591321/200000000) ≤ SR 35 σ t ∧ SR 35 σ t ≤ (-32915037279/10000000000) := SR_step 34 hS34 hr35 (by norm_num)
  have hI35 : (280879013/312500000) ≤ SI 35 σ t ∧ SI 35 σ t ≤ (11150270031/10000000000) := SI_step 34 hI34 hi35 (by norm_num)
  have hL36 := logb36
  have hp36 : (2173405/16777216) ≤ (((36:ℕ)):ℝ)^(-σ) ∧ (((36:ℕ)):ℝ)^(-σ) ≤ (2235117/16777216) := rpow_mid 36 (by norm_num) rp136 rp137 h1 h2
  have hx36 : (4473417/1048576) ≤ t * Real.log (((36:ℕ)):ℝ) ∧ t * Real.log (((36:ℕ)):ℝ) ≤ (4509111/1048576) := imul_nn (4473417/1048576) (4509111/1048576) hT hL36 (by norm_num)
  have hd36 := dtrig _ (2193/512) (17847/1048576) (by norm_num) hx36
  have hc36 : (-4316072083/10000000000) ≤ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ≤ (-4005937871/10000000000) := cos_encl2 _ (2193/512) (isub (-4316072083/10000000000) (-4005937871/10000000000) (imul_py (-1040326587/2500000000) (-2080351803/5000000000) pt135.1 hd36.1 (by norm_num)) (imul_nx (-30953147/2000000000) (30953147/2000000000) pt135.2 hd36.2 (by norm_num)) (by norm_num))
  have hs36 : (-9163874789/10000000000) ≤ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ≤ (-1127613121/1250000000) := sin_encl2 _ (2193/512) (iadd (-9163874789/10000000000) (-1127613121/1250000000) (imul_py (-284157763/312500000) (-9091731341/10000000000) pt135.2 hd36.1 (by norm_num)) (imul_nx (-70826373/10000000000) (70826373/10000000000) pt135.1 hd36.2 (by norm_num)) (by norm_num))
  have hr36 : (-575001603/10000000000) ≤ rr 36 σ t ∧ rr 36 σ t ≤ (-518949353/10000000000) := imul_px (-575001603/10000000000) (-518949353/10000000000) hp36 hc36 (by norm_num)
  have hi36 : (-1220842143/10000000000) ≤ ii 36 σ t ∧ ii 36 σ t ≤ (-1168613431/10000000000) := imul_px (-1220842143/10000000000) (-1168613431/10000000000) hp36 hs36 (by norm_num)
  have hS36 : (-35604567653/10000000000) ≤ SR 36 σ t ∧ SR 36 σ t ≤ (-4179248329/1250000000) := SR_step 35 hS35 hr36 (by norm_num)
  have hI36 : (7767286273/10000000000) ≤ SI 36 σ t ∧ SI 36 σ t ≤ (49908283/50000000) := SI_step 35 hI35 hi36 (by norm_num)
  have hL37 := logb37
  have hp37 : (2139707/16777216) ≤ (((37:ℕ)):ℝ)^(-σ) ∧ (((37:ℕ)):ℝ)^(-σ) ≤ (2200933/16777216) := rpow_mid 37 (by norm_num) rp139 rp140 h1 h2
  have hx37 : (4508089/1048576) ≤ t * Real.log (((37:ℕ)):ℝ) ∧ t * Real.log (((37:ℕ)):ℝ) ≤ (4544071/1048576) := imul_nn (4508089/1048576) (4544071/1048576) hT hL37 (by norm_num)
  have hd37 := dtrig _ (1105/256) (17991/1048576) (by norm_num) hx37
  have hc37 : (-4015449277/10000000000) ≤ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((37:ℕ)):ℝ)) ≤ (-1849142089/5000000000) := cos_encl2 _ (1105/256) (isub (-4015449277/10000000000) (-1849142089/5000000000) (imul_py (-3857150597/10000000000) (-1928291429/5000000000) pt138.1 hd37.1 (by norm_num)) (imul_nx (-3957467/250000000) (3957467/250000000) pt138.2 hd37.2 (by norm_num)) (by norm_num))
  have hs37 : (-4646179417/5000000000) ≤ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((37:ℕ)):ℝ)) ≤ (-9158642277/10000000000) := sin_encl2 _ (1105/256) (iadd (-4646179417/5000000000) (-9158642277/10000000000) (imul_py (-9226179561/10000000000) (-184496431/200000000) pt138.2 hd37.1 (by norm_num)) (imul_nx (-66179273/10000000000) (66179273/10000000000) pt138.1 hd37.2 (by norm_num)) (by norm_num))
  have hr37 : (-105354009/2000000000) ≤ rr 37 σ t ∧ rr 37 σ t ≤ (-47166613/1000000000) := imul_px (-105354009/2000000000) (-47166613/1000000000) hp37 hc37 (by norm_num)
  have hi37 : (-1219025803/10000000000) ≤ ii 37 σ t ∧ ii 37 σ t ≤ (-1168060957/10000000000) := imul_px (-1219025803/10000000000) (-1168060957/10000000000) hp37 hs37 (by norm_num)
  have hS37 : (-18065668849/5000000000) ≤ SR 37 σ t ∧ SR 37 σ t ≤ (-16952826381/5000000000) := SR_step 36 hS36 hr37 (by norm_num)
  have hI37 : (654826047/1000000000) ≤ SI 37 σ t ∧ SI 37 σ t ≤ (8813595643/10000000000) := SI_step 36 hI36 hi37 (by norm_num)
  have hL38 := logb38
  have hp38 : (1053705/8388608) ≤ (((38:ℕ)):ℝ)^(-σ) ∧ (((38:ℕ)):ℝ)^(-σ) ≤ (542041/4194304) := rpow_mid 38 (by norm_num) rp142 rp143 h1 h2
  have hx38 : (4541383/1048576) ≤ t * Real.log (((38:ℕ)):ℝ) ∧ t * Real.log (((38:ℕ)):ℝ) ≤ (4577337/1048576) := imul_nn (4541383/1048576) (4577337/1048576) hT hL38 (by norm_num)
  have hd38 := dtrig _ (8905/2048) (17977/1048576) (by norm_num) hx38
  have hc38 : (-1861314207/5000000000) ≤ Real.cos (t * Real.log (((38:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((38:ℕ)):ℝ)) ≤ (-3401716337/10000000000) := cos_encl2 _ (8905/2048) (isub (-1861314207/5000000000) (-3401716337/10000000000) (imul_py (-3562434147/10000000000) (-890477651/2500000000) pt141.1 hd38.1 (by norm_num)) (imul_nx (-160194267/10000000000) (160194267/10000000000) pt141.2 hd38.2 (by norm_num)) (by norm_num))
  have hs38 : (-4702503487/5000000000) ≤ Real.sin (t * Real.log (((38:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((38:ℕ)):ℝ)) ≤ (-9281483581/10000000000) := sin_encl2 _ (8905/2048) (iadd (-4702503487/5000000000) (-9281483581/10000000000) (imul_py (-9343931879/10000000000) (-2335639669/2500000000) pt141.2 hd38.1 (by norm_num)) (imul_nx (-12215019/2000000000) (12215019/2000000000) pt141.1 hd38.2 (by norm_num)) (by norm_num))
  have hr38 : (-481085117/10000000000) ≤ rr 38 σ t ∧ rr 38 σ t ≤ (-213647217/5000000000) := imul_px (-481085117/10000000000) (-213647217/5000000000) hp38 hc38 (by norm_num)
  have hi38 : (-151929241/1250000000) ≤ ii 38 σ t ∧ ii 38 σ t ≤ (-1165860373/10000000000) := imul_px (-151929241/1250000000) (-1165860373/10000000000) hp38 hs38 (by norm_num)
  have hS38 : (-7322484563/2000000000) ≤ SR 38 σ t ∧ SR 38 σ t ≤ (-8583236799/2500000000) := SR_step 37 hS37 hr38 (by norm_num)
  have hI38 : (2666413271/5000000000) ≤ SI 38 σ t ∧ SI 38 σ t ≤ (764773527/1000000000) := SI_step 37 hI37 hi38 (by norm_num)
  have hL39 := logb39
  have hp39 : (2076421/16777216) ≤ (((39:ℕ)):ℝ)^(-σ) ∧ (((39:ℕ)):ℝ)^(-σ) ≤ (2136715/16777216) := rpow_mid 39 (by norm_num) rp145 rp146 h1 h2
  have hx39 : (1143351/262144) ≤ t * Real.log (((39:ℕ)):ℝ) ∧ t * Real.log (((39:ℕ)):ℝ) ≤ (1152457/262144) := imul_nn (1143351/262144) (1152457/262144) hT hL39 (by norm_num)
  have hd39 := dtrig _ (1121/256) (4553/262144) (by norm_num) hx39
  have hc39 : (-3437473293/10000000000) ≤ Real.cos (t * Real.log (((39:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((39:ℕ)):ℝ)) ≤ (-3108750327/10000000000) := cos_encl2 _ (1121/256) (isub (-3437473293/10000000000) (-3108750327/10000000000) (imul_py (-327335867/1000000000) (-65457299/200000000) pt144.1 hd39.1 (by norm_num)) (imul_nx (-164114623/10000000000) (164114623/10000000000) pt144.2 hd39.2 (by norm_num)) (by norm_num))
  have hs39 : (-9505933269/10000000000) ≤ Real.sin (t * Real.log (((39:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((39:ℕ)):ℝ)) ≤ (-939080261/1000000000) := sin_encl2 _ (1121/256) (iadd (-9505933269/10000000000) (-939080261/1000000000) (imul_py (-9449080539/10000000000) (-472382767/500000000) pt144.2 hd39.1 (by norm_num)) (imul_nx (-5685273/1000000000) (5685273/1000000000) pt144.1 hd39.2 (by norm_num)) (by norm_num))
  have hr39 : (-2188951/50000000) ≤ rr 39 σ t ∧ rr 39 σ t ≤ (-19237621/500000000) := imul_px (-2188951/50000000) (-19237621/500000000) hp39 hc39 (by norm_num)
  have hi39 : (-1210657967/10000000000) ≤ ii 39 σ t ∧ ii 39 σ t ≤ (-23244929/200000000) := imul_px (-1210657967/10000000000) (-23244929/200000000) hp39 hs39 (by norm_num)
  have hS39 : (-7410042603/2000000000) ≤ SR 39 σ t ∧ SR 39 σ t ≤ (-1084928113/312500000) := SR_step 38 hS38 hr39 (by norm_num)
  have hI39 : (164886743/400000000) ≤ SI 39 σ t ∧ SI 39 σ t ≤ (324274441/500000000) := SI_step 38 hI38 hi39 (by norm_num)
  have hL40 := logb40
  have hp40 : (1023327/8388608) ≤ (((40:ℕ)):ℝ)^(-σ) ∧ (((40:ℕ)):ℝ)^(-σ) ≤ (2106501/16777216) := rpow_mid 40 (by norm_num) rp148 rp149 h1 h2
  have hx40 : (4605035/1048576) ≤ t * Real.log (((40:ℕ)):ℝ) ∧ t * Real.log (((40:ℕ)):ℝ) ≤ (4641685/1048576) := imul_nn (4605035/1048576) (4641685/1048576) hT hL40 (by norm_num)
  have hd40 := dtrig _ (4515/1024) (18325/1048576) (by norm_num) hx40
  have hc40 : (-25221081/80000000) ≤ Real.cos (t * Real.log (((40:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((40:ℕ)):ℝ)) ≤ (-2818601599/10000000000) := cos_encl2 _ (4515/1024) (isub (-25221081/80000000) (-2818601599/10000000000) (imul_py (-1492923171/5000000000) (-1492695191/5000000000) pt147.1 hd40.1 (by norm_num)) (imul_nx (-166788783/10000000000) (166788783/10000000000) pt147.2 hd40.2 (by norm_num)) (by norm_num))
  have hs40 : (-9596012497/10000000000) ≤ Real.sin (t * Real.log (((40:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((40:ℕ)):ℝ)) ≤ (-593137081/625000000) := sin_encl2 _ (4515/1024) (iadd (-9596012497/10000000000) (-593137081/625000000) (imul_py (-9543831601/10000000000) (-596398387/625000000) pt147.2 hd40.1 (by norm_num)) (imul_nx (-1630653/312500000) (1630653/312500000) pt147.1 hd40.2 (by norm_num)) (by norm_num))
  have hr40 : (-197918089/5000000000) ≤ rr 40 σ t ∧ rr 40 σ t ≤ (-343841447/10000000000) := imul_px (-197918089/5000000000) (-343841447/10000000000) hp40 hc40 (by norm_num)
  have hi40 : (-1204848881/10000000000) ≤ ii 40 σ t ∧ ii 40 σ t ≤ (-1157709483/10000000000) := imul_px (-1204848881/10000000000) (-1157709483/10000000000) hp40 hs40 (by norm_num)
  have hS40 : (-37446049193/10000000000) ≤ SR 40 σ t ∧ SR 40 σ t ≤ (-35061541063/10000000000) := SR_step 39 hS39 hr40 (by norm_num)
  have hI40 : (1458659847/5000000000) ≤ SI 40 σ t ∧ SI 40 σ t ≤ (5327779337/10000000000) := SI_step 39 hI39 hi40 (by norm_num)
  have hL41 := logb41
  have hp41 : (1009017/8388608) ≤ (((41:ℕ)):ℝ)^(-σ) ∧ (((41:ℕ)):ℝ)^(-σ) ≤ (2077445/16777216) := rpow_mid 41 (by norm_num) rp151 rp152 h1 h2
  have hx41 : (4636249/1048576) ≤ t * Real.log (((41:ℕ)):ℝ) ∧ t * Real.log (((41:ℕ)):ℝ) ≤ (4672935/1048576) := imul_nn (4636249/1048576) (4672935/1048576) hT hL41 (by norm_num)
  have hd41 := dtrig _ (9091/2048) (18343/1048576) (by norm_num) hx41
  have hc41 : (-1434366787/5000000000) ≤ Real.cos (t * Real.log (((41:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((41:ℕ)):ℝ)) ≤ (-1265726129/5000000000) := cos_encl2 _ (9091/2048) (isub (-1434366787/5000000000) (-1265726129/5000000000) (imul_py (-2700299499/10000000000) (-2699886333/10000000000) pt150.1 hd41.1 (by norm_num)) (imul_nx (-6737363/400000000) (6737363/400000000) pt150.2 hd41.2 (by norm_num)) (by norm_num))
  have hs41 : (-9675756243/10000000000) ≤ Real.sin (t * Real.log (((41:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((41:ℕ)):ℝ)) ≤ (-4789904497/5000000000) := sin_encl2 _ (9091/2048) (iadd (-9675756243/10000000000) (-4789904497/5000000000) (imul_py (-4814259617/5000000000) (-9627046003/10000000000) pt150.2 hd41.1 (by norm_num)) (imul_nx (-47237009/10000000000) (47237009/10000000000) pt150.1 hd41.2 (by norm_num)) (by norm_num))
  have hr41 : (-177611/5000000) ≤ rr 41 σ t ∧ rr 41 σ t ≤ (-76123427/2500000000) := imul_px (-177611/5000000) (-76123427/2500000000) hp41 hc41 (by norm_num)
  have hi41 : (-119810411/1000000000) ≤ ii 41 σ t ∧ ii 41 σ t ≤ (-576149829/5000000000) := imul_px (-119810411/1000000000) (-576149829/5000000000) hp41 hs41 (by norm_num)
  have hS41 : (-37801271193/10000000000) ≤ SR 41 σ t ∧ SR 41 σ t ≤ (-35366034771/10000000000) := SR_step 40 hS40 hr41 (by norm_num)
  have hI41 : (53725487/312500000) ≤ SI 41 σ t ∧ SI 41 σ t ≤ (4175479679/10000000000) := SI_step 40 hI40 hi41 (by norm_num)
  have e1 := imul_nx (3039268613/2000000000) (16538056147/10000000000) hM hS41 (by norm_num)
  have e2 := imul_nn (1023470527/5000000000) (1002115123/2000000000) hT hI41 (by norm_num)
  have e3 := icmul (-7282051/5000000) (-3121060507/2500000000) (((41:ℕ)):ℝ) (by positivity) hr41 (by norm_num)
  have hPR : (2679182119/10000000000) ≤ PRe 41 σ t ∧ PRe 41 σ t ≤ (4532194867/5000000000) := iadd (2679182119/10000000000) (4532194867/5000000000) (iadd (17243284119/10000000000) (10774315881/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-5670190679/1250000000) (-42107685149/10000000000) hT hS41 (by norm_num)
  have f2 := imul_py (-45669309/250000000) (-369362723/5000000000) hM hI41 (by norm_num)
  have f3 := icmul (-4912226851/1000000000) (-23622142989/5000000000) (((41:ℕ)):ℝ) (by positivity) hi41 (by norm_num)
  have hPI : (327685749/1250000000) ≤ PIm 41 σ t ∧ PIm 41 σ t ≤ (8841355721/10000000000) := isub (327685749/1250000000) (8841355721/10000000000) (isub (-22311399993/5000000000) (-40280912789/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (2679182119/10000000000)^2 ≤ PRe 41 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (327685749/1250000000)^2 ≤ PIm 41 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 41 σ t (9/16) (73/128) (6/5) (2077445/16777216) (2679182119/10000000000) (327685749/1250000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp41.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx3 (σ t : ℝ) (h1 : (73/128) ≤ σ) (h2 : σ ≤ (37/64)) (h3 : (381/320) ≤ t) (h4 : t ≤ (6/5)) : ZC σ t := by
  refine ⟨12, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (381/320) ≤ t ∧ t ≤ (6/5) := ⟨h3, h4⟩
  have hM : (-55/128) ≤ σ - 1 ∧ σ - 1 ≤ (-27/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11237943/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11298969/16777216) := rpow_mid 2 (by norm_num) rp39 rp40 h1 h2
  have hx2 : (865367/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (872361/1048576) := imul_nn (865367/1048576) (872361/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1697/2048) (3497/1048576) (by norm_num) hx2
  have hc2 : (6734367783/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (211986341/312500000) := cos_encl2 _ (1697/2048) (isub (6734367783/10000000000) (211986341/312500000) (imul_nn (6758946553/10000000000) (3379492071/5000000000) pt59.1 hd2.1 (by norm_num)) (imul_px (-2457877/1000000000) (2457877/1000000000) pt59.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3673682899/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (7392489197/10000000000) := sin_encl2 _ (1697/2048) (iadd (3673682899/5000000000) (7392489197/10000000000) (imul_nn (1842476751/2500000000) (7369947991/10000000000) pt59.2 hd2.1 (by norm_num)) (imul_px (-11270603/5000000000) (11270603/5000000000) pt59.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4510905819/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2284266563/5000000000) := imul_nn (4510905819/10000000000) (2284266563/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (2460756243/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4978627341/10000000000) := imul_nn (2460756243/5000000000) (4978627341/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (14510905819/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7284266563/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2460756243/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4978627341/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8889637/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4483135/8388608) := rpow_mid 3 (by norm_num) rp41 rp42 h1 h2
  have hx3 : (1371161/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1382375/1048576) := imul_nn (1371161/1048576) (1382375/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2689/2048) (5607/1048576) (by norm_num) hx3
  have hc3 : (499574953/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2601321847/10000000000) := cos_encl2 _ (2689/2048) (isub (499574953/2000000000) (2601321847/10000000000) (imul_nn (31869751/125000000) (637404133/2500000000) pt60.1 hd3.1 (by norm_num)) (imul_px (-10341063/2000000000) (10341063/2000000000) pt60.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4827869983/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2420786273/2500000000) := sin_encl2 _ (2689/2048) (iadd (4827869983/5000000000) (2420786273/2500000000) (imul_nn (302167919/312500000) (193390233/200000000) pt60.2 hd3.1 (by norm_num)) (imul_px (-6816721/5000000000) (6816721/5000000000) pt60.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (661766527/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1390227917/10000000000) := imul_nn (661766527/5000000000) (1390227917/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (204649027/400000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5174976191/10000000000) := imul_nn (204649027/400000000) (5174976191/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (15834438873/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (15958761043/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (10037738161/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2538400883/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7527553/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (951191/2097152) := rpow_mid 4 (by norm_num) rp43 rp44 h1 h2
  have hx4 : (865367/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (872361/524288) := imul_nn (865367/524288) (872361/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1697/1024) (3497/524288) (by norm_num) hx4
  have hc4 : (-929677683/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-398378233/5000000000) := cos_encl2 _ (1697/1024) (isub (-929677683/10000000000) (-398378233/5000000000) (imul_py (-215806669/2500000000) (-863207473/10000000000) pt61.1 hd4.1 (by norm_num)) (imul_px (-66451007/10000000000) (66451007/10000000000) pt61.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9956692981/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9968430039/10000000000) := sin_encl2 _ (1697/1024) (iadd (9956692981/10000000000) (9968430039/10000000000) (imul_nn (4981225351/5000000000) (4981336159/5000000000) pt61.2 hd4.1 (by norm_num)) (imul_nx (-5757721/10000000000) (5757721/10000000000) pt61.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-210833799/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-178743199/5000000000) := imul_px (-210833799/5000000000) (-178743199/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (4467340357/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4521313161/10000000000) := imul_nn (4467340357/10000000000) (4521313161/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (616510851/400000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3120254929/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (7252539259/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14674916693/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6616491/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6700215/16777216) := rpow_mid 5 (by norm_num) rp45 rp46 h1 h2
  have hx5 : (251165/131072) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (253155/131072) := imul_nn (251165/131072) (253155/131072) hT hL5 (by norm_num)
  have hd5 := dtrig _ (985/512) (995/131072) (by norm_num) hx5
  have hc5 : (-176433651/500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-3386111671/10000000000) := cos_encl2 _ (985/512) (isub (-176433651/500000000) (-3386111671/10000000000) (imul_py (-3457442157/10000000000) (-1728671267/5000000000) pt62.1 hd5.1 (by norm_num)) (imul_px (-71230863/10000000000) (71230863/10000000000) pt62.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (1169596417/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9409534303/10000000000) := sin_encl2 _ (985/512) (iadd (1169596417/1250000000) (9409534303/10000000000) (imul_nn (2345754409/2500000000) (9383288003/10000000000) pt62.2 hd5.1 (by norm_num)) (imul_nx (-262463/100000000) (262463/100000000) pt62.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-1409224743/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-267078607/2000000000) := imul_px (-1409224743/10000000000) (-267078607/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (922515889/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1878914323/5000000000) := imul_nn (922515889/2500000000) (1878914323/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (3500886633/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1426588161/1000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (9097571037/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (18432745339/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (2977289/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6038523/16777216) := rpow_mid 6 (by norm_num) rp47 rp48 h1 h2
  have hx6 : (559177/262144) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (563639/262144) := imul_nn (559177/262144) (563639/262144) hT hL6 (by norm_num)
  have hd6 := dtrig _ (2193/1024) (2231/262144) (by norm_num) hx6
  have hc6 : (-2737355879/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-5331288617/10000000000) := cos_encl2 _ (2193/1024) (isub (-2737355879/5000000000) (-5331288617/10000000000) (imul_py (-216123921/400000000) (-108058047/200000000) pt63.1 hd6.1 (by norm_num)) (imul_px (-71613733/10000000000) (71613733/10000000000) pt63.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (523023339/625000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (8460645263/10000000000) := sin_encl2 _ (2193/1024) (iadd (523023339/625000000) (8460645263/10000000000) (imul_nn (4207178487/5000000000) (8414661713/10000000000) pt63.2 hd6.1 (by norm_num)) (imul_nx (-919671/200000000) (919671/200000000) pt63.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-15394377/78125000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-236522957/1250000000) := imul_px (-15394377/78125000) (-236522957/1250000000) hp6 hc6 (by norm_num)
  have hi6 : (1485053667/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1522594721/5000000000) := imul_nn (1485053667/5000000000) (1522594721/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (3008266569/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (6186848977/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (165353511/78125000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (21477934781/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5446875/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2765159/8388608) := rpow_mid 7 (by norm_num) rp49 rp50 h1 h2
  have hx7 : (151837/65536) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (153059/65536) := imul_nn (151837/65536) (153059/65536) hT hL7 (by norm_num)
  have hd7 := dtrig _ (1191/512) (611/65536) (by norm_num) hx7
  have hc7 : (-6923494847/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-212107801/312500000) := cos_encl2 _ (1191/512) (isub (-6923494847/10000000000) (-212107801/312500000) (imul_py (-3427810607/5000000000) (-1371064653/2000000000) pt64.1 hd7.1 (by norm_num)) (imul_px (-67873633/10000000000) (67873633/10000000000) pt64.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (144318183/200000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (7344057111/10000000000) := sin_encl2 _ (1191/512) (iadd (144318183/200000000) (7344057111/10000000000) (imul_nn (7279824931/10000000000) (728014133/1000000000) pt64.2 hd7.1 (by norm_num)) (imul_nx (-63915781/10000000000) (63915781/10000000000) pt64.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-570552471/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1101803473/5000000000) := imul_px (-570552471/2500000000) (-1101803473/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (468542041/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2420840933/10000000000) := imul_nn (468542041/2000000000) (2420840933/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1218857049/1250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (19863459/19531250) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (23507959613/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (11949387857/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (157569/524288) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1281199/4194304) := rpow_mid 8 (by norm_num) rp51 rp52 h1 h2
  have hx8 : (2595617/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2616543/1048576) := imul_nn (2595617/1048576) (2616543/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (2545/1024) (10463/1048576) (by norm_num) hx8
  have hc8 : (-3991897411/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7861636659/10000000000) := cos_encl2 _ (2545/1024) (isub (-3991897411/5000000000) (-7861636659/10000000000) (imul_py (-1584582591/2000000000) (-3961259263/5000000000) pt65.1 hd8.1 (by norm_num)) (imul_px (-60881867/10000000000) (60881867/10000000000) pt65.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (6022069279/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (1236097469/2000000000) := sin_encl2 _ (2545/1024) (iadd (6022069279/10000000000) (1236097469/2000000000) (imul_nn (6101126437/10000000000) (6101430187/10000000000) pt65.2 hd8.1 (by norm_num)) (imul_nx (-39528579/5000000000) (39528579/5000000000) pt65.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2438743101/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2362728551/10000000000) := imul_px (-2438743101/10000000000) (-2362728551/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (1809866779/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1887901833/10000000000) := imul_nn (1809866779/10000000000) (1887901833/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (7312113291/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (7807362457/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (3164728299/1250000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (25786677547/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (588787/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4791855/16777216) := rpow_mid 9 (by norm_num) rp53 rp54 h1 h2
  have hx9 : (685787/262144) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (691237/262144) := imul_nn (685787/262144) (691237/262144) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5379/2048) (2725/262144) (by norm_num) hx9
  have hc9 : (-8753508451/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8650616663/10000000000) := cos_encl2 _ (5379/2048) (isub (-8753508451/10000000000) (-8650616663/10000000000) (imul_py (-2175574411/2500000000) (-870182747/1000000000) pt66.1 hd9.1 (by norm_num)) (imul_px (-51210807/10000000000) (51210807/10000000000) pt66.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (4835733779/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (501692159/1000000000) := sin_encl2 _ (5379/2048) (iadd (4835733779/10000000000) (501692159/1000000000) (imul_nn (4926194599/10000000000) (492646077/1000000000) pt66.2 hd9.1 (by norm_num)) (imul_nx (-4523041/500000000) (4523041/500000000) pt66.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-500029841/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1214354189/5000000000) := imul_px (-500029841/2000000000) (-1214354189/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (1357658951/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1432917167/10000000000) := imul_nn (1357658951/10000000000) (1432917167/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (2405982043/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (5378654079/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (26675485343/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (13609797357/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1107987/4194304) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (282025/1048576) := rpow_mid 10 (by norm_num) rp55 rp56 h1 h2
  have hx10 : (2874687/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2897601/1048576) := imul_nn (2874687/1048576) (2897601/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5637/2048) (11457/1048576) (by norm_num) hx10
  have hc10 : (-9293768663/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-4605153653/5000000000) := cos_encl2 _ (5637/2048) (isub (-9293768663/10000000000) (-4605153653/5000000000) (imul_py (-9252314127/10000000000) (-4625880921/5000000000) pt67.1 hd10.1 (by norm_num)) (imul_px (-5181817/1250000000) (5181817/1250000000) pt67.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (3692713053/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (194756283/500000000) := sin_encl2 _ (5637/2048) (iadd (3692713053/10000000000) (194756283/500000000) (imul_nn (94845153/250000000) (3794032593/10000000000) pt67.2 hd10.1 (by norm_num)) (imul_nx (-101093067/10000000000) (101093067/10000000000) pt67.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-624913003/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2433037939/10000000000) := imul_px (-624913003/2500000000) (-2433037939/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (30483887/312500000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (523816497/5000000000) := imul_nn (30483887/312500000) (523816497/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (1156156037/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (147280807/500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (27650969727/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (7066806927/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1048587/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4273669/16777216) := rpow_mid 11 (by norm_num) rp57 rp58 h1 h2
  have hx11 : (2993629/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (3017251/1048576) := imul_nn (2993629/1048576) (3017251/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (2935/1024) (11811/1048576) (by norm_num) hx11
  have hc11 : (-2413460687/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1918395251/2000000000) := cos_encl2 _ (2935/1024) (isub (-2413460687/2500000000) (-1918395251/2000000000) (imul_py (-9623214737/10000000000) (-4811302133/5000000000) pt68.1 hd11.1 (by norm_num)) (imul_px (-30628011/10000000000) (30628011/10000000000) pt68.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (1305287993/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1413768663/5000000000) := sin_encl2 _ (2935/1024) (iadd (1305287993/5000000000) (1413768663/5000000000) (imul_nn (339871301/1250000000) (339892863/1250000000) pt68.2 hd11.1 (by norm_num)) (imul_nx (-54197211/5000000000) (54197211/5000000000) pt68.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2459128409/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2398019219/10000000000) := imul_px (-2459128409/10000000000) (-2398019219/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (652650843/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (720260061/10000000000) := imul_nn (652650843/10000000000) (720260061/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (-29363267/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (547596921/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2830362057/1000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (28987487769/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3988577/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2033385/8388608) := rpow_mid 12 (by norm_num) rp153 rp154 h1 h2
  have hx12 : (3102255/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (3126737/1048576) := imul_nn (3102255/1048576) (3126737/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (6083/2048) (12241/1048576) (by norm_num) hx12
  have hc12 : (-2468354009/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-196658543/200000000) := cos_encl2 _ (6083/2048) (isub (-2468354009/2500000000) (-196658543/200000000) (imul_py (-1231688413/1250000000) (-4926417941/5000000000) pt69.1 hd12.1 (by norm_num)) (imul_px (-4977183/2500000000) (4977183/2500000000) pt69.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (1590256029/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1820430493/10000000000) := sin_encl2 _ (6083/2048) (iadd (1590256029/10000000000) (1820430493/10000000000) (imul_nn (1705285157/10000000000) (341080273/2000000000) pt69.2 hd12.1 (by norm_num)) (imul_nx (-14378641/1250000000) (14378641/1250000000) pt69.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-478660013/2000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1168828817/5000000000) := imul_px (-478660013/2000000000) (-1168828817/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (189031917/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (88253881/2000000000) := imul_nn (189031917/5000000000) (88253881/2000000000) hp12 hs12 (by norm_num)
  have hS12 : (-6350291/25000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-1790060713/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (7170421101/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (14714378587/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have e1 := imul_nx (755181863/10000000000) (545728133/5000000000) hM hS12 (by norm_num)
  have e2 := imul_nn (34149130493/10000000000) (35314508609/10000000000) hT hI12 (by norm_num)
  have e3 := icmul (-1435980039/500000000) (-3506486451/1250000000) (((12:ℕ)):ℝ) (by positivity) hr12 (by norm_num)
  have hPR : (773088947/1250000000) ≤ PRe 12 σ t ∧ PRe 12 σ t ≤ (8354073267/10000000000) := iadd (773088947/1250000000) (8354073267/10000000000) (iadd (8726078089/2500000000) (291247719/80000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-19050873/62500000) (-532822759/2500000000) hT hS12 (by norm_num)
  have f2 := imul_py (-12645169099/10000000000) (-12100085607/10000000000) hM hI12 (by norm_num)
  have f3 := icmul (567095751/1250000000) (264761643/500000000) (((12:ℕ)):ℝ) (by positivity) hi12 (by norm_num)
  have hPI : (3756713067/10000000000) ≤ PIm 12 σ t ∧ PIm 12 σ t ≤ (1195422411/2000000000) := isub (3756713067/10000000000) (1195422411/2000000000) (isub (9051945927/10000000000) (10513878063/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (773088947/1250000000)^2 ≤ PRe 12 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3756713067/10000000000)^2 ≤ PIm 12 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 12 σ t (73/128) (37/64) (6/5) (2033385/8388608) (773088947/1250000000) (3756713067/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp12.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx4 (σ t : ℝ) (h1 : (37/64) ≤ σ) (h2 : σ ≤ (75/128)) (h3 : (189/160) ≤ t) (h4 : t ≤ (381/320)) : ZC σ t := by
  refine ⟨10, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (189/160) ≤ t ∧ t ≤ (381/320) := ⟨h3, h4⟩
  have hM : (-27/64) ≤ σ - 1 ∧ σ - 1 ≤ (-53/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2794313/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2809487/4194304) := rpow_mid 2 (by norm_num) rp155 rp156 h1 h2
  have hx2 : (858553/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (865863/1048576) := imul_nn (858553/1048576) (865863/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (421/512) (3655/1048576) (by norm_num) hx2
  have hc2 : (1695012249/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (26684253/39062500) := cos_encl2 _ (421/512) (isub (1695012249/2500000000) (26684253/39062500) (imul_nn (6805588209/10000000000) (1361125911/2000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-25539213/10000000000) (25539213/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (7303129337/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (7350618339/10000000000) := sin_encl2 _ (421/512) (iadd (7303129337/10000000000) (7350618339/10000000000) (imul_nn (3663425791/5000000000) (3663448047/5000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-4744449/2000000000) (4744449/2000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4516978037/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (571968551/1250000000) := imul_nn (4516978037/10000000000) (571968551/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (24327313/50000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4923693339/10000000000) := imul_nn (24327313/50000000) (4923693339/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (14516978037/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1821968551/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (24327313/50000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4923693339/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8813665/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4444821/8388608) := rpow_mid 3 (by norm_num) rp157 rp158 h1 h2
  have hx3 : (1360457/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1371575/1048576) := imul_nn (1360457/1048576) (1371575/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (667/512) (5559/1048576) (by norm_num) hx3
  have hc3 : (519494483/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2699752413/10000000000) := cos_encl2 _ (667/512) (isub (519494483/2000000000) (2699752413/10000000000) (imul_nn (2648593803/10000000000) (105945241/400000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-12780347/2500000000) (12780347/2500000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9628683081/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4828450949/5000000000) := sin_encl2 _ (667/512) (iadd (9628683081/10000000000) (4828450949/5000000000) (imul_nn (4821362367/5000000000) (1928572049/2000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-14041653/10000000000) (14041653/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (170568017/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (89406343/625000000) := imul_nn (170568017/1250000000) (89406343/625000000) hp3 hc3 (by norm_num)
  have hi3 : (5058287803/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (255842211/500000000) := imul_nn (5058287803/10000000000) (255842211/500000000) hp3 hs3 (by norm_num)
  have hS3 : (15881522173/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (2000781237/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (9923750403/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10040537559/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3723233/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3763779/8388608) := rpow_mid 4 (by norm_num) rp159 rp160 h1 h2
  have hx4 : (1717073/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1730735/1048576) := imul_nn (1717073/1048576) (1730735/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3367/2048) (6831/1048576) (by norm_num) hx4
  have hc4 : (-99597807/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-333412647/5000000000) := cos_encl2 _ (3367/2048) (isub (-99597807/1250000000) (-333412647/5000000000) (imul_py (-18295291/250000000) (-73179611/1000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-1015169/156250000) (1015169/156250000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9968207587/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4988977031/5000000000) := sin_encl2 _ (3367/2048) (iadd (9968207587/10000000000) (4988977031/5000000000) (imul_nn (997297501/1000000000) (9973186639/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_nx (-4767423/10000000000) (4767423/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-178749149/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-295966379/10000000000) := imul_px (-178749149/5000000000) (-295966379/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4424328737/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1119220673/2500000000) := imul_nn (4424328737/10000000000) (1119220673/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (124192191/80000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (15710283517/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (717403957/500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14517420251/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6533817/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (413531/1048576) := rpow_mid 5 (by norm_num) rp161 rp162 h1 h2
  have hx5 : (1993495/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2009321/1048576) := imul_nn (1993495/1048576) (2009321/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3909/2048) (7913/1048576) (by norm_num) hx5
  have hc5 : (-3386216401/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-3243727829/10000000000) := cos_encl2 _ (3909/2048) (isub (-3386216401/10000000000) (-3243727829/10000000000) (imul_py (-207188707/625000000) (-1657462459/5000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-71197089/10000000000) (71197089/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (1176157527/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9459561949/10000000000) := sin_encl2 _ (3909/2048) (iadd (1176157527/1250000000) (9459561949/10000000000) (imul_nn (9434276761/10000000000) (2358636351/2500000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-5003309/2000000000) (5003309/2000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-333858837/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1263256313/10000000000) := imul_px (-333858837/2500000000) (-1263256313/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (183219863/500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (3730604279/10000000000) := imul_nn (183219863/500000000) (3730604279/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (14188588527/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (3611756801/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (45031191/25000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1824802453/1000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (2935903/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5954583/16777216) := rpow_mid 6 (by norm_num) rp163 rp164 h1 h2
  have hx6 : (2219327/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2237121/1048576) := imul_nn (2219327/1048576) (2237121/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (17/8) (8897/1048576) (by norm_num) hx6
  have hc6 : (-2667405813/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-40549419/78125000) := cos_encl2 _ (17/8) (isub (-2667405813/5000000000) (-40549419/78125000) (imul_py (-1315665837/2500000000) (-526247391/1000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-36074139/5000000000) (36074139/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (1691647791/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4273925379/5000000000) := sin_encl2 _ (17/8) (iadd (1691647791/2000000000) (4273925379/5000000000) (imul_nn (4251445907/5000000000) (8503197899/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-44652859/10000000000) (44652859/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-378687127/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-908273017/5000000000) := imul_px (-378687127/2000000000) (-908273017/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (1480136461/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (758452517/2500000000) := imul_nn (1480136461/5000000000) (758452517/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (3073788223/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1263048117/1000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (10486374661/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (10640917299/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5364695/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (170215/524288) := rpow_mid 7 (by norm_num) rp165 rp166 h1 h2
  have hx7 : (2410031/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2429393/1048576) := imul_nn (2410031/1048576) (2429393/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2363/1024) (9681/1048576) (by norm_num) hx7
  have hc7 : (-6787744971/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1662676231/2500000000) := cos_encl2 _ (2363/1024) (isub (-6787744971/10000000000) (-1662676231/2500000000) (imul_py (-6719368137/10000000000) (-3359540879/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-34188417/5000000000) (34188417/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (734373243/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (7468121493/10000000000) := sin_encl2 _ (2363/1024) (iadd (734373243/1000000000) (7468121493/10000000000) (imul_nn (3702884569/5000000000) (1481216957/2000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-15509177/2500000000) (15509177/2500000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1101852427/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1063317163/5000000000) := imul_px (-1101852427/5000000000) (-1063317163/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (1174118657/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (606148863/2500000000) := imul_nn (1174118657/5000000000) (606148863/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (5045724019/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2625961711/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (5830246659/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (474128601/200000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1240239/4194304) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5042213/16777216) := rpow_mid 8 (by norm_num) rp167 rp168 h1 h2
  have hx8 : (2575659/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2596565/1048576) := imul_nn (2575659/1048576) (2596565/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (5051/2048) (10453/1048576) (by norm_num) hx8
  have hc8 : (-7867610719/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-96782371/125000000) := cos_encl2 _ (5051/2048) (isub (-7867610719/10000000000) (-96782371/125000000) (imul_py (-1561058823/2000000000) (-1951226571/2500000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-15579151/2500000000) (15579151/2500000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3086535447/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (6328999677/10000000000) := sin_encl2 _ (5051/2048) (iadd (3086535447/5000000000) (6328999677/10000000000) (imul_nn (312543999/500000000) (6251190591/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-38904543/5000000000) (38904543/5000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-472905267/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2289452953/10000000000) := imul_px (-472905267/2000000000) (-2289452953/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (365070499/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (951056613/5000000000) := imul_nn (365070499/2000000000) (951056613/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (7726921703/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (8214393891/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (25146339131/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (6402135819/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2315065/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4710301/16777216) := rpow_mid 9 (by norm_num) rp169 rp170 h1 h2
  have hx9 : (2721549/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2743539/1048576) := imul_nn (2721549/1048576) (2743539/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5337/2048) (10995/1048576) (by norm_num) hx9
  have hc9 : (-108162017/125000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8545453673/10000000000) := cos_encl2 _ (5337/2048) (isub (-108162017/125000000) (-8545453673/10000000000) (imul_py (-2149860973/2500000000) (-8598971141/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-13379367/2500000000) (13379367/2500000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (626678261/1250000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (324628011/625000000) := sin_encl2 _ (5337/2048) (iadd (626678261/1250000000) (324628011/625000000) (imul_nn (127589921/250000000) (318992339/625000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-704459/78125000) (704459/78125000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-607342311/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1179175419/5000000000) := imul_px (-607342311/2500000000) (-1179175419/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (345897891/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (364564811/2500000000) := imul_nn (345897891/2500000000) (364564811/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (5297552459/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (5856043053/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (5305986139/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (676670063/250000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4352935/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4431953/16777216) := rpow_mid 10 (by norm_num) rp171 rp172 h1 h2
  have hx10 : (2852051/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2875181/1048576) := imul_nn (2852051/1048576) (2875181/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5593/2048) (11565/1048576) (by norm_num) hx10
  have hc10 : (-1842540121/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-2281021797/2500000000) := cos_encl2 _ (5593/2048) (isub (-1842540121/2000000000) (-2281021797/2500000000) (imul_py (-4584336363/5000000000) (-9168115067/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-44027879/10000000000) (44027879/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (3890555577/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (255815339/625000000) := sin_encl2 _ (5593/2048) (iadd (3890555577/10000000000) (255815339/625000000) (imul_nn (3991679101/10000000000) (39919219/100000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-25280881/2500000000) (25280881/2500000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2433672911/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-1183645679/5000000000) := imul_px (-2433672911/10000000000) (-1183645679/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (1009424659/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (13515491/125000000) := imul_nn (1009424659/10000000000) (13515491/125000000) hp10 hs10 (by norm_num)
  have hS10 : (715969887/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (697750339/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (13769677677/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (140740209/50000000) := SI_step 9 hI9 hi10 (by norm_num)
  have e1 := imul_py (-735908561/5000000000) (-9486601/80000000) hM hS10 (by norm_num)
  have e2 := imul_nn (32530863511/10000000000) (33513762269/10000000000) hT hI10 (by norm_num)
  have e3 := icmul (-2433672911/1000000000) (-1183645679/500000000) (((10:ℕ)):ℝ) (by positivity) hr10 (by norm_num)
  have hPR : (6722317279/10000000000) ≤ PRe 10 σ t ∧ PRe 10 σ t ≤ (2163755891/2500000000) := iadd (6722317279/10000000000) (2163755891/2500000000) (iadd (31059046389/10000000000) (4040992143/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (845739429/2500000000) (4153794987/10000000000) hT hS10 (by norm_num)
  have f2 := imul_py (-2374991027/2000000000) (-5701507163/5000000000) hM hI10 (by norm_num)
  have f3 := icmul (1009424659/1000000000) (13515491/12500000) (((10:ℕ)):ℝ) (by positivity) hi10 (by norm_num)
  have hPI : (1986789621/5000000000) ≤ PIm 10 σ t ∧ PIm 10 σ t ≤ (1483625883/2500000000) := isub (1986789621/5000000000) (1483625883/2500000000) (isub (7392986021/5000000000) (8014375061/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6722317279/10000000000)^2 ≤ PRe 10 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1986789621/5000000000)^2 ≤ PIm 10 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 10 σ t (37/64) (75/128) (381/320) (4431953/16777216) (6722317279/10000000000) (1986789621/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp10.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx5 (σ t : ℝ) (h1 : (75/128) ≤ σ) (h2 : σ ≤ (19/32)) (h3 : (189/160) ≤ t) (h4 : t ≤ (381/320)) : ZC σ t := by
  refine ⟨8, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (189/160) ≤ t ∧ t ≤ (381/320) := ⟨h3, h4⟩
  have hM : (-53/128) ≤ σ - 1 ∧ σ - 1 ≤ (-13/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11177257/16777216) := rpow_mid 2 (by norm_num) rp173 rp174 h1 h2
  have hx2 : (858553/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (865863/1048576) := imul_nn (858553/1048576) (865863/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (421/512) (3655/1048576) (by norm_num) hx2
  have hc2 : (1695012249/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (26684253/39062500) := cos_encl2 _ (421/512) (isub (1695012249/2500000000) (26684253/39062500) (imul_nn (6805588209/10000000000) (1361125911/2000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-25539213/10000000000) (25539213/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (7303129337/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (7350618339/10000000000) := sin_encl2 _ (421/512) (iadd (7303129337/10000000000) (7350618339/10000000000) (imul_nn (3663425791/5000000000) (3663448047/5000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-4744449/2000000000) (4744449/2000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (561572949/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4551036891/10000000000) := imul_nn (561572949/1250000000) (4551036891/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (38713489/80000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4897102731/10000000000) := imul_nn (38713489/80000000) (4897102731/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1811572949/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14551036891/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (38713489/80000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4897102731/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4406835/8388608) := rpow_mid 3 (by norm_num) rp175 rp176 h1 h2
  have hx3 : (1360457/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1371575/1048576) := imul_nn (1360457/1048576) (1371575/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (667/512) (5559/1048576) (by norm_num) hx3
  have hc3 : (519494483/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2699752413/10000000000) := cos_encl2 _ (667/512) (isub (519494483/2000000000) (2699752413/10000000000) (imul_nn (2648593803/10000000000) (105945241/400000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-12780347/2500000000) (12780347/2500000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9628683081/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4828450949/5000000000) := sin_encl2 _ (667/512) (iadd (9628683081/10000000000) (4828450949/5000000000) (imul_nn (4821362367/5000000000) (1928572049/2000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-14041653/10000000000) (14041653/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (676441261/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (709138121/5000000000) := imul_nn (676441261/5000000000) (709138121/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (5015058861/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (202924601/400000000) := imul_nn (5015058861/10000000000) (202924601/400000000) hp3 hs3 (by norm_num)
  have hS3 : (7922733057/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (15969313133/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (4927122493/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2492554439/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7446471/16777216) := rpow_mid 4 (by norm_num) rp177 rp178 h1 h2
  have hx4 : (1717073/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1730735/1048576) := imul_nn (1717073/1048576) (1730735/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3367/2048) (6831/1048576) (by norm_num) hx4
  have hc4 : (-99597807/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-333412647/5000000000) := cos_encl2 _ (3367/2048) (isub (-99597807/1250000000) (-333412647/5000000000) (imul_py (-18295291/250000000) (-73179611/1000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-1015169/156250000) (1015169/156250000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9968207587/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4988977031/5000000000) := sin_encl2 _ (3367/2048) (iadd (9968207587/10000000000) (4988977031/5000000000) (imul_nn (997297501/1000000000) (9973186639/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_nx (-4767423/10000000000) (4767423/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-353647319/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-146389121/5000000000) := imul_px (-353647319/10000000000) (-146389121/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (875334013/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (35429261/80000000) := imul_nn (875334013/2000000000) (35429261/80000000) hp4 hs4 (by norm_num)
  have hS4 : (3098363759/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (15676534891/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14230915051/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14398875381/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3266911/8388608) := rpow_mid 5 (by norm_num) rp179 rp180 h1 h2
  have hx5 : (1993495/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2009321/1048576) := imul_nn (1993495/1048576) (2009321/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3909/2048) (7913/1048576) (by norm_num) hx5
  have hc5 : (-3386216401/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-3243727829/10000000000) := cos_encl2 _ (3909/2048) (isub (-3386216401/10000000000) (-3243727829/10000000000) (imul_py (-207188707/625000000) (-1657462459/5000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-71197089/10000000000) (71197089/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (1176157527/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9459561949/10000000000) := sin_encl2 _ (3909/2048) (iadd (1176157527/1250000000) (9459561949/10000000000) (imul_nn (9434276761/10000000000) (2358636351/2500000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-5003309/2000000000) (5003309/2000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-263749781/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-623735967/5000000000) := imul_px (-263749781/2000000000) (-623735967/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (3618610641/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (3683989881/10000000000) := imul_nn (3618610641/10000000000) (3683989881/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (1417306989/1000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (14429062957/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (4462381423/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9041432631/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5871811/16777216) := rpow_mid 6 (by norm_num) rp181 rp182 h1 h2
  have hx6 : (2219327/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2237121/1048576) := imul_nn (2219327/1048576) (2237121/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (17/8) (8897/1048576) (by norm_num) hx6
  have hc6 : (-2667405813/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-40549419/78125000) := cos_encl2 _ (17/8) (isub (-2667405813/5000000000) (-40549419/78125000) (imul_py (-1315665837/2500000000) (-526247391/1000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-36074139/5000000000) (36074139/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (1691647791/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4273925379/5000000000) := sin_encl2 _ (17/8) (iadd (1691647791/2000000000) (4273925379/5000000000) (imul_nn (4251445907/5000000000) (8503197899/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-44652859/10000000000) (44652859/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1867115831/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-447823787/2500000000) := imul_px (-1867115831/10000000000) (-447823787/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (729780917/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (2991638429/10000000000) := imul_nn (729780917/2500000000) (2991638429/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (12305954059/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (12637767809/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (259608117/125000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (21074503691/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1341175/4194304) := rpow_mid 7 (by norm_num) rp183 rp184 h1 h2
  have hx7 : (2410031/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2429393/1048576) := imul_nn (2410031/1048576) (2429393/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2363/1024) (9681/1048576) (by norm_num) hx7
  have hc7 : (-6787744971/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1662676231/2500000000) := cos_encl2 _ (2363/1024) (isub (-6787744971/10000000000) (-1662676231/2500000000) (imul_py (-6719368137/10000000000) (-3359540879/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-34188417/5000000000) (34188417/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (734373243/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (7468121493/10000000000) := sin_encl2 _ (2363/1024) (iadd (734373243/1000000000) (7468121493/10000000000) (imul_nn (3702884569/5000000000) (1481216957/2000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-15509177/2500000000) (15509177/2500000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-2170456377/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1047274531/5000000000) := imul_px (-2170456377/10000000000) (-1047274531/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (46256173/200000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (59700357/250000000) := imul_nn (46256173/200000000) (59700357/250000000) hp7 hs7 (by norm_num)
  have hS7 : (5067748841/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (10543218747/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2308145801/1000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (23462517971/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4881013/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4960961/16777216) := rpow_mid 8 (by norm_num) rp185 rp186 h1 h2
  have hx8 : (2575659/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2596565/1048576) := imul_nn (2575659/1048576) (2596565/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (5051/2048) (10453/1048576) (by norm_num) hx8
  have hc8 : (-7867610719/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-96782371/125000000) := cos_encl2 _ (5051/2048) (isub (-7867610719/10000000000) (-96782371/125000000) (imul_py (-1561058823/2000000000) (-1951226571/2500000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-15579151/2500000000) (15579151/2500000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3086535447/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (6328999677/10000000000) := sin_encl2 _ (5051/2048) (iadd (3086535447/5000000000) (6328999677/10000000000) (imul_nn (312543999/500000000) (6251190591/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-38904543/5000000000) (38904543/5000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2326423523/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1126279857/5000000000) := imul_px (-2326423523/10000000000) (-1126279857/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (448984493/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1871461903/10000000000) := imul_nn (448984493/2500000000) (1871461903/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (7809074159/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (8290659033/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (12438697991/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (12666989937/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have e1 := imul_py (-1716425503/5000000000) (-3172436377/10000000000) hM hS8 (by norm_num)
  have e2 := imul_nn (29386424003/10000000000) (7540817447/2500000000) hT hI8 (by norm_num)
  have e3 := icmul (-2326423523/1250000000) (-1126279857/625000000) (((8:ℕ)):ℝ) (by positivity) hr8 (by norm_num)
  have hPR : (7342184813/10000000000) ≤ PRe 8 σ t ∧ PRe 8 σ t ≤ (8970355699/10000000000) := iadd (7342184813/10000000000) (8970355699/10000000000) (iadd (25953572997/10000000000) (26990833411/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (184489377/200000000) (1233883239/1250000000) hT hS8 (by norm_num)
  have f2 := imul_py (-5244925521/5000000000) (-10106442117/10000000000) hM hI8 (by norm_num)
  have f3 := icmul (448984493/312500000) (1871461903/1250000000) (((8:ℕ)):ℝ) (by positivity) hi8 (by norm_num)
  have hPI : (4359215743/10000000000) ≤ PIm 8 σ t ∧ PIm 8 σ t ≤ (2996706589/5000000000) := isub (4359215743/10000000000) (2996706589/5000000000) (isub (19330910967/10000000000) (10180458477/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7342184813/10000000000)^2 ≤ PRe 8 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (4359215743/10000000000)^2 ≤ PIm 8 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 8 σ t (75/128) (19/32) (381/320) (4960961/16777216) (7342184813/10000000000) (4359215743/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp8.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx6 (σ t : ℝ) (h1 : (37/64) ≤ σ) (h2 : σ ≤ (75/128)) (h3 : (381/320) ≤ t) (h4 : t ≤ (6/5)) : ZC σ t := by
  refine ⟨10, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (381/320) ≤ t ∧ t ≤ (6/5) := ⟨h3, h4⟩
  have hM : (-27/64) ≤ σ - 1 ∧ σ - 1 ≤ (-53/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2794313/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2809487/4194304) := rpow_mid 2 (by norm_num) rp155 rp156 h1 h2
  have hx2 : (865367/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (872361/1048576) := imul_nn (865367/1048576) (872361/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1697/2048) (3497/1048576) (by norm_num) hx2
  have hc2 : (6734367783/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (211986341/312500000) := cos_encl2 _ (1697/2048) (isub (6734367783/10000000000) (211986341/312500000) (imul_nn (6758946553/10000000000) (3379492071/5000000000) pt59.1 hd2.1 (by norm_num)) (imul_px (-2457877/1000000000) (2457877/1000000000) pt59.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3673682899/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (7392489197/10000000000) := sin_encl2 _ (1697/2048) (iadd (3673682899/5000000000) (7392489197/10000000000) (imul_nn (1842476751/2500000000) (7369947991/10000000000) pt59.2 hd2.1 (by norm_num)) (imul_px (-11270603/5000000000) (11270603/5000000000) pt59.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1121636119/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (567982549/1250000000) := imul_nn (1121636119/2500000000) (567982549/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (1223733411/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4951739859/10000000000) := imul_nn (1223733411/2500000000) (4951739859/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3621636119/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1817982549/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1223733411/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4951739859/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8813665/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4444821/8388608) := rpow_mid 3 (by norm_num) rp157 rp158 h1 h2
  have hx3 : (1371161/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1382375/1048576) := imul_nn (1371161/1048576) (1382375/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2689/2048) (5607/1048576) (by norm_num) hx3
  have hc3 : (499574953/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2601321847/10000000000) := cos_encl2 _ (2689/2048) (isub (499574953/2000000000) (2601321847/10000000000) (imul_nn (31869751/125000000) (637404133/2500000000) pt60.1 hd3.1 (by norm_num)) (imul_px (-10341063/2000000000) (10341063/2000000000) pt60.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4827869983/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2420786273/2500000000) := sin_encl2 _ (2689/2048) (iadd (4827869983/5000000000) (2420786273/2500000000) (imul_nn (302167919/312500000) (193390233/200000000) pt60.2 hd3.1 (by norm_num)) (imul_px (-6816721/5000000000) (6816721/5000000000) pt60.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1312221967/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1378346679/10000000000) := imul_nn (1312221967/10000000000) (1378346679/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2536250871/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2565374771/5000000000) := imul_nn (2536250871/5000000000) (2565374771/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (15798766443/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (15922207071/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (4983717693/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10082489401/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3723233/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3763779/8388608) := rpow_mid 4 (by norm_num) rp159 rp160 h1 h2
  have hx4 : (865367/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (872361/524288) := imul_nn (865367/524288) (872361/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1697/1024) (3497/524288) (by norm_num) hx4
  have hc4 : (-929677683/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-398378233/5000000000) := cos_encl2 _ (1697/1024) (isub (-929677683/10000000000) (-398378233/5000000000) (imul_py (-215806669/2500000000) (-863207473/10000000000) pt61.1 hd4.1 (by norm_num)) (imul_px (-66451007/10000000000) (66451007/10000000000) pt61.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9956692981/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9968430039/10000000000) := sin_encl2 _ (1697/1024) (iadd (9956692981/10000000000) (9968430039/10000000000) (imul_nn (4981225351/5000000000) (4981336159/5000000000) pt61.2 hd4.1 (by norm_num)) (imul_nx (-5757721/10000000000) (5757721/10000000000) pt61.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-83425077/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-70727109/2000000000) := imul_px (-83425077/2000000000) (-70727109/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (34525141/78125000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2236304739/5000000000) := imul_nn (34525141/78125000) (2236304739/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (7690820529/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (7784285763/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (7193326717/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14555098879/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6533817/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (413531/1048576) := rpow_mid 5 (by norm_num) rp161 rp162 h1 h2
  have hx5 : (251165/131072) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (253155/131072) := imul_nn (251165/131072) (253155/131072) hT hL5 (by norm_num)
  have hd5 := dtrig _ (985/512) (995/131072) (by norm_num) hx5
  have hc5 : (-176433651/500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-3386111671/10000000000) := cos_encl2 _ (985/512) (isub (-176433651/500000000) (-3386111671/10000000000) (imul_py (-3457442157/10000000000) (-1728671267/5000000000) pt62.1 hd5.1 (by norm_num)) (imul_px (-71230863/10000000000) (71230863/10000000000) pt62.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (1169596417/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9409534303/10000000000) := sin_encl2 _ (985/512) (iadd (1169596417/1250000000) (9409534303/10000000000) (imul_nn (2345754409/2500000000) (9383288003/10000000000) pt62.2 hd5.1 (by norm_num)) (imul_nx (-262463/100000000) (262463/100000000) pt62.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-1391616519/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-329676777/2500000000) := imul_px (-1391616519/10000000000) (-329676777/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (910988921/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1855437341/5000000000) := imul_nn (910988921/2500000000) (1855437341/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (13990024539/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (7124932209/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (9015304559/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (18265973561/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (2935903/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5954583/16777216) := rpow_mid 6 (by norm_num) rp163 rp164 h1 h2
  have hx6 : (559177/262144) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (563639/262144) := imul_nn (559177/262144) (563639/262144) hT hL6 (by norm_num)
  have hd6 := dtrig _ (2193/1024) (2231/262144) (by norm_num) hx6
  have hc6 : (-2737355879/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-5331288617/10000000000) := cos_encl2 _ (2193/1024) (isub (-2737355879/5000000000) (-5331288617/10000000000) (imul_py (-216123921/400000000) (-108058047/200000000) pt63.1 hd6.1 (by norm_num)) (imul_px (-71613733/10000000000) (71613733/10000000000) pt63.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (523023339/625000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (8460645263/10000000000) := sin_encl2 _ (2193/1024) (iadd (523023339/625000000) (8460645263/10000000000) (imul_nn (4207178487/5000000000) (8414661713/10000000000) pt63.2 hd6.1 (by norm_num)) (imul_nx (-919671/200000000) (919671/200000000) pt63.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-971544551/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1865881233/10000000000) := imul_px (-971544551/5000000000) (-1865881233/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (2928821163/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (187678689/625000000) := imul_nn (2928821163/10000000000) (187678689/625000000) hp6 hs6 (by norm_num)
  have hS6 : (12046935437/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2476796637/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (20959430281/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (4253766517/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5364695/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (170215/524288) := rpow_mid 7 (by norm_num) rp165 rp166 h1 h2
  have hx7 : (151837/65536) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (153059/65536) := imul_nn (151837/65536) (153059/65536) hT hL7 (by norm_num)
  have hd7 := dtrig _ (1191/512) (611/65536) (by norm_num) hx7
  have hc7 : (-6923494847/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-212107801/312500000) := cos_encl2 _ (1191/512) (isub (-6923494847/10000000000) (-212107801/312500000) (imul_py (-3427810607/5000000000) (-1371064653/2000000000) pt64.1 hd7.1 (by norm_num)) (imul_px (-67873633/10000000000) (67873633/10000000000) pt64.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (144318183/200000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (7344057111/10000000000) := sin_encl2 _ (1191/512) (iadd (144318183/200000000) (7344057111/10000000000) (imul_nn (7279824931/10000000000) (728014133/1000000000) pt64.2 hd7.1 (by norm_num)) (imul_nx (-63915781/10000000000) (63915781/10000000000) pt64.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-56194433/250000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-434071983/2000000000) := imul_px (-56194433/250000000) (-434071983/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (72105139/312500000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (238431679/1000000000) := imul_nn (72105139/312500000) (238431679/1000000000) hp7 hs7 (by norm_num)
  have hS7 : (9799158117/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1021362327/1000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (23266794729/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (37845039/16000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1240239/4194304) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5042213/16777216) := rpow_mid 8 (by norm_num) rp167 rp168 h1 h2
  have hx8 : (2595617/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2616543/1048576) := imul_nn (2595617/1048576) (2616543/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (2545/1024) (10463/1048576) (by norm_num) hx8
  have hc8 : (-3991897411/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7861636659/10000000000) := cos_encl2 _ (2545/1024) (isub (-3991897411/5000000000) (-7861636659/10000000000) (imul_py (-1584582591/2000000000) (-3961259263/5000000000) pt65.1 hd8.1 (by norm_num)) (imul_px (-60881867/10000000000) (60881867/10000000000) pt65.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (6022069279/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (1236097469/2000000000) := sin_encl2 _ (2545/1024) (iadd (6022069279/10000000000) (1236097469/2000000000) (imul_nn (6101126437/10000000000) (6101430187/10000000000) pt65.2 hd8.1 (by norm_num)) (imul_nx (-39528579/5000000000) (39528579/5000000000) pt65.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-95977769/400000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2324654671/10000000000) := imul_px (-95977769/400000000) (-2324654671/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (890350959/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (232184929/1250000000) := imul_nn (890350959/5000000000) (232184929/1250000000) hp8 hs8 (by norm_num)
  have hS8 : (1849928473/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (7888968599/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (25047496647/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (25510628807/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2315065/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4710301/16777216) := rpow_mid 9 (by norm_num) rp169 rp170 h1 h2
  have hx9 : (685787/262144) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (691237/262144) := imul_nn (685787/262144) (691237/262144) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5379/2048) (2725/262144) (by norm_num) hx9
  have hc9 : (-8753508451/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8650616663/10000000000) := cos_encl2 _ (5379/2048) (isub (-8753508451/10000000000) (-8650616663/10000000000) (imul_py (-2175574411/2500000000) (-870182747/1000000000) pt66.1 hd9.1 (by norm_num)) (imul_px (-51210807/10000000000) (51210807/10000000000) pt66.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (4835733779/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (501692159/1000000000) := sin_encl2 _ (5379/2048) (iadd (4835733779/10000000000) (501692159/1000000000) (imul_nn (4926194599/10000000000) (492646077/1000000000) pt66.2 hd9.1 (by norm_num)) (imul_nx (-4523041/500000000) (4523041/500000000) pt66.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-98303937/400000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2387373431/10000000000) := imul_px (-98303937/400000000) (-2387373431/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (83409533/625000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (56341197/400000000) := imul_nn (83409533/625000000) (56341197/400000000) hp9 hs9 (by norm_num)
  have hS9 : (4942115467/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (171924849/312500000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (1055281967/400000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (6729789683/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4352935/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4431953/16777216) := rpow_mid 10 (by norm_num) rp171 rp172 h1 h2
  have hx10 : (2874687/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2897601/1048576) := imul_nn (2874687/1048576) (2897601/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5637/2048) (11457/1048576) (by norm_num) hx10
  have hc10 : (-9293768663/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-4605153653/5000000000) := cos_encl2 _ (5637/2048) (isub (-9293768663/10000000000) (-4605153653/5000000000) (imul_py (-9252314127/10000000000) (-4625880921/5000000000) pt67.1 hd10.1 (by norm_num)) (imul_px (-5181817/1250000000) (5181817/1250000000) pt67.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (3692713053/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (194756283/500000000) := sin_encl2 _ (5637/2048) (iadd (3692713053/10000000000) (194756283/500000000) (imul_nn (94845153/250000000) (3794032593/10000000000) pt67.2 hd10.1 (by norm_num)) (imul_nx (-101093067/10000000000) (101093067/10000000000) pt67.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2455088253/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-597415403/2500000000) := imul_px (-2455088253/10000000000) (-597415403/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (479046699/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1028955809/10000000000) := imul_nn (479046699/5000000000) (1028955809/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (1243513607/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (777983389/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (27340142573/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (27948114541/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have e1 := imul_py (-1312846969/10000000000) (-205956941/2000000000) hM hS10 (by norm_num)
  have e2 := imul_nn (130207429/40000000) (670754749/200000000) hT hI10 (by norm_num)
  have e3 := icmul (-2455088253/1000000000) (-597415403/250000000) (((10:ℕ)):ℝ) (by positivity) hr10 (by norm_num)
  have hPR : (6688127751/10000000000) ≤ PRe 10 σ t ∧ PRe 10 σ t ≤ (68890693/80000000) := iadd (6688127751/10000000000) (68890693/80000000) (iadd (31239010281/10000000000) (6501590549/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (370139597/1250000000) (933580067/2500000000) hT hS10 (by norm_num)
  have f2 := imul_py (-5895305411/5000000000) (-1415065973/1250000000) hM hI10 (by norm_num)
  have f3 := icmul (479046699/500000000) (1028955809/1000000000) (((10:ℕ)):ℝ) (by positivity) hi10 (by norm_num)
  have hPI : (399208647/1000000000) ≤ PIm 10 σ t ∧ PIm 10 σ t ≤ (594399711/1000000000) := isub (399208647/1000000000) (594399711/1000000000) (isub (178520557/125000000) (1552493109/1000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6688127751/10000000000)^2 ≤ PRe 10 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (399208647/1000000000)^2 ≤ PIm 10 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 10 σ t (37/64) (75/128) (6/5) (4431953/16777216) (6688127751/10000000000) (399208647/1000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp10.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx7 (σ t : ℝ) (h1 : (75/128) ≤ σ) (h2 : σ ≤ (19/32)) (h3 : (381/320) ≤ t) (h4 : t ≤ (6/5)) : ZC σ t := by
  refine ⟨9, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (381/320) ≤ t ∧ t ≤ (6/5) := ⟨h3, h4⟩
  have hM : (-53/128) ≤ σ - 1 ∧ σ - 1 ≤ (-13/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11177257/16777216) := rpow_mid 2 (by norm_num) rp173 rp174 h1 h2
  have hx2 : (865367/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (872361/1048576) := imul_nn (865367/1048576) (872361/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1697/2048) (3497/1048576) (by norm_num) hx2
  have hc2 : (6734367783/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (211986341/312500000) := cos_encl2 _ (1697/2048) (isub (6734367783/10000000000) (211986341/312500000) (imul_nn (6758946553/10000000000) (3379492071/5000000000) pt59.1 hd2.1 (by norm_num)) (imul_px (-2457877/1000000000) (2457877/1000000000) pt59.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3673682899/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (7392489197/10000000000) := sin_encl2 _ (1697/2048) (iadd (3673682899/5000000000) (7392489197/10000000000) (imul_nn (1842476751/2500000000) (7369947991/10000000000) pt59.2 hd2.1 (by norm_num)) (imul_px (-11270603/5000000000) (11270603/5000000000) pt59.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (446231439/1000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4519321087/10000000000) := imul_nn (446231439/1000000000) (4519321087/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (4868498007/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (984999557/2000000000) := imul_nn (4868498007/10000000000) (984999557/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (1446231439/1000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14519321087/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4868498007/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (984999557/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4406835/8388608) := rpow_mid 3 (by norm_num) rp175 rp176 h1 h2
  have hx3 : (1371161/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1382375/1048576) := imul_nn (1371161/1048576) (1382375/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2689/2048) (5607/1048576) (by norm_num) hx3
  have hc3 : (499574953/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2601321847/10000000000) := cos_encl2 _ (2689/2048) (isub (499574953/2000000000) (2601321847/10000000000) (imul_nn (31869751/125000000) (637404133/2500000000) pt60.1 hd3.1 (by norm_num)) (imul_px (-10341063/2000000000) (10341063/2000000000) pt60.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4827869983/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2420786273/2500000000) := sin_encl2 _ (2689/2048) (iadd (4827869983/5000000000) (2420786273/2500000000) (imul_nn (302167919/312500000) (193390233/200000000) pt60.2 hd3.1 (by norm_num)) (imul_px (-6816721/5000000000) (6816721/5000000000) pt60.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1301007507/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (273313431/2000000000) := imul_nn (1301007507/10000000000) (273313431/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (201166053/400000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (508690151/1000000000) := imul_nn (201166053/400000000) (508690151/1000000000) hp3 hs3 (by norm_num)
  have hS3 : (15763321897/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (7942944121/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2474412333/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2002379859/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7446471/16777216) := rpow_mid 4 (by norm_num) rp177 rp178 h1 h2
  have hx4 : (865367/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (872361/524288) := imul_nn (865367/524288) (872361/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1697/1024) (3497/524288) (by norm_num) hx4
  have hc4 : (-929677683/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-398378233/5000000000) := cos_encl2 _ (1697/1024) (isub (-929677683/10000000000) (-398378233/5000000000) (imul_py (-215806669/2500000000) (-863207473/10000000000) pt61.1 hd4.1 (by norm_num)) (imul_px (-66451007/10000000000) (66451007/10000000000) pt61.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9956692981/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9968430039/10000000000) := sin_encl2 _ (1697/1024) (iadd (9956692981/10000000000) (9968430039/10000000000) (imul_nn (4981225351/5000000000) (4981336159/5000000000) pt61.2 hd4.1 (by norm_num)) (imul_nx (-5757721/10000000000) (5757721/10000000000) pt61.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-412632103/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-349826199/10000000000) := imul_px (-412632103/10000000000) (-349826199/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1092903607/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2212215221/5000000000) := imul_nn (1092903607/2500000000) (2212215221/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (7675344897/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (15536062043/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (178365797/125000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14436329737/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3266911/8388608) := rpow_mid 5 (by norm_num) rp179 rp180 h1 h2
  have hx5 : (251165/131072) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (253155/131072) := imul_nn (251165/131072) (253155/131072) hT hL5 (by norm_num)
  have hd5 := dtrig _ (985/512) (995/131072) (by norm_num) hx5
  have hc5 : (-176433651/500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-3386111671/10000000000) := cos_encl2 _ (985/512) (isub (-176433651/500000000) (-3386111671/10000000000) (imul_py (-3457442157/10000000000) (-1728671267/5000000000) pt62.1 hd5.1 (by norm_num)) (imul_px (-71230863/10000000000) (71230863/10000000000) pt62.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (1169596417/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9409534303/10000000000) := sin_encl2 _ (985/512) (iadd (1169596417/1250000000) (9409534303/10000000000) (imul_nn (2345754409/2500000000) (9383288003/10000000000) pt62.2 hd5.1 (by norm_num)) (imul_nx (-262463/100000000) (262463/100000000) pt62.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-274845617/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1302229871/10000000000) := imul_px (-274845617/2000000000) (-1302229871/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (1799212241/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (458063351/1250000000) := imul_nn (1799212241/5000000000) (458063351/1250000000) hp5 hs5 (by norm_num)
  have hS5 : (13976461709/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (3558458043/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (8933844121/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (3620167309/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5871811/16777216) := rpow_mid 6 (by norm_num) rp181 rp182 h1 h2
  have hx6 : (559177/262144) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (563639/262144) := imul_nn (559177/262144) (563639/262144) hT hL6 (by norm_num)
  have hd6 := dtrig _ (2193/1024) (2231/262144) (by norm_num) hx6
  have hc6 : (-2737355879/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-5331288617/10000000000) := cos_encl2 _ (2193/1024) (isub (-2737355879/5000000000) (-5331288617/10000000000) (imul_py (-216123921/400000000) (-108058047/200000000) pt63.1 hd6.1 (by norm_num)) (imul_px (-71613733/10000000000) (71613733/10000000000) pt63.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (523023339/625000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (8460645263/10000000000) := sin_encl2 _ (2193/1024) (iadd (523023339/625000000) (8460645263/10000000000) (imul_nn (4207178487/5000000000) (8414661713/10000000000) pt63.2 hd6.1 (by norm_num)) (imul_nx (-919671/200000000) (919671/200000000) pt63.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-119754943/625000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-459986141/2500000000) := imul_px (-119754943/625000000) (-459986141/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (180506819/625000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (2961117621/10000000000) := imul_nn (180506819/625000000) (2961117621/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (12060382621/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1549235951/1250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (10377898673/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (10530977083/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1341175/4194304) := rpow_mid 7 (by norm_num) rp183 rp184 h1 h2
  have hx7 : (151837/65536) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (153059/65536) := imul_nn (151837/65536) (153059/65536) hT hL7 (by norm_num)
  have hd7 := dtrig _ (1191/512) (611/65536) (by norm_num) hx7
  have hc7 : (-6923494847/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-212107801/312500000) := cos_encl2 _ (1191/512) (isub (-6923494847/10000000000) (-212107801/312500000) (imul_py (-3427810607/5000000000) (-1371064653/2000000000) pt64.1 hd7.1 (by norm_num)) (imul_px (-67873633/10000000000) (67873633/10000000000) pt64.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (144318183/200000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (7344057111/10000000000) := sin_encl2 _ (1191/512) (iadd (144318183/200000000) (7344057111/10000000000) (imul_nn (7279824931/10000000000) (728014133/1000000000) pt64.2 hd7.1 (by norm_num)) (imul_nx (-63915781/10000000000) (63915781/10000000000) pt64.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1106931949/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-534403737/2500000000) := imul_px (-1106931949/5000000000) (-534403737/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (1136276223/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (587085831/2500000000) := imul_nn (1136276223/5000000000) (587085831/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (9846518723/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (512813633/500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (719635931/312500000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2341029749/1000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4881013/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4960961/16777216) := rpow_mid 8 (by norm_num) rp185 rp186 h1 h2
  have hx8 : (2595617/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2616543/1048576) := imul_nn (2595617/1048576) (2616543/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (2545/1024) (10463/1048576) (by norm_num) hx8
  have hc8 : (-3991897411/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7861636659/10000000000) := cos_encl2 _ (2545/1024) (isub (-3991897411/5000000000) (-7861636659/10000000000) (imul_py (-1584582591/2000000000) (-3961259263/5000000000) pt65.1 hd8.1 (by norm_num)) (imul_px (-60881867/10000000000) (60881867/10000000000) pt65.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (6022069279/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (1236097469/2000000000) := sin_encl2 _ (2545/1024) (iadd (6022069279/10000000000) (1236097469/2000000000) (imul_nn (6101126437/10000000000) (6101430187/10000000000) pt65.2 hd8.1 (by norm_num)) (imul_nx (-39528579/5000000000) (39528579/5000000000) pt65.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1180389367/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-35737409/156250000) := imul_px (-1180389367/5000000000) (-35737409/156250000) hp8 hc8 (by norm_num)
  have hi8 : (876003457/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1827547353/10000000000) := imul_nn (876003457/5000000000) (1827547353/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (7485739989/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1992269621/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (12390178353/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (25237844843/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (142229/524288) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4630135/16777216) := rpow_mid 9 (by norm_num) rp187 rp188 h1 h2
  have hx9 : (685787/262144) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (691237/262144) := imul_nn (685787/262144) (691237/262144) hT hL9 (by norm_num)
  have hd9 := dtrig _ (5379/2048) (2725/262144) (by norm_num) hx9
  have hc9 : (-8753508451/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8650616663/10000000000) := cos_encl2 _ (5379/2048) (isub (-8753508451/10000000000) (-8650616663/10000000000) (imul_py (-2175574411/2500000000) (-870182747/1000000000) pt66.1 hd9.1 (by norm_num)) (imul_px (-51210807/10000000000) (51210807/10000000000) pt66.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (4835733779/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (501692159/1000000000) := sin_encl2 _ (5379/2048) (iadd (4835733779/10000000000) (501692159/1000000000) (imul_nn (4926194599/10000000000) (492646077/1000000000) pt66.2 hd9.1 (by norm_num)) (imul_nx (-4523041/500000000) (4523041/500000000) pt66.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-1207885917/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-469348357/2000000000) := imul_px (-1207885917/5000000000) (-469348357/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (262367851/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1384557739/10000000000) := imul_nn (262367851/2000000000) (1384557739/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (1013993631/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (5622336699/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (26092195961/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (13311201291/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have e1 := imul_py (-232799879/1000000000) (-1029837281/5000000000) hM hS9 (by norm_num)
  have e2 := imul_nn (1941626301/625000000) (31946883099/10000000000) hT hI9 (by norm_num)
  have e3 := icmul (-10870973253/5000000000) (-4224135213/2000000000) (((9:ℕ)):ℝ) (by positivity) hr9 (by norm_num)
  have hPR : (1366421/1953125) ≤ PRe 9 σ t ∧ PRe 9 σ t ≤ (1095816559/1250000000) := iadd (1366421/1953125) (1095816559/1250000000) (iadd (14369011013/5000000000) (29887208537/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (3018215417/5000000000) (6746804039/10000000000) hT hS9 (by norm_num)
  have f2 := imul_py (-1102333857/1000000000) (-10599954609/10000000000) hM hI9 (by norm_num)
  have f3 := icmul (2361310659/2000000000) (12461019651/10000000000) (((9:ℕ)):ℝ) (by positivity) hi9 (by norm_num)
  have hPI : (130480181/312500000) ≤ PIm 9 σ t ∧ PIm 9 σ t ≤ (2981794657/5000000000) := isub (130480181/312500000) (2981794657/5000000000) (isub (16636385443/10000000000) (17770142609/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1366421/1953125)^2 ≤ PRe 9 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (130480181/312500000)^2 ≤ PIm 9 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 9 σ t (75/128) (19/32) (6/5) (4630135/16777216) (1366421/1953125) (130480181/312500000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp9.2 hdR hdI (by norm_num)

theorem cover (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (19/32)) (h3 : (189/160) ≤ t) (h4 : t ≤ (6/5)) : ZC σ t := by
  rcases le_total σ (37/64) with g1 | g1
  · 
    rcases le_total t (381/320) with g2 | g2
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
    rcases le_total t (381/320) with g5 | g5
    · 
      rcases le_total σ (75/128) with g6 | g6
      · 
        exact bx4 σ t g1 g6 h3 g5
      · 
        exact bx5 σ t g6 h2 h3 g5
    · 
      rcases le_total σ (75/128) with g7 | g7
      · 
        exact bx6 σ t g1 g7 g5 h4
      · 
        exact bx7 σ t g7 h2 g5 h4

theorem zeta_ne_zero_rect (s : ℂ) : (9/16) ≤ s.re → s.re ≤ (19/32) → (189/160) ≤ |s.im| → |s.im| ≤ (6/5) → riemannZeta s ≠ 0 := by
  intro h1 h2 h0 h3
  exact zeta_of_ZC s (by linarith) (by linarith) (cover s.re |s.im| h1 h2 h0 h3)

end RB_T120_c90
end EM

#print axioms EM.RB_T120_c90.zeta_ne_zero_rect
