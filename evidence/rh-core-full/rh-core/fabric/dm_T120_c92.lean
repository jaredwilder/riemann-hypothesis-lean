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

namespace RB_T120_c92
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

theorem pt0 : ((3711248627/5000000000) ≤ Real.cos (47/64) ∧ Real.cos (47/64) ≤ (1484499451/2000000000)) ∧ ((1675308451/2500000000) ≤ Real.sin (47/64) ∧ Real.sin (47/64) ≤ (1340246761/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (10645569/16777216) ≤ (((2:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (21/32) 21 32 (10645569/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (10878681/16777216) :=
  rpow_hi 2 (by norm_num) (5/8) 20 32 (10878681/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((989029329/2500000000) ≤ Real.cos (149/128) ∧ Real.cos (149/128) ≤ (3956117317/10000000000)) ∧ ((9184178557/10000000000) ≤ Real.sin (149/128) ∧ Real.sin (149/128) ≤ (4592089279/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (4079237/8388608) ≤ (((3:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (21/32) 21 32 (4079237/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (2110859/4194304) :=
  rpow_hi 3 (by norm_num) (5/8) 20 32 (2110859/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((509346549/5000000000) ≤ Real.cos (47/32) ∧ Real.cos (47/32) ≤ (1018693099/10000000000)) ∧ ((9947977903/10000000000) ≤ Real.sin (47/32) ∧ Real.sin (47/32) ≤ (621748619/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (1688721/4194304) ≤ (((4:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (21/32) 21 32 (1688721/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (7053953/16777216) :=
  rpow_hi 4 (by norm_num) (5/8) 20 32 (7053953/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((1467365429/2000000000) ≤ Real.cos (765/1024) ∧ Real.cos (765/1024) ≤ (3668413573/5000000000)) ∧ ((339746109/500000000) ≤ Real.sin (765/1024) ∧ Real.sin (765/1024) ≤ (6794922181/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt10 : ((3766951223/10000000000) ≤ Real.cos (1213/1024) ∧ Real.cos (1213/1024) ≤ (470868903/1250000000)) ∧ ((9263372953/10000000000) ≤ Real.sin (1213/1024) ∧ Real.sin (1213/1024) ≤ (4631686477/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt11 : ((380468973/5000000000) ≤ Real.cos (3061/2048) ∧ Real.cos (3061/2048) ≤ (760937947/10000000000)) ∧ ((9971006641/10000000000) ≤ Real.sin (3061/2048) ∧ Real.sin (3061/2048) ≤ (4985503321/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt12 : ((59038487/80000000) ≤ Real.cos (1517/2048) ∧ Real.cos (1517/2048) ≤ (1844952719/2500000000)) ∧ ((843526743/1250000000) ≤ Real.sin (1517/2048) ∧ Real.sin (1517/2048) ≤ (1349642789/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (651091/1048576) ≤ (((2:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (11/16) 22 32 (651091/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((2:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (5322787/8388608) :=
  rpow_hi 2 (by norm_num) (21/32) 21 32 (5322787/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((965434321/2500000000) ≤ Real.cos (2405/2048) ∧ Real.cos (2405/2048) ≤ (772347457/2000000000)) ∧ ((4612130341/5000000000) ≤ Real.sin (2405/2048) ∧ Real.sin (2405/2048) ≤ (9224260683/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (3941567/8388608) ≤ (((3:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (11/16) 22 32 (3941567/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((3:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (8158479/16777216) :=
  rpow_hi 3 (by norm_num) (21/32) 21 32 (8158479/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((55770107/625000000) ≤ Real.cos (1517/1024) ∧ Real.cos (1517/1024) ≤ (892321713/10000000000)) ∧ ((9960108531/10000000000) ≤ Real.sin (1517/1024) ∧ Real.sin (1517/1024) ≤ (2490027133/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (6468499/16777216) ≤ (((4:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (11/16) 22 32 (6468499/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((4:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (6754889/16777216) :=
  rpow_hi 4 (by norm_num) (21/32) 21 32 (6754889/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((7246610659/10000000000) ≤ Real.cos (1557/2048) ∧ Real.cos (1557/2048) ≤ (362330533/500000000)) ∧ ((861381829/1250000000) ≤ Real.sin (1557/2048) ∧ Real.sin (1557/2048) ≤ (6891054633/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt22 : ((3576200917/10000000000) ≤ Real.cos (617/512) ∧ Real.cos (617/512) ≤ (1788100459/5000000000)) ∧ ((4669335793/5000000000) ≤ Real.sin (617/512) ∧ Real.sin (617/512) ≤ (9338671587/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt23 : ((502673209/10000000000) ≤ Real.cos (1557/1024) ∧ Real.cos (1557/1024) ≤ (50267321/1000000000)) ∧ ((9987357991/10000000000) ≤ Real.sin (1557/1024) ∧ Real.sin (1557/1024) ≤ (1248419749/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt24 : ((-96559693/500000000) ≤ Real.cos (3615/2048) ∧ Real.cos (3615/2048) ≤ (-1931193859/10000000000)) ∧ ((490587633/500000000) ≤ Real.sin (3615/2048) ∧ Real.sin (3615/2048) ≤ (9811752661/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (729341/2097152) ≤ (((5:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (21/32) 21 32 (729341/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((5:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (383481/1048576) :=
  rpow_hi 5 (by norm_num) (5/8) 20 32 (383481/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((3577567339/5000000000) ≤ Real.cos (99/128) ∧ Real.cos (99/128) ≤ (7155134679/10000000000)) ∧ ((6985989387/10000000000) ≤ Real.sin (99/128) ∧ Real.sin (99/128) ≤ (1746497347/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt28 : ((3383946619/10000000000) ≤ Real.cos (1255/1024) ∧ Real.cos (1255/1024) ≤ (169197331/500000000)) ∧ ((2352510697/2500000000) ≤ Real.sin (1255/1024) ∧ Real.sin (1255/1024) ≤ (9410042789/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt29 : ((244071841/10000000000) ≤ Real.cos (3167/2048) ∧ Real.cos (3167/2048) ≤ (122035921/5000000000)) ∧ ((9997021003/10000000000) ≤ Real.sin (3167/2048) ∧ Real.sin (3167/2048) ≤ (2499255251/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt30 : ((-139206193/625000000) ≤ Real.cos (3677/2048) ∧ Real.cos (3677/2048) ≤ (-2227299087/10000000000)) ∧ ((4874400957/5000000000) ≤ Real.sin (3677/2048) ∧ Real.sin (3677/2048) ≤ (1949760383/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt31 : ((3601361457/5000000000) ≤ Real.cos (785/1024) ∧ Real.cos (785/1024) ≤ (1440544583/2000000000)) ∧ ((867114311/1250000000) ≤ Real.sin (785/1024) ∧ Real.sin (785/1024) ≤ (6936914489/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt32 : ((435032091/1250000000) ≤ Real.cos (2489/2048) ∧ Real.cos (2489/2048) ≤ (3480256729/10000000000)) ∧ ((9374850031/10000000000) ≤ Real.sin (2489/2048) ∧ Real.sin (2489/2048) ≤ (585928127/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt33 : ((370964069/10000000000) ≤ Real.cos (3141/2048) ∧ Real.cos (3141/2048) ≤ (37096407/1000000000)) ∧ ((4996558457/5000000000) ≤ Real.sin (3141/2048) ∧ Real.sin (3141/2048) ≤ (1998623383/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 2 (by norm_num) (3/4) 12 16 (4987895/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((2:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (10417461/16777216) :=
  rpow_hi 2 (by norm_num) (11/16) 11 16 (10417461/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp36 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 3 (by norm_num) (3/4) 12 16 (7360017/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp37 : (((3:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (7883139/16777216) :=
  rpow_hi 3 (by norm_num) (11/16) 11 16 (7883139/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 4 (by norm_num) (3/4) 12 16 (5931639/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp39 : (((4:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (808563/2097152) :=
  rpow_hi 4 (by norm_num) (11/16) 11 16 (808563/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (21/32)) (h3 : (21/20) ≤ t) (h4 : t ≤ (171/160)) : ZC σ t := by
  refine ⟨4, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (21/20) ≤ t ∧ t ≤ (171/160) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-11/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10645569/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (381579/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (388469/524288) := imul_nn (381579/524288) (388469/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (47/64) (3445/524288) (by norm_num) hx2
  have hc2 : (7378304443/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (746652983/1000000000) := cos_encl2 _ (47/64) (isub (7378304443/10000000000) (746652983/1000000000) (imul_nn (3711168509/5000000000) (1484499451/2000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-1761303/400000000) (1761303/400000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3326158637/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (675000567/1000000000) := sin_encl2 _ (47/64) (iadd (3326158637/5000000000) (675000567/1000000000) (imul_nn (6701089139/10000000000) (1340246761/2000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-9754373/2000000000) (9754373/2000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4681721273/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (96828933/200000000) := imul_nn (4681721273/10000000000) (96828933/200000000) hp2 hc2 (by norm_num)
  have hi2 : (1055266001/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2188419057/5000000000) := imul_nn (1055266001/2500000000) (2188419057/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (14681721273/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (296828933/200000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1055266001/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2188419057/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4079237/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2110859/4194304) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1209577/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1231639/1048576) := imul_nn (1209577/1048576) (1231639/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (149/128) (11031/1048576) (by norm_num) hx3
  have hc3 : (482410127/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (810546941/2000000000) := cos_encl2 _ (149/128) (isub (482410127/1250000000) (810546941/2000000000) (imul_nn (988974601/2500000000) (3956117317/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-24154347/2500000000) (24154347/2500000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9142052069/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9225796839/10000000000) := sin_encl2 _ (149/128) (iadd (9142052069/10000000000) (9225796839/10000000000) (imul_nn (183673407/200000000) (4592089279/5000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-41618281/10000000000) (41618281/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (234587817/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (254951463/1250000000) := imul_nn (234587817/1250000000) (254951463/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (555703/1250000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1160762089/2500000000) := imul_nn (555703/1250000) (1160762089/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (16558423809/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8440529177/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2166672001/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (901988647/1000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1688721/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7053953/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (381579/262144) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (388469/262144) := imul_nn (381579/262144) (388469/262144) hT hL4 (by norm_num)
  have hd4 := dtrig _ (47/32) (3445/262144) (by norm_num) hx4
  have hc4 : (443936233/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (229885153/2000000000) := cos_encl2 _ (47/32) (isub (443936233/5000000000) (229885153/2000000000) (imul_nn (254651283/2500000000) (1018693099/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-65366333/5000000000) (65366333/5000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (1241716449/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4980682597/5000000000) := sin_encl2 _ (47/32) (iadd (1241716449/1250000000) (4980682597/5000000000) (imul_nn (4973559441/5000000000) (621748619/625000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-1338729/1000000000) (1338729/1000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (357477397/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (241637091/5000000000) := imul_nn (357477397/10000000000) (241637091/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (3999543463/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (523529961/1250000000) := imul_nn (3999543463/10000000000) (523529961/1250000000) hp4 hs4 (by norm_num)
  have hS4 : (8457950603/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2170541567/1250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (12666231467/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (6604063079/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have e1 := imul_py (-6511624701/10000000000) (-5814841039/10000000000) hM hS4 (by norm_num)
  have e2 := imul_nn (2597567/1953125) (55141347/39062500) hT hI4 (by norm_num)
  have e3 := icmul (357477397/2500000000) (241637091/1250000000) (((4:ℕ)):ℝ) (by positivity) hr4 (by norm_num)
  have hPR : (8217827927/10000000000) ≤ PRe 4 σ t ∧ PRe 4 σ t ≤ (10234440521/10000000000) := iadd (8217827927/10000000000) (10234440521/10000000000) (iadd (6787918339/10000000000) (8301343793/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (8880848133/5000000000) (9279065199/5000000000) hT hS4 (by norm_num)
  have f2 := imul_py (-495304731/1000000000) (-2177008533/5000000000) hM hI4 (by norm_num)
  have f3 := icmul (3999543463/2500000000) (523529961/312500000) (((4:ℕ)):ℝ) (by positivity) hi4 (by norm_num)
  have hPI : (268137729/500000000) ≤ PIm 4 σ t ∧ PIm 4 σ t ≤ (469562741/625000000) := isub (268137729/500000000) (469562741/625000000) (isub (5528928333/2500000000) (5877794427/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (8217827927/10000000000)^2 ≤ PRe 4 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (268137729/500000000)^2 ≤ PIm 4 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 4 σ t (5/8) (21/32) (171/160) (7053953/16777216) (8217827927/10000000000) (268137729/500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp4.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx1 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (21/32)) (h3 : (171/160) ≤ t) (h4 : t ≤ (87/80)) : ZC σ t := by
  refine ⟨4, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (171/160) ≤ t ∧ t ≤ (87/80) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-11/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10645569/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (776305/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (790415/1048576) := imul_nn (776305/1048576) (790415/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (765/1024) (7055/1048576) (by norm_num) hx2
  have hc2 : (3645471837/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3691272277/5000000000) := cos_encl2 _ (765/1024) (isub (3645471837/5000000000) (3691272277/5000000000) (imul_nn (3668330541/5000000000) (3668413573/5000000000) pt9.1 hd2.1 (by norm_num)) (imul_px (-1428669/312500000) (1428669/312500000) pt9.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (421587809/625000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6844285619/10000000000) := sin_encl2 _ (765/1024) (iadd (421587809/625000000) (6844285619/10000000000) (imul_nn (3397384191/5000000000) (6794922181/10000000000) pt9.2 hd2.1 (by norm_num)) (imul_px (-24681719/5000000000) (24681719/5000000000) pt9.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4626288649/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (191479557/400000000) := imul_nn (4626288649/10000000000) (191479557/400000000) hp2 hc2 (by norm_num)
  have hi2 : (4280130491/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4437971111/10000000000) := imul_nn (4280130491/10000000000) (4437971111/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (14626288649/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (591479557/400000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4280130491/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4437971111/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4079237/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2110859/4194304) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (153897/131072) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (156631/131072) := imul_nn (153897/131072) (156631/131072) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1213/1024) (1367/131072) (by norm_num) hx3
  have hc3 : (1835067547/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3863562483/10000000000) := cos_encl2 _ (1213/1024) (isub (1835067547/5000000000) (3863562483/10000000000) (imul_nn (3766746353/10000000000) (470868903/1250000000) pt10.1 hd3.1 (by norm_num)) (imul_px (-96611259/10000000000) (96611259/10000000000) pt10.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (461179109/500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9302659929/10000000000) := sin_encl2 _ (1213/1024) (iadd (461179109/500000000) (9302659929/10000000000) (imul_nn (1852573831/2000000000) (4631686477/5000000000) pt10.2 hd3.1 (by norm_num)) (imul_px (-1571479/400000000) (1571479/400000000) pt10.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (17847241/100000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (972203689/5000000000) := imul_nn (17847241/100000000) (972203689/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (2242635351/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (468173109/1000000000) := imul_nn (2242635351/5000000000) (468173109/1000000000) hp3 hs3 (by norm_num)
  have hS3 : (16411012749/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16731396303/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (8765401193/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9119702201/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1688721/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7053953/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (388393/262144) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (395223/262144) := imul_nn (388393/262144) (395223/262144) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3061/2048) (3415/262144) (by norm_num) hx4
  have hc4 : (630979167/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (890832157/10000000000) := cos_encl2 _ (3061/2048) (isub (630979167/10000000000) (890832157/10000000000) (imul_nn (760873377/10000000000) (760937947/10000000000) pt11.1 hd4.1 (by norm_num)) (imul_px (-12989421/1000000000) (12989421/1000000000) pt11.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9960247677/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9980919527/10000000000) := sin_encl2 _ (3061/2048) (iadd (9960247677/10000000000) (9980919527/10000000000) (imul_nn (4985080281/5000000000) (4985503321/5000000000) pt11.2 hd4.1 (by norm_num)) (imul_px (-1982577/2000000000) (1982577/2000000000) pt11.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (50809277/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (187274461/5000000000) := imul_nn (50809277/2000000000) (187274461/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (802043887/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (167858451/400000000) := imul_nn (802043887/2000000000) (167858451/400000000) hp4 hs4 (by norm_num)
  have hS4 : (8332529567/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (684237809/400000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3193905157/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3329040869/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have e1 := imul_py (-320736473/500000000) (-5728614077/10000000000) hM hS4 (by norm_num)
  have e2 := imul_nn (6826972273/5000000000) (14481327781/10000000000) hT hI4 (by norm_num)
  have e3 := icmul (50809277/500000000) (187274461/1250000000) (((4:ℕ)):ℝ) (by positivity) hr4 (by norm_num)
  have hPR : (4127700313/5000000000) ≤ PRe 4 σ t ∧ PRe 4 σ t ≤ (640681837/625000000) := iadd (4127700313/5000000000) (640681837/625000000) (iadd (3619607543/5000000000) (1094089213/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (17810781949/10000000000) (18602715433/10000000000) hT hS4 (by norm_num)
  have f2 := imul_py (-624195163/1250000000) (-439161959/1000000000) hM hI4 (by norm_num)
  have f3 := icmul (802043887/500000000) (167858451/100000000) (((4:ℕ)):ℝ) (by positivity) hi4 (by norm_num)
  have hPI : (5416556439/10000000000) ≤ PIm 4 σ t ∧ PIm 4 σ t ≤ (7555398997/10000000000) := isub (5416556439/10000000000) (7555398997/10000000000) (isub (22202401539/10000000000) (23596276737/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (4127700313/5000000000)^2 ≤ PRe 4 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (5416556439/10000000000)^2 ≤ PIm 4 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 4 σ t (5/8) (21/32) (87/80) (7053953/16777216) (4127700313/5000000000) (5416556439/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp4.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx2 (σ t : ℝ) (h1 : (21/32) ≤ σ) (h2 : σ ≤ (11/16)) (h3 : (21/20) ≤ t) (h4 : t ≤ (87/80)) : ZC σ t := by
  refine ⟨4, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (21/20) ≤ t ∧ t ≤ (87/80) := ⟨h3, h4⟩
  have hM : (-11/32) ≤ σ - 1 ∧ σ - 1 ≤ (-5/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (651091/1048576) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5322787/8388608) := rpow_mid 2 (by norm_num) rp13 rp14 h1 h2
  have hx2 : (762993/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (790415/1048576) := imul_nn (762993/1048576) (790415/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1517/2048) (13711/1048576) (by norm_num) hx2
  have hc2 : (1458188299/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1493609873/2000000000) := cos_encl2 _ (1517/2048) (isub (1458188299/2000000000) (1493609873/2000000000) (imul_nn (461198749/625000000) (1844952719/2500000000) pt12.1 hd2.1 (by norm_num)) (imul_px (-88238489/10000000000) (88238489/10000000000) pt12.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3325569953/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6844711087/10000000000) := sin_encl2 _ (1517/2048) (iadd (3325569953/5000000000) (6844711087/10000000000) (imul_nn (843454631/1250000000) (1349642789/2000000000) pt12.2 hd2.1 (by norm_num)) (imul_px (-48248571/5000000000) (48248571/5000000000) pt12.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4527155293/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (37020851/78125000) := imul_nn (4527155293/10000000000) (37020851/78125000) hp2 hc2 (by norm_num)
  have hi2 : (4129884083/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2171572399/5000000000) := imul_nn (4129884083/10000000000) (2171572399/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (14527155293/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (115145851/78125000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4129884083/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2171572399/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (3941567/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8158479/16777216) := rpow_mid 3 (by norm_num) rp16 rp17 h1 h2
  have hx3 : (1209577/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1253143/1048576) := imul_nn (1209577/1048576) (1253143/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2405/2048) (21783/1048576) (by norm_num) hx3
  have hc3 : (1834640127/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (50667013/125000000) := cos_encl2 _ (2405/2048) (isub (1834640127/5000000000) (50667013/125000000) (imul_nn (3860904009/10000000000) (772347457/2000000000) pt15.1 hd3.1 (by norm_num)) (imul_px (-38324751/2000000000) (38324751/2000000000) pt15.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9142046999/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (465224199/500000000) := sin_encl2 _ (2405/2048) (iadd (9142046999/10000000000) (465224199/500000000) (imul_nn (1152783787/1250000000) (9224260683/10000000000) pt15.2 hd3.1 (by norm_num)) (imul_px (-80223297/10000000000) (80223297/10000000000) pt15.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (3367363/19531250) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1971081551/10000000000) := imul_nn (3367363/19531250) (1971081551/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2147793219/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2262307321/5000000000) := imul_nn (2147793219/5000000000) (2262307321/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (16251245149/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16709750479/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (8425470521/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (110846993/125000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6468499/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (6754889/16777216) := rpow_mid 4 (by norm_num) rp19 rp20 h1 h2
  have hx4 : (1525987/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1580829/1048576) := imul_nn (1525987/1048576) (1580829/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1517/1024) (27421/1048576) (by norm_num) hx4
  have hc4 : (126310551/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (576392779/5000000000) := cos_encl2 _ (1517/1024) (isub (126310551/2000000000) (576392779/5000000000) (imul_nn (4460083/50000000) (892321713/10000000000) pt18.1 hd4.1 (by norm_num)) (imul_px (-52092769/2000000000) (52092769/2000000000) pt18.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9933368033/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9983443373/10000000000) := sin_encl2 _ (1517/1024) (iadd (9933368033/10000000000) (9983443373/10000000000) (imul_nn (4978351437/5000000000) (2490027133/2500000000) pt18.2 hd4.1 (by norm_num)) (imul_px (-23334841/10000000000) (23334841/10000000000) pt18.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (243496797/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (464137703/10000000000) := imul_nn (243496797/10000000000) (464137703/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (957458931/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4019561519/10000000000) := imul_nn (957458931/2500000000) (4019561519/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (8247370973/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (8586944091/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2451061249/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (12887320959/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have e1 := imul_py (-5903524063/10000000000) (-2577303429/5000000000) hM hS4 (by norm_num)
  have e2 := imul_nn (12868071557/10000000000) (14014961543/10000000000) hT hI4 (by norm_num)
  have e3 := icmul (243496797/2500000000) (464137703/2500000000) (((4:ℕ)):ℝ) (by positivity) hr4 (by norm_num)
  have hPR : (3969267341/5000000000) ≤ PRe 4 σ t ∧ PRe 4 σ t ≤ (10716905497/10000000000) := iadd (3969267341/5000000000) (10716905497/10000000000) (iadd (3482273747/5000000000) (1772070937/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (17319479043/10000000000) (9338301699/5000000000) hT hS4 (by norm_num)
  have f2 := imul_py (-221500829/500000000) (-3829783201/10000000000) hM hI4 (by norm_num)
  have f3 := icmul (957458931/625000000) (4019561519/2500000000) (((4:ℕ)):ℝ) (by positivity) hi4 (by norm_num)
  have hPI : (633877021/1250000000) ≤ PIm 4 σ t ∧ PIm 4 σ t ≤ (3893638541/5000000000) := isub (633877021/1250000000) (3893638541/5000000000) (isub (5287315561/2500000000) (11553309989/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3969267341/5000000000)^2 ≤ PRe 4 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (633877021/1250000000)^2 ≤ PIm 4 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 4 σ t (21/32) (11/16) (87/80) (6754889/16777216) (3969267341/5000000000) (633877021/1250000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp4.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx3 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (21/32)) (h3 : (87/80) ≤ t) (h4 : t ≤ (177/160)) : ZC σ t := by
  refine ⟨5, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (87/80) ≤ t ∧ t ≤ (177/160) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-11/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10645569/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (395163/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (402021/524288) := imul_nn (395163/524288) (402021/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1557/2048) (3429/524288) (by norm_num) hx2
  have hc2 : (1440277223/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1458336043/2000000000) := cos_encl2 _ (1557/2048) (isub (1440277223/2000000000) (1458336043/2000000000) (imul_nn (724645567/1000000000) (362330533/500000000) pt21.1 hd2.1 (by norm_num)) (imul_px (-9013911/2000000000) (9013911/2000000000) pt21.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (27374049/40000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (693844963/1000000000) := sin_encl2 _ (1557/2048) (iadd (27374049/40000000) (693844963/1000000000) (imul_nn (6890907247/10000000000) (6891054633/10000000000) pt21.2 hd2.1 (by norm_num)) (imul_px (-47394997/10000000000) (47394997/10000000000) pt21.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4569462107/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2364035339/5000000000) := imul_nn (4569462107/10000000000) (2364035339/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (868476413/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4499028931/10000000000) := imul_nn (868476413/2000000000) (4499028931/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (14569462107/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7364035339/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (868476413/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4499028931/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4079237/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2110859/4194304) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (156597/131072) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (159307/131072) := imul_nn (156597/131072) (159307/131072) hT hL3 (by norm_num)
  have hd3 := dtrig _ (617/512) (1355/131072) (by norm_num) hx3
  have hc3 : (139178729/400000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1836371257/5000000000) := cos_encl2 _ (617/512) (isub (139178729/400000000) (1836371257/5000000000) (imul_nn (3576009821/10000000000) (1788100459/5000000000) pt22.1 hd3.1 (by norm_num)) (imul_px (-24135399/2500000000) (24135399/2500000000) pt22.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4650601207/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9375641743/10000000000) := sin_encl2 _ (617/512) (iadd (4650601207/5000000000) (9375641743/10000000000) (imul_nn (933817257/1000000000) (9338671587/10000000000) pt22.2 hd3.1 (by norm_num)) (imul_px (-9242539/2500000000) (9242539/2500000000) pt22.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (846003027/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1848373793/10000000000) := imul_nn (846003027/5000000000) (1848373793/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2261508049/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2359230251/5000000000) := imul_nn (2261508049/5000000000) (2359230251/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (16261468161/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16576444471/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (8865398163/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9217489433/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1688721/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7053953/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (395163/262144) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (402021/262144) := imul_nn (395163/262144) (402021/262144) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1557/1024) (3429/262144) (by norm_num) hx4
  have hc4 : (371989599/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (126662763/2000000000) := cos_encl2 _ (1557/1024) (isub (371989599/10000000000) (126662763/2000000000) (imul_nn (125657551/2500000000) (50267321/1000000000) pt23.1 hd4.1 (by norm_num)) (imul_px (-26128121/2000000000) (26128121/2000000000) pt23.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (1247491037/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4996966629/5000000000) := sin_encl2 _ (1557/1024) (iadd (1247491037/1250000000) (4996966629/5000000000) (imul_nn (4993251781/5000000000) (1248419749/1250000000) pt23.2 hd4.1 (by norm_num)) (imul_px (-3287633/5000000000) (3287633/5000000000) pt23.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (149771367/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (266275757/10000000000) := imul_nn (149771367/10000000000) (266275757/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (2009071647/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4201932877/10000000000) := imul_nn (2009071647/5000000000) (4201932877/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2051404941/1250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4210680057/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (12883541457/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1341942231/1000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (729341/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (383481/1048576) := rpow_mid 5 (by norm_num) rp25 rp26 h1 h2
  have hx5 : (114677/65536) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (116683/65536) := imul_nn (114677/65536) (116683/65536) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3615/2048) (1003/65536) (by norm_num) hx5
  have hc5 : (-2081358471/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-445200769/2500000000) := cos_encl2 _ (3615/2048) (isub (-2081358471/10000000000) (-445200769/2500000000) (imul_py (-96559693/500000000) (-1930967687/10000000000) pt24.1 hd5.1 (by norm_num)) (imul_px (-150164611/10000000000) (150164611/10000000000) pt24.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4890523737/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1230163593/1250000000) := sin_encl2 _ (3615/2048) (iadd (4890523737/5000000000) (1230163593/1250000000) (imul_nn (9810603557/10000000000) (9811752661/10000000000) pt24.2 hd5.1 (by norm_num)) (imul_nx (-29556083/10000000000) (29556083/10000000000) pt24.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-152237211/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-123864431/2000000000) := imul_px (-152237211/2000000000) (-123864431/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (3401622269/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1799561939/5000000000) := imul_nn (3401622269/10000000000) (1799561939/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (15650053473/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (16223398073/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (8142581863/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (4254636547/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have e1 := imul_py (-3041887139/5000000000) (-5379705881/10000000000) hM hS5 (by norm_num)
  have e2 := imul_nn (553441111/312500000) (18826766721/10000000000) hT hI5 (by norm_num)
  have e3 := icmul (-152237211/400000000) (-123864431/400000000) (((5:ℕ)):ℝ) (by positivity) hr5 (by norm_num)
  have hPR : (7820410999/10000000000) ≤ PRe 5 σ t ∧ PRe 5 σ t ≤ (2070090013/2000000000) := iadd (7820410999/10000000000) (2070090013/2000000000) (iadd (5813170637/5000000000) (336176521/250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (17019433151/10000000000) (17947134119/10000000000) hT hS5 (by norm_num)
  have f2 := imul_py (-6381954821/10000000000) (-559802503/1000000000) hM hI5 (by norm_num)
  have f3 := icmul (3401622269/2000000000) (1799561939/1000000000) (((5:ℕ)):ℝ) (by positivity) hi5 (by norm_num)
  have hPI : (4621838791/10000000000) ≤ PIm 5 σ t ∧ PIm 5 σ t ≤ (1464195519/2000000000) := isub (4621838791/10000000000) (1464195519/2000000000) (isub (22617458181/10000000000) (1216454447/500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7820410999/10000000000)^2 ≤ PRe 5 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (4621838791/10000000000)^2 ≤ PIm 5 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 5 σ t (5/8) (21/32) (177/160) (383481/1048576) (7820410999/10000000000) (4621838791/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp5.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx4 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (21/32)) (h3 : (177/160) ≤ t) (h4 : t ≤ (9/8)) : ZC σ t := by
  refine ⟨5, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (177/160) ≤ t ∧ t ≤ (9/8) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-11/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10645569/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (804041/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (817975/1048576) := imul_nn (804041/1048576) (817975/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (99/128) (6967/1048576) (by norm_num) hx2
  have hc2 : (7108560089/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1800387833/2500000000) := cos_encl2 _ (99/128) (isub (7108560089/10000000000) (1800387833/2500000000) (imul_nn (3577488371/5000000000) (7155134679/10000000000) pt27.1 hd2.1 (by norm_num)) (imul_px (-46416653/10000000000) (46416653/10000000000) pt27.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (216821709/312500000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1406705977/2000000000) := sin_encl2 _ (99/128) (iadd (216821709/312500000) (1406705977/2000000000) (imul_nn (1397167037/2000000000) (1746497347/2500000000) pt27.2 hd2.1 (by norm_num)) (imul_px (-47540497/10000000000) (47540497/10000000000) pt27.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (112764041/250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (933925863/2000000000) := imul_nn (112764041/250000000) (933925863/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (176100957/400000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2280340431/5000000000) := imul_nn (176100957/400000000) (2280340431/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (362764041/250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (2933925863/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (176100957/400000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2280340431/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4079237/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2110859/4194304) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (159283/131072) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (161997/131072) := imul_nn (159283/131072) (161997/131072) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1255/1024) (1357/131072) (by norm_num) hx3
  have hc3 : (3286342257/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (27850957/80000000) := cos_encl2 _ (1255/1024) (isub (3286342257/10000000000) (27850957/80000000) (imul_nn (1691882631/5000000000) (169197331/500000000) pt28.1 hd3.1 (by norm_num)) (imul_px (-19484601/2000000000) (19484601/2000000000) pt28.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4687252087/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (295158659/312500000) := sin_encl2 _ (1255/1024) (iadd (4687252087/5000000000) (295158659/312500000) (imul_nn (9409538473/10000000000) (9410042789/10000000000) pt28.2 hd3.1 (by norm_num)) (imul_px (-35034299/10000000000) (35034299/10000000000) pt28.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1598092189/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1752061941/10000000000) := imul_nn (1598092189/10000000000) (1752061941/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2279330747/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (4753405089/10000000000) := imul_nn (2279330747/5000000000) (4753405089/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (16108653829/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (2052711407/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (8961185419/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9314085951/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1688721/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7053953/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (401917/262144) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (408835/262144) := imul_nn (401917/262144) (408835/262144) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3167/2048) (3459/262144) (by norm_num) hx4
  have hc4 : (56069761/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (375982913/10000000000) := cos_encl2 _ (3167/2048) (isub (56069761/5000000000) (375982913/10000000000) (imul_nn (244050593/10000000000) (122035921/5000000000) pt29.1 hd4.1 (by norm_num)) (imul_px (-131911071/10000000000) (131911071/10000000000) pt29.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9992930179/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (5000120771/5000000000) := sin_encl2 _ (3167/2048) (iadd (9992930179/10000000000) (5000120771/5000000000) (imul_nn (9996150717/10000000000) (2499255251/2500000000) pt29.2 hd4.1 (by norm_num)) (imul_px (-1610269/5000000000) (1610269/5000000000) pt29.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (4514989/1000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (158081401/10000000000) := imul_nn (4514989/1000000000) (158081401/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (125730567/312500000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (840917037/2000000000) := imul_nn (125730567/312500000) (840917037/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (16153803719/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (16579772657/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (12984563563/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (422458473/312500000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (729341/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (383481/1048576) := rpow_mid 5 (by norm_num) rp25 rp26 h1 h2
  have hx5 : (1866677/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1898571/1048576) := imul_nn (1866677/1048576) (1898571/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3677/2048) (15947/1048576) (by norm_num) hx5
  have hc5 : (-1900449/8000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-519694837/2500000000) := cos_encl2 _ (3677/2048) (isub (-1900449/8000000) (-519694837/2500000000) (imul_py (-139206193/625000000) (-222704151/1000000000) pt30.1 hd5.1 (by norm_num)) (imul_px (-74131081/5000000000) (74131081/5000000000) pt30.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9713801201/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1222834403/1250000000) := sin_encl2 _ (3677/2048) (iadd (9713801201/10000000000) (1222834403/1250000000) (imul_nn (974767451/1000000000) (1949760383/2000000000) pt30.2 hd5.1 (by norm_num)) (imul_nx (-33873309/10000000000) (33873309/10000000000) pt30.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-108597589/1250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-90368927/1250000000) := imul_px (-108597589/1250000000) (-90368927/1250000000) hp5 hc5 (by norm_num)
  have hi5 : (3378235569/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1788840331/5000000000) := imul_nn (3378235569/10000000000) (1788840331/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (15285023007/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (15856821241/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (4090699783/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (8548175899/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have e1 := imul_py (-2973153983/5000000000) (-2627113329/5000000000) hM hS5 (by norm_num)
  have e2 := imul_nn (18101346539/10000000000) (19233395773/10000000000) hT hI5 (by norm_num)
  have e3 := icmul (-108597589/250000000) (-90368927/250000000) (((5:ℕ)):ℝ) (by positivity) hr5 (by norm_num)
  have hPR : (7811135013/10000000000) ≤ PRe 5 σ t ∧ PRe 5 σ t ≤ (2072882407/2000000000) := iadd (7811135013/10000000000) (2072882407/2000000000) (iadd (12155038573/10000000000) (2795833823/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (16909056701/10000000000) (17838923897/10000000000) hT hS5 (by norm_num)
  have f2 := imul_py (-256445277/400000000) (-5624712201/10000000000) hM hI5 (by norm_num)
  have f3 := icmul (3378235569/2000000000) (1788840331/1000000000) (((5:ℕ)):ℝ) (by positivity) hi5 (by norm_num)
  have hPI : (580670699/1250000000) ≤ PIm 5 σ t ∧ PIm 5 σ t ≤ (7358877977/10000000000) := isub (580670699/1250000000) (7358877977/10000000000) (isub (11266884451/5000000000) (12125027911/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7811135013/10000000000)^2 ≤ PRe 5 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (580670699/1250000000)^2 ≤ PIm 5 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 5 σ t (5/8) (21/32) (9/8) (383481/1048576) (7811135013/10000000000) (580670699/1250000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp5.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx5 (σ t : ℝ) (h1 : (21/32) ≤ σ) (h2 : σ ≤ (11/16)) (h3 : (87/80) ≤ t) (h4 : t ≤ (9/8)) : ZC σ t := by
  refine ⟨4, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (87/80) ≤ t ∧ t ≤ (9/8) := ⟨h3, h4⟩
  have hM : (-11/32) ≤ σ - 1 ∧ σ - 1 ≤ (-5/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (651091/1048576) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5322787/8388608) := rpow_mid 2 (by norm_num) rp13 rp14 h1 h2
  have hx2 : (395005/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (408835/524288) := imul_nn (395005/524288) (408835/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (785/1024) (6915/524288) (by norm_num) hx2
  have hc2 : (888825409/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7294216071/10000000000) := cos_encl2 _ (785/1024) (isub (888825409/1250000000) (7294216071/10000000000) (imul_nn (1800524107/2500000000) (1440544583/2000000000) pt31.1 hd2.1 (by norm_num)) (imul_px (-22873289/2500000000) (22873289/2500000000) pt31.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6841312133/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (7031913477/10000000000) := sin_encl2 _ (785/1024) (iadd (6841312133/10000000000) (7031913477/10000000000) (imul_nn (6936311121/10000000000) (6936914489/10000000000) pt31.2 hd2.1 (by norm_num)) (imul_px (-23749747/2500000000) (23749747/2500000000) pt31.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4415178103/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4628367243/10000000000) := imul_nn (4415178103/10000000000) (4628367243/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (4247967489/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4461929517/10000000000) := imul_nn (4247967489/10000000000) (4461929517/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (14415178103/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14628367243/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4247967489/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4461929517/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (3941567/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8158479/16777216) := rpow_mid 3 (by norm_num) rp16 rp17 h1 h2
  have hx3 : (156595/131072) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (161997/131072) := imul_nn (156595/131072) (161997/131072) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2489/2048) (2701/131072) (by norm_num) hx3
  have hc3 : (32863303/100000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1836722107/5000000000) := cos_encl2 _ (2489/2048) (isub (32863303/100000000) (1836722107/5000000000) (imul_nn (695903557/2000000000) (3480256729/10000000000) pt32.1 hd3.1 (by norm_num)) (imul_px (-38637497/2000000000) (38637497/2000000000) pt32.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (2325285473/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (590410479/625000000) := sin_encl2 _ (2489/2048) (iadd (2325285473/2500000000) (590410479/625000000) (imul_nn (2343214881/2500000000) (585928127/625000000) pt32.2 hd3.1 (by norm_num)) (imul_px (-280147/39062500) (280147/39062500) pt32.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (96509539/625000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (357266873/2000000000) := imul_nn (96509539/625000000) (357266873/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (4370340579/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (4593707557/10000000000) := imul_nn (4370340579/10000000000) (4593707557/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (15959330727/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (2051837701/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2154577017/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4527818537/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6468499/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (6754889/16777216) := rpow_mid 4 (by norm_num) rp19 rp20 h1 h2
  have hx4 : (395207/262144) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (408889/262144) := imul_nn (395207/262144) (408889/262144) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3141/2048) (6841/262144) (by norm_num) hx4
  have hc4 : (22010787/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (631747887/10000000000) := cos_encl2 _ (3141/2048) (isub (22010787/2000000000) (631747887/10000000000) (imul_nn (46354719/1250000000) (37096407/1000000000) pt33.1 hd4.1 (by norm_num)) (imul_px (-260783817/10000000000) (260783817/10000000000) pt33.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (1996006671/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (10002797721/10000000000) := sin_encl2 _ (3141/2048) (iadd (1996006671/2000000000) (10002797721/10000000000) (imul_nn (9989714161/10000000000) (1998623383/2000000000) pt33.2 hd4.1 (by norm_num)) (imul_px (-4840403/5000000000) (4840403/5000000000) pt33.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (42431579/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (127178039/5000000000) := imul_nn (42431579/10000000000) (127178039/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (3847827659/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (201367701/500000000) := imul_nn (3847827659/10000000000) (201367701/500000000) hp4 hs4 (by norm_num)
  have hS4 : (8000881153/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (8334528843/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (12466135727/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (6541495547/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have e1 := imul_py (-286499429/500000000) (-15626721/31250000) hM hS4 (by norm_num)
  have e2 := imul_nn (13556922603/10000000000) (14718364981/10000000000) hT hI4 (by norm_num)
  have e3 := icmul (42431579/2500000000) (127178039/1250000000) (((4:ℕ)):ℝ) (by positivity) hr4 (by norm_num)
  have hPR : (7996660339/10000000000) ≤ PRe 4 σ t ∧ PRe 4 σ t ≤ (10735238573/10000000000) := iadd (7996660339/10000000000) (10735238573/10000000000) (iadd (7826934023/10000000000) (9717814261/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (17401916507/10000000000) (18752689897/10000000000) hT hS4 (by norm_num)
  have f2 := imul_py (-4497278189/10000000000) (-1947833707/5000000000) hM hI4 (by norm_num)
  have f3 := icmul (3847827659/2500000000) (201367701/125000000) (((4:ℕ)):ℝ) (by positivity) hi4 (by norm_num)
  have hPI : (5188167841/10000000000) ≤ PIm 4 σ t ∧ PIm 4 σ t ≤ (157173149/200000000) := isub (5188167841/10000000000) (157173149/200000000) (isub (21297583921/10000000000) (11624984043/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7996660339/10000000000)^2 ≤ PRe 4 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (5188167841/10000000000)^2 ≤ PIm 4 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 4 σ t (21/32) (11/16) (9/8) (6754889/16777216) (7996660339/10000000000) (5188167841/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp4.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx6 (σ t : ℝ) (h1 : (11/16) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (21/20) ≤ t) (h4 : t ≤ (87/80)) : ZC σ t := by
  refine ⟨4, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (21/20) ≤ t ∧ t ≤ (87/80) := ⟨h3, h4⟩
  have hM : (-5/16) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10417461/16777216) := rpow_mid 2 (by norm_num) rp34 rp35 h1 h2
  have hx2 : (762993/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (790415/1048576) := imul_nn (762993/1048576) (790415/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1517/2048) (13711/1048576) (by norm_num) hx2
  have hc2 : (1458188299/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1493609873/2000000000) := cos_encl2 _ (1517/2048) (isub (1458188299/2000000000) (1493609873/2000000000) (imul_nn (461198749/625000000) (1844952719/2500000000) pt12.1 hd2.1 (by norm_num)) (imul_px (-88238489/10000000000) (88238489/10000000000) pt12.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3325569953/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6844711087/10000000000) := sin_encl2 _ (1517/2048) (iadd (3325569953/5000000000) (6844711087/10000000000) (imul_nn (843454631/1250000000) (1349642789/2000000000) pt12.2 hd2.1 (by norm_num)) (imul_px (-48248571/5000000000) (48248571/5000000000) pt12.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2167609371/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (463712889/1000000000) := imul_nn (2167609371/5000000000) (463712889/1000000000) hp2 hc2 (by norm_num)
  have hi2 : (395479053/1000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2125040019/5000000000) := imul_nn (395479053/1000000000) (2125040019/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (7167609371/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1463712889/1000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (395479053/1000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2125040019/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7883139/16777216) := rpow_mid 3 (by norm_num) rp36 rp37 h1 h2
  have hx3 : (1209577/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1253143/1048576) := imul_nn (1209577/1048576) (1253143/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2405/2048) (21783/1048576) (by norm_num) hx3
  have hc3 : (1834640127/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (50667013/125000000) := cos_encl2 _ (2405/2048) (isub (1834640127/5000000000) (50667013/125000000) (imul_nn (3860904009/10000000000) (772347457/2000000000) pt15.1 hd3.1 (by norm_num)) (imul_px (-38324751/2000000000) (38324751/2000000000) pt15.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9142046999/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (465224199/500000000) := sin_encl2 _ (2405/2048) (iadd (9142046999/10000000000) (465224199/500000000) (imul_nn (1152783787/1250000000) (9224260683/10000000000) pt15.2 hd3.1 (by norm_num)) (imul_px (-80223297/10000000000) (80223297/10000000000) pt15.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1609680953/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (952279821/5000000000) := imul_nn (1609680953/10000000000) (952279821/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (4010535557/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (546489213/1250000000) := imul_nn (4010535557/10000000000) (546489213/1250000000) hp3 hs3 (by norm_num)
  have hS3 : (3188979939/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (4135422133/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (7965326087/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4310996871/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (808563/2097152) := rpow_mid 4 (by norm_num) rp38 rp39 h1 h2
  have hx4 : (1525987/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1580829/1048576) := imul_nn (1525987/1048576) (1580829/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1517/1024) (27421/1048576) (by norm_num) hx4
  have hc4 : (126310551/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (576392779/5000000000) := cos_encl2 _ (1517/1024) (isub (126310551/2000000000) (576392779/5000000000) (imul_nn (4460083/50000000) (892321713/10000000000) pt18.1 hd4.1 (by norm_num)) (imul_px (-52092769/2000000000) (52092769/2000000000) pt18.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9933368033/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9983443373/10000000000) := sin_encl2 _ (1517/1024) (iadd (9933368033/10000000000) (9983443373/10000000000) (imul_nn (4978351437/5000000000) (2490027133/2500000000) pt18.2 hd4.1 (by norm_num)) (imul_px (-23334841/10000000000) (23334841/10000000000) pt18.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (223287519/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (111114949/2500000000) := imul_nn (223287519/10000000000) (111114949/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (3511974407/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (3849145377/10000000000) := imul_nn (3511974407/10000000000) (3849145377/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (8084093607/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2123268541/1250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (5738650247/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (12471139119/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have e1 := imul_py (-5308171353/10000000000) (-4042046803/10000000000) hM hS4 (by norm_num)
  have e2 := imul_nn (6025582759/5000000000) (847647737/625000000) hT hI4 (by norm_num)
  have e3 := icmul (223287519/2500000000) (111114949/625000000) (((4:ℕ)):ℝ) (by positivity) hr4 (by norm_num)
  have hPR : (7636144241/10000000000) ≤ PRe 4 σ t ∧ PRe 4 σ t ≤ (11298156173/10000000000) := iadd (7636144241/10000000000) (11298156173/10000000000) (iadd (1348598833/2000000000) (9520316989/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (8488298287/5000000000) (18472436307/10000000000) hT hS4 (by norm_num)
  have f2 := imul_py (-155889239/400000000) (-2869325123/10000000000) hM hI4 (by norm_num)
  have f3 := icmul (3511974407/2500000000) (3849145377/2500000000) (((4:ℕ)):ℝ) (by positivity) hi4 (by norm_num)
  have hPI : (4449340189/10000000000) ≤ PIm 4 σ t ∧ PIm 4 σ t ≤ (4160884827/5000000000) := isub (4449340189/10000000000) (4160884827/5000000000) (isub (19845921697/10000000000) (11184833641/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7636144241/10000000000)^2 ≤ PRe 4 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (4449340189/10000000000)^2 ≤ PIm 4 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 4 σ t (11/16) (3/4) (87/80) (808563/2097152) (7636144241/10000000000) (4449340189/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp4.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx7 (σ t : ℝ) (h1 : (11/16) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (87/80) ≤ t) (h4 : t ≤ (9/8)) : ZC σ t := by
  refine ⟨4, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (87/80) ≤ t ∧ t ≤ (9/8) := ⟨h3, h4⟩
  have hM : (-5/16) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10417461/16777216) := rpow_mid 2 (by norm_num) rp34 rp35 h1 h2
  have hx2 : (395005/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (408835/524288) := imul_nn (395005/524288) (408835/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (785/1024) (6915/524288) (by norm_num) hx2
  have hc2 : (888825409/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7294216071/10000000000) := cos_encl2 _ (785/1024) (isub (888825409/1250000000) (7294216071/10000000000) (imul_nn (1800524107/2500000000) (1440544583/2000000000) pt31.1 hd2.1 (by norm_num)) (imul_px (-22873289/2500000000) (22873289/2500000000) pt31.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6841312133/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (7031913477/10000000000) := sin_encl2 _ (785/1024) (iadd (6841312133/10000000000) (7031913477/10000000000) (imul_nn (6936311121/10000000000) (6936914489/10000000000) pt31.2 hd2.1 (by norm_num)) (imul_px (-23749747/2500000000) (23749747/2500000000) pt31.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2113994509/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2264595373/5000000000) := imul_nn (2113994509/5000000000) (2264595373/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (2033933793/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2183159721/5000000000) := imul_nn (2033933793/5000000000) (2183159721/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (7113994509/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7264595373/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2033933793/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2183159721/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7883139/16777216) := rpow_mid 3 (by norm_num) rp36 rp37 h1 h2
  have hx3 : (156595/131072) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (161997/131072) := imul_nn (156595/131072) (161997/131072) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2489/2048) (2701/131072) (by norm_num) hx3
  have hc3 : (32863303/100000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1836722107/5000000000) := cos_encl2 _ (2489/2048) (isub (32863303/100000000) (1836722107/5000000000) (imul_nn (695903557/2000000000) (3480256729/10000000000) pt32.1 hd3.1 (by norm_num)) (imul_px (-38637497/2000000000) (38637497/2000000000) pt32.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (2325285473/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (590410479/625000000) := sin_encl2 _ (2489/2048) (iadd (2325285473/2500000000) (590410479/625000000) (imul_nn (2343214881/2500000000) (585928127/625000000) pt32.2 hd3.1 (by norm_num)) (imul_px (-280147/39062500) (280147/39062500) pt32.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1441684179/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1726047477/10000000000) := imul_nn (1441684179/10000000000) (1726047477/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (4080329087/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2219337403/5000000000) := imul_nn (4080329087/10000000000) (2219337403/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (15669673197/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16255238223/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (8148196673/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1100624281/1250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (808563/2097152) := rpow_mid 4 (by norm_num) rp38 rp39 h1 h2
  have hx4 : (395207/262144) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (408889/262144) := imul_nn (395207/262144) (408889/262144) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3141/2048) (6841/262144) (by norm_num) hx4
  have hc4 : (22010787/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (631747887/10000000000) := cos_encl2 _ (3141/2048) (isub (22010787/2000000000) (631747887/10000000000) (imul_nn (46354719/1250000000) (37096407/1000000000) pt33.1 hd4.1 (by norm_num)) (imul_px (-260783817/10000000000) (260783817/10000000000) pt33.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (1996006671/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (10002797721/10000000000) := sin_encl2 _ (3141/2048) (iadd (1996006671/2000000000) (10002797721/10000000000) (imul_nn (9989714161/10000000000) (1998623383/2000000000) pt33.2 hd4.1 (by norm_num)) (imul_px (-4840403/5000000000) (4840403/5000000000) pt33.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (9727481/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (12178611/500000000) := imul_nn (9727481/2500000000) (12178611/500000000) hp4 hc4 (by norm_num)
  have hi4 : (3528473083/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (3856607501/10000000000) := imul_nn (3528473083/10000000000) (3856607501/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (15708583121/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (16498810443/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2919167439/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (12661601749/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have e1 := imul_py (-644484783/1250000000) (-196357289/500000000) hM hS4 (by norm_num)
  have e2 := imul_nn (12698378359/10000000000) (890268873/625000000) hT hI4 (by norm_num)
  have e3 := icmul (9727481/625000000) (12178611/125000000) (((4:ℕ)):ℝ) (by positivity) hr4 (by norm_num)
  have hPR : (7698139791/10000000000) ≤ PRe 4 σ t ∧ PRe 4 σ t ≤ (2822861267/2500000000) := iadd (7698139791/10000000000) (2822861267/2500000000) (iadd (1508500019/2000000000) (2579289047/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (1067692759/625000000) (18561161749/10000000000) hT hS4 (by norm_num)
  have f2 := imul_py (-3956750547/10000000000) (-2919167439/10000000000) hM hI4 (by norm_num)
  have f3 := icmul (3528473083/2500000000) (3856607501/2500000000) (((4:ℕ)):ℝ) (by positivity) hi4 (by norm_num)
  have hPI : (4575821579/10000000000) ≤ PIm 4 σ t ∧ PIm 4 σ t ≤ (2101004991/2500000000) := isub (4575821579/10000000000) (2101004991/2500000000) (isub (20002251583/10000000000) (2814739037/1250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7698139791/10000000000)^2 ≤ PRe 4 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (4575821579/10000000000)^2 ≤ PIm 4 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 4 σ t (11/16) (3/4) (9/8) (808563/2097152) (7698139791/10000000000) (4575821579/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp4.2 hdR hdI (by norm_num)

theorem cover (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (21/20) ≤ t) (h4 : t ≤ (9/8)) : ZC σ t := by
  rcases le_total σ (11/16) with g1 | g1
  · 
    rcases le_total t (87/80) with g2 | g2
    · 
      rcases le_total σ (21/32) with g3 | g3
      · 
        rcases le_total t (171/160) with g4 | g4
        · 
          exact bx0 σ t h1 g3 h3 g4
        · 
          exact bx1 σ t h1 g3 g4 g2
      · 
        exact bx2 σ t g3 g1 h3 g2
    · 
      rcases le_total σ (21/32) with g5 | g5
      · 
        rcases le_total t (177/160) with g6 | g6
        · 
          exact bx3 σ t h1 g5 g2 g6
        · 
          exact bx4 σ t h1 g5 g6 h4
      · 
        exact bx5 σ t g5 g1 g2 h4
  · 
    rcases le_total t (87/80) with g7 | g7
    · 
      exact bx6 σ t g1 h2 h3 g7
    · 
      exact bx7 σ t g1 h2 g7 h4

theorem zeta_ne_zero_rect (s : ℂ) : (5/8) ≤ s.re → s.re ≤ (3/4) → (21/20) ≤ |s.im| → |s.im| ≤ (9/8) → riemannZeta s ≠ 0 := by
  intro h1 h2 h0 h3
  exact zeta_of_ZC s (by linarith) (by linarith) (cover s.re |s.im| h1 h2 h0 h3)

end RB_T120_c92
end EM

#print axioms EM.RB_T120_c92.zeta_ne_zero_rect
