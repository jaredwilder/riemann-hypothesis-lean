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

namespace RB_T120_c96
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

theorem pt0 : ((7961428949/10000000000) ≤ Real.cos (1331/2048) ∧ Real.cos (1331/2048) ≤ (159228579/200000000)) ∧ ((3025543301/5000000000) ≤ Real.sin (1331/2048) ∧ Real.sin (1331/2048) ≤ (6051086603/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (9147839/16777216) ≤ (((2:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 2 (by norm_num) (7/8) 7 8 (9147839/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (9975795/16777216) :=
  rpow_hi 2 (by norm_num) (3/4) 6 8 (9975795/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((643753773/1250000000) ≤ Real.cos (2109/2048) ∧ Real.cos (2109/2048) ≤ (1030006037/2000000000)) ∧ ((8571883637/10000000000) ≤ Real.sin (2109/2048) ∧ Real.sin (2109/2048) ≤ (4285941819/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (1603905/4194304) ≤ (((3:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 3 (by norm_num) (7/8) 7 8 (1603905/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (3680011/8388608) :=
  rpow_hi 3 (by norm_num) (3/4) 6 8 (3680011/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((7637716317/10000000000) ≤ Real.cos (1437/2048) ∧ Real.cos (1437/2048) ≤ (3818858159/5000000000)) ∧ ((1613716391/2500000000) ≤ Real.sin (1437/2048) ∧ Real.sin (1437/2048) ≤ (1290973113/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt7 : ((6915563/15625000) ≤ Real.cos (1139/1024) ∧ Real.cos (1139/1024) ≤ (4425960321/10000000000)) ∧ ((4483605559/5000000000) ≤ Real.sin (1139/1024) ∧ Real.sin (1139/1024) ≤ (8967211119/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt8 : ((332425483/2000000000) ≤ Real.cos (2875/2048) ∧ Real.cos (2875/2048) ≤ (207765927/1250000000)) ∧ ((986089917/1000000000) ≤ Real.sin (2875/2048) ∧ Real.sin (2875/2048) ≤ (9860899171/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp9 : (2493947/8388608) ≤ (((4:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 4 (by norm_num) (7/8) 7 8 (2493947/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp10 : (((4:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 4 (by norm_num) (3/4) 6 8 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt11 : ((7802185119/10000000000) ≤ Real.cos (173/256) ∧ Real.cos (173/256) ≤ (48763657/62500000)) ∧ ((1563767633/2500000000) ≤ Real.sin (173/256) ∧ Real.sin (173/256) ≤ (6255070533/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp12 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 2 (by norm_num) (1) 8 8 (4194303/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp13 : (((2:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (2286961/4194304) :=
  rpow_hi 2 (by norm_num) (7/8) 7 8 (2286961/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt14 : ((7290206419/10000000000) ≤ Real.cos (193/256) ∧ Real.cos (193/256) ≤ (364510321/500000000)) ∧ ((6844917119/10000000000) ≤ Real.sin (193/256) ∧ Real.sin (193/256) ≤ (10695183/15625000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp15 : (9552849/16777216) ≤ (((2:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (13/16) 13 16 (9552849/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp16 : (((2:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (9975795/16777216) :=
  rpow_hi 2 (by norm_num) (3/4) 12 16 (9975795/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt17 : ((1835884549/5000000000) ≤ Real.cos (2447/2048) ∧ Real.cos (2447/2048) ≤ (3671769099/10000000000)) ∧ ((4650755629/5000000000) ≤ Real.sin (2447/2048) ∧ Real.sin (2447/2048) ≤ (9301511259/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp18 : (6871613/16777216) ≤ (((3:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (13/16) 13 16 (6871613/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp19 : (((3:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (3680011/8388608) :=
  rpow_hi 3 (by norm_num) (3/4) 12 16 (3680011/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (9147839/16777216) ≤ (((2:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 2 (by norm_num) (7/8) 14 16 (9147839/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp21 : (((2:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (4776427/8388608) :=
  rpow_hi 2 (by norm_num) (13/16) 13 16 (4776427/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp22 : (1603905/4194304) ≤ (((3:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 3 (by norm_num) (7/8) 14 16 (1603905/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((3:ℕ)):ℝ)^(-((13/16):ℝ)) ≤ (3435809/8388608) :=
  rpow_hi 3 (by norm_num) (13/16) 13 16 (3435809/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((865790507/1250000000) ≤ Real.cos (825/1024) ∧ Real.cos (825/1024) ≤ (6926324057/10000000000)) ∧ ((1803226883/2500000000) ≤ Real.sin (825/1024) ∧ Real.sin (825/1024) ≤ (7212907533/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt25 : ((2892589247/10000000000) ≤ Real.cos (327/256) ∧ Real.cos (327/256) ≤ (45196707/156250000)) ∧ ((9572508941/10000000000) ≤ Real.sin (327/256) ∧ Real.sin (327/256) ≤ (4786254471/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt26 : ((-202603507/5000000000) ≤ Real.cos (825/512) ∧ Real.cos (825/512) ≤ (-405207013/10000000000)) ∧ ((9991786991/10000000000) ≤ Real.sin (825/512) ∧ Real.sin (825/512) ≤ (624486687/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp27 : (5439337/16777216) ≤ (((4:ℕ)):ℝ)^(-((13/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (13/16) 13 16 (5439337/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp28 : (((4:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 4 (by norm_num) (3/4) 12 16 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt29 : ((7110646167/10000000000) ≤ Real.cos (1597/2048) ∧ Real.cos (1597/2048) ≤ (888830771/1250000000)) ∧ ((1757816669/2500000000) ≤ Real.sin (1597/2048) ∧ Real.sin (1597/2048) ≤ (7031266677/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt30 : ((3287280717/10000000000) ≤ Real.cos (2531/2048) ∧ Real.cos (2531/2048) ≤ (1643640359/5000000000)) ∧ ((9444246157/10000000000) ≤ Real.sin (2531/2048) ∧ Real.sin (2531/2048) ≤ (4722123079/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (5592403/16777216) ≤ (((3:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 3 (by norm_num) (1) 8 8 (5592403/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((3:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (6415625/16777216) :=
  rpow_hi 3 (by norm_num) (7/8) 7 8 (6415625/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((22451557/2000000000) ≤ Real.cos (1597/1024) ∧ Real.cos (1597/1024) ≤ (56128893/5000000000)) ∧ ((9999369889/10000000000) ≤ Real.sin (1597/1024) ∧ Real.sin (1597/1024) ≤ (999936989/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (2097151/8388608) ≤ (((4:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 4 (by norm_num) (1) 8 8 (2097151/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((4:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (4987899/16777216) :=
  rpow_hi 4 (by norm_num) (7/8) 7 8 (4987899/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (7/8)) (h3 : (9/10) ≤ t) (h4 : t ≤ (39/40)) : ZC σ t := by
  refine ⟨3, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (9/10) ≤ t ∧ t ≤ (39/40) := ⟨h3, h4⟩
  have hM : (-1/4) ≤ σ - 1 ∧ σ - 1 ≤ (-1/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (9147839/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (9975795/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (654135/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (708809/1048576) := imul_nn (654135/1048576) (708809/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1331/2048) (27337/1048576) (by norm_num) hx2
  have hc2 : (3900483963/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (8119184377/10000000000) := cos_encl2 _ (1331/2048) (isub (3900483963/5000000000) (8119184377/10000000000) (imul_nn (7958723353/10000000000) (159228579/200000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-157755427/10000000000) (157755427/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (365091939/625000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (195582681/312500000) := sin_encl2 _ (1331/2048) (iadd (365091939/625000000) (195582681/312500000) (imul_nn (6049030213/10000000000) (6051086603/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-207559189/10000000000) (207559189/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2126753289/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4827697213/10000000000) := imul_nn (2126753289/5000000000) (4827697213/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (1592541827/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1860707027/5000000000) := imul_nn (1592541827/5000000000) (1860707027/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (7126753289/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14827697213/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1592541827/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1860707027/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (1603905/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (3680011/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (259109/262144) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (280795/262144) := imul_nn (259109/262144) (280795/262144) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2109/2048) (10843/262144) (by norm_num) hx3
  have hc3 : (239553393/500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1376146743/2500000000) := cos_encl2 _ (2109/2048) (isub (239553393/500000000) (1376146743/2500000000) (imul_nn (5145624647/10000000000) (1030006037/2000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-354556787/10000000000) (354556787/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (2087882859/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4392451557/5000000000) := sin_encl2 _ (2109/2048) (iadd (2087882859/2500000000) (4392451557/5000000000) (imul_nn (33455277/39062500) (4285941819/5000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-53254869/2500000000) (53254869/2500000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (458026987/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2414815499/10000000000) := imul_nn (458026987/2500000000) (2414815499/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1596815947/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3853862297/10000000000) := imul_nn (1596815947/5000000000) (3853862297/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (8042807263/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (2155314089/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1594678887/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (7575276351/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have e1 := imul_py (-2155314089/5000000000) (-402140363/2000000000) hM hS3 (by norm_num)
  have e2 := imul_nn (5740843993/10000000000) (7385894443/10000000000) hT hI3 (by norm_num)
  have e3 := icmul (1374080961/2500000000) (7244446497/10000000000) (((3:ℕ)):ℝ) (by positivity) hr3 (by norm_num)
  have hPR : (6926539659/10000000000) ≤ PRe 3 σ t ∧ PRe 3 σ t ≤ (100957113/80000000) := iadd (6926539659/10000000000) (100957113/80000000) (iadd (286043163/2000000000) (1343798157/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (14477053073/10000000000) (3362289979/2000000000) hT hS3 (by norm_num)
  have f2 := imul_py (-118363693/625000000) (-797339443/10000000000) hM hI3 (by norm_num)
  have f3 := icmul (4790447841/5000000000) (11561586891/10000000000) (((3:ℕ)):ℝ) (by positivity) hi3 (by norm_num)
  have hPI : (5940489/16000000) ≤ PIm 3 σ t ∧ PIm 3 σ t ≤ (9124373301/10000000000) := isub (5940489/16000000) (9124373301/10000000000) (isub (3818598129/2500000000) (18705268983/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6926539659/10000000000)^2 ≤ PRe 3 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (5940489/16000000)^2 ≤ PIm 3 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 3 σ t (3/4) (7/8) (39/40) (3680011/8388608) (6926539659/10000000000) (5940489/16000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp3.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx1 (σ t : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (7/8)) (h3 : (39/40) ≤ t) (h4 : t ≤ (21/20)) : ZC σ t := by
  refine ⟨4, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (39/40) ≤ t ∧ t ≤ (21/20) := ⟨h3, h4⟩
  have hM : (-1/4) ≤ σ - 1 ∧ σ - 1 ≤ (-1/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (9147839/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (9975795/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (708329/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (763159/1048576) := imul_nn (708329/1048576) (763159/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1437/2048) (27415/1048576) (by norm_num) hx2
  have hc2 : (7466343557/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7806478659/10000000000) := cos_encl2 _ (1437/2048) (isub (7466343557/10000000000) (7806478659/10000000000) (imul_nn (3817552949/5000000000) (3818858159/5000000000) pt6.1 hd2.1 (by norm_num)) (imul_px (-168762341/10000000000) (168762341/10000000000) pt6.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1563242867/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1663638379/2500000000) := sin_encl2 _ (1437/2048) (iadd (1563242867/2500000000) (1663638379/2500000000) (imul_nn (6452659419/10000000000) (1290973113/2000000000) pt6.2 hd2.1 (by norm_num)) (imul_px (-199687951/10000000000) (199687951/10000000000) pt6.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (814210281/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (464176123/1000000000) := imul_nn (814210281/2000000000) (464176123/1000000000) hp2 hc2 (by norm_num)
  have hi2 : (3409455791/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1978411129/5000000000) := imul_nn (3409455791/10000000000) (1978411129/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (2814210281/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1464176123/1000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (3409455791/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1978411129/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (1603905/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (3680011/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (561547/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (604789/524288) := imul_nn (561547/524288) (604789/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1139/1024) (21621/524288) (by norm_num) hx3
  have hc3 : (4052399953/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (4795757211/10000000000) := cos_encl2 _ (1139/1024) (isub (4052399953/10000000000) (4795757211/10000000000) (imul_nn (4422196843/10000000000) (4425960321/10000000000) pt7.1 hd3.1 (by norm_num)) (imul_px (-36979689/1000000000) (36979689/1000000000) pt7.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1097133113/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1829946469/2000000000) := sin_encl2 _ (1139/1024) (iadd (1097133113/1250000000) (1829946469/2000000000) (imul_nn (895958613/1000000000) (8967211119/10000000000) pt7.2 hd3.1 (by norm_num)) (imul_px (-91260613/5000000000) (91260613/5000000000) pt7.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (309928157/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (210385791/1000000000) := imul_nn (309928157/2000000000) (210385791/1000000000) hp3 hc3 (by norm_num)
  have hi3 : (3356356211/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (4013909779/10000000000) := imul_nn (3356356211/10000000000) (4013909779/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (1562069219/1000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (837280957/500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (3382906001/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (7970732037/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2493947/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 4 (by norm_num) rp9 rp10 h1 h2
  have hx4 : (708647/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (763353/524288) := imul_nn (708647/524288) (763353/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2875/2048) (27353/524288) (by norm_num) hx4
  have hc4 : (1145405409/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (13603671/62500000) := cos_encl2 _ (2875/2048) (isub (1145405409/10000000000) (13603671/62500000) (imul_nn (1659865353/10000000000) (207765927/1250000000) pt8.1 hd4.1 (by norm_num)) (imul_px (-64307493/1250000000) (64307493/1250000000) pt8.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4880381509/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2486903799/2500000000) := sin_encl2 _ (2875/2048) (iadd (4880381509/5000000000) (2486903799/2500000000) (imul_nn (9847479043/10000000000) (9860899171/10000000000) pt8.2 hd4.1 (by norm_num)) (imul_px (-3468641/400000000) (3468641/400000000) pt8.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (170265459/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (769540153/10000000000) := imul_nn (170265459/5000000000) (769540153/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (58037819/200000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (3517014503/10000000000) := imul_nn (58037819/200000000) (3517014503/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (3990305777/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (17515159293/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1208462869/1250000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (574387327/500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have e1 := imul_py (-68418591/156250000) (-249394111/1250000000) hM hS4 (by norm_num)
  have e2 := imul_nn (4713005189/5000000000) (12062133867/10000000000) hT hI4 (by norm_num)
  have e3 := icmul (170265459/1250000000) (769540153/2500000000) (((4:ℕ)):ℝ) (by positivity) hr4 (by norm_num)
  have hPR : (3204672113/5000000000) ≤ PRe 4 σ t ∧ PRe 4 σ t ≤ (13145141591/10000000000) := iadd (3204672113/5000000000) (13145141591/10000000000) (iadd (2523610277/5000000000) (10066980979/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (1556219253/1000000000) (9195458629/5000000000) hT hS4 (by norm_num)
  have f2 := imul_py (-574387327/2000000000) (-1208462869/10000000000) hM hI4 (by norm_num)
  have f3 := icmul (58037819/50000000) (3517014503/2500000000) (((4:ℕ)):ℝ) (by positivity) hi4 (by norm_num)
  have hPI : (2702597387/10000000000) ≤ PIm 4 σ t ∧ PIm 4 σ t ≤ (9655290093/10000000000) := isub (2702597387/10000000000) (9655290093/10000000000) (isub (16770655399/10000000000) (21262853893/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3204672113/5000000000)^2 ≤ PRe 4 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (2702597387/10000000000)^2 ≤ PIm 4 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 4 σ t (3/4) (7/8) (21/20) (1482911/4194304) (3204672113/5000000000) (2702597387/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp4.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx2 (σ t : ℝ) (h1 : (7/8) ≤ σ) (h2 : σ ≤ (1)) (h3 : (9/10) ≤ t) (h4 : t ≤ (21/20)) : ZC σ t := by
  refine ⟨2, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (9/10) ≤ t ∧ t ≤ (21/20) := ⟨h3, h4⟩
  have hM : (-1/8) ≤ σ - 1 ∧ σ - 1 ≤ (0) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2286961/4194304) := rpow_mid 2 (by norm_num) rp12 rp13 h1 h2
  have hx2 : (654057/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (763159/1048576) := imul_nn (654057/1048576) (763159/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (173/256) (54551/1048576) (by norm_num) hx2
  have hc2 : (7466213783/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (8127598207/10000000000) := cos_encl2 _ (173/256) (isub (7466213783/10000000000) (8127598207/10000000000) (imul_nn (779162687/1000000000) (48763657/62500000) pt11.1 hd2.1 (by norm_num)) (imul_px (-325413087/10000000000) (325413087/10000000000) pt11.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (5840705903/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1332194107/2000000000) := sin_encl2 _ (173/256) (iadd (5840705903/10000000000) (1332194107/2000000000) (imul_nn (1249321181/2000000000) (6255070533/10000000000) pt11.2 hd2.1 (by norm_num)) (imul_px (-202950001/5000000000) (202950001/5000000000) pt11.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (3733106001/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4431605369/10000000000) := imul_nn (3733106001/10000000000) (4431605369/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (584070451/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (453990097/1250000000) := imul_nn (584070451/2000000000) (453990097/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (13733106001/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14431605369/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (584070451/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (453990097/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have e1 := imul_py (-112746917/625000000) (0) hM hS2 (by norm_num)
  have e2 := imul_nn (2628317029/10000000000) (762703363/2000000000) hT hI2 (by norm_num)
  have e3 := icmul (3733106001/5000000000) (4431605369/5000000000) (((2:ℕ)):ℝ) (by positivity) hr2 (by norm_num)
  have hPR : (8290578359/10000000000) ≤ PRe 2 σ t ∧ PRe 2 σ t ≤ (12676727553/10000000000) := iadd (8290578359/10000000000) (12676727553/10000000000) (iadd (824366357/10000000000) (762703363/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (61798977/50000000) (7576592819/5000000000) hT hS2 (by norm_num)
  have f2 := imul_py (-453990097/10000000000) (0) hM hI2 (by norm_num)
  have f3 := icmul (584070451/1000000000) (453990097/625000000) (((2:ℕ)):ℝ) (by positivity) hi2 (by norm_num)
  have hPI : (636994231/1250000000) ≤ PIm 2 σ t ∧ PIm 2 σ t ≤ (390658849/400000000) := isub (636994231/1250000000) (390658849/400000000) (isub (61798977/50000000) (3121435147/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (8290578359/10000000000)^2 ≤ PRe 2 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (636994231/1250000000)^2 ≤ PIm 2 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 2 σ t (7/8) (1) (21/20) (2286961/4194304) (8290578359/10000000000) (636994231/1250000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp2.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx3 (σ t : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (13/16)) (h3 : (21/20) ≤ t) (h4 : t ≤ (9/8)) : ZC σ t := by
  refine ⟨3, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (21/20) ≤ t ∧ t ≤ (9/8) := ⟨h3, h4⟩
  have hM : (-1/4) ≤ σ - 1 ∧ σ - 1 ≤ (-3/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (9552849/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (9975795/16777216) := rpow_mid 2 (by norm_num) rp15 rp16 h1 h2
  have hx2 : (381579/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (408949/524288) := imul_nn (381579/524288) (408949/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (193/256) (13685/524288) (by norm_num) hx2
  have hc2 : (3554528233/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7468872899/10000000000) := cos_encl2 _ (193/256) (isub (3554528233/5000000000) (7468872899/10000000000) (imul_nn (1457544589/2000000000) (364510321/500000000) pt14.1 hd2.1 (by norm_num)) (imul_px (-178666479/10000000000) (178666479/10000000000) pt14.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3326147943/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (703520657/1000000000) := sin_encl2 _ (193/256) (iadd (3326147943/5000000000) (703520657/1000000000) (imul_nn (855323167/1250000000) (10695183/15625000) pt14.2 hd2.1 (by norm_num)) (imul_px (-3805789/200000000) (3805789/200000000) pt14.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2023927657/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (444101959/1000000000) := imul_nn (2023927657/5000000000) (444101959/1000000000) hp2 hc2 (by norm_num)
  have hi2 : (1893889251/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4183159979/10000000000) := imul_nn (1893889251/5000000000) (4183159979/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (7023927657/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1444101959/1000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1893889251/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4183159979/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (6871613/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (3680011/8388608) := rpow_mid 3 (by norm_num) rp18 rp19 h1 h2
  have hx3 : (1209577/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1296151/1048576) := imul_nn (1209577/1048576) (1296151/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2447/2048) (43287/1048576) (by norm_num) hx3
  have hc3 : (3284658223/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2027875649/5000000000) := cos_encl2 _ (2447/2048) (isub (3284658223/10000000000) (2027875649/5000000000) (imul_nn (1834320211/5000000000) (3671769099/10000000000) pt17.1 hd3.1 (by norm_num)) (imul_px (-383982199/10000000000) (383982199/10000000000) pt17.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (2285502167/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (945308813/1000000000) := sin_encl2 _ (2447/2048) (iadd (2285502167/2500000000) (945308813/1000000000) (imul_nn (9293585539/10000000000) (9301511259/10000000000) pt17.2 hd3.1 (by norm_num)) (imul_px (-151576871/10000000000) (151576871/10000000000) pt17.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (269066097/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (222402951/1250000000) := imul_nn (269066097/2000000000) (222402951/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (29253003/78125000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2073494691/5000000000) := imul_nn (29253003/78125000) (2073494691/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (15393185799/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8110121599/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (3766081443/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (8330149361/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have e1 := imul_py (-2534413/6250000) (-2886222337/10000000000) hM hS3 (by norm_num)
  have e2 := imul_nn (790877103/1000000000) (585713627/625000000) hT hI3 (by norm_num)
  have e3 := icmul (807198291/2000000000) (667208853/1250000000) (((3:ℕ)):ℝ) (by positivity) hr3 (by norm_num)
  have hPR : (1577940337/2000000000) ≤ PRe 3 σ t ∧ PRe 3 σ t ≤ (11822866519/10000000000) := iadd (1577940337/2000000000) (11822866519/10000000000) (iadd (385371023/1000000000) (1297039139/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (505088909/312500000) (9123886799/5000000000) hT hS3 (by norm_num)
  have f2 := imul_py (-2082537341/10000000000) (-1412280541/10000000000) hM hI3 (by norm_num)
  have f3 := icmul (87759009/78125000) (6220484073/5000000000) (((3:ℕ)):ℝ) (by positivity) hi3 (by norm_num)
  have hPI : (5134157483/10000000000) ≤ PIm 3 σ t ∧ PIm 3 σ t ≤ (9097157787/10000000000) := isub (5134157483/10000000000) (9097157787/10000000000) (isub (17575125629/10000000000) (20330310939/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1577940337/2000000000)^2 ≤ PRe 3 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (5134157483/10000000000)^2 ≤ PIm 3 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 3 σ t (3/4) (13/16) (9/8) (3680011/8388608) (1577940337/2000000000) (5134157483/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp3.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx4 (σ t : ℝ) (h1 : (13/16) ≤ σ) (h2 : σ ≤ (7/8)) (h3 : (21/20) ≤ t) (h4 : t ≤ (9/8)) : ZC σ t := by
  refine ⟨3, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (21/20) ≤ t ∧ t ≤ (9/8) := ⟨h3, h4⟩
  have hM : (-3/16) ≤ σ - 1 ∧ σ - 1 ≤ (-1/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (9147839/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (4776427/8388608) := rpow_mid 2 (by norm_num) rp20 rp21 h1 h2
  have hx2 : (381579/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (408949/524288) := imul_nn (381579/524288) (408949/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (193/256) (13685/524288) (by norm_num) hx2
  have hc2 : (3554528233/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7468872899/10000000000) := cos_encl2 _ (193/256) (isub (3554528233/5000000000) (7468872899/10000000000) (imul_nn (1457544589/2000000000) (364510321/500000000) pt14.1 hd2.1 (by norm_num)) (imul_px (-178666479/10000000000) (178666479/10000000000) pt14.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3326147943/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (703520657/1000000000) := sin_encl2 _ (193/256) (iadd (3326147943/5000000000) (703520657/1000000000) (imul_nn (855323167/1250000000) (10695183/15625000) pt14.2 hd2.1 (by norm_num)) (imul_px (-3805789/200000000) (3805789/200000000) pt14.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (3876239299/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4252734921/10000000000) := imul_nn (3876239299/10000000000) (4252734921/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (725437781/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (125181491/312500000) := imul_nn (725437781/2000000000) (125181491/312500000) hp2 hs2 (by norm_num)
  have hS2 : (13876239299/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14252734921/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (725437781/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (125181491/312500000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (1603905/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (3435809/8388608) := rpow_mid 3 (by norm_num) rp22 rp23 h1 h2
  have hx3 : (1209577/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1296151/1048576) := imul_nn (1209577/1048576) (1296151/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2447/2048) (43287/1048576) (by norm_num) hx3
  have hc3 : (3284658223/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2027875649/5000000000) := cos_encl2 _ (2447/2048) (isub (3284658223/10000000000) (2027875649/5000000000) (imul_nn (1834320211/5000000000) (3671769099/10000000000) pt17.1 hd3.1 (by norm_num)) (imul_px (-383982199/10000000000) (383982199/10000000000) pt17.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (2285502167/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (945308813/1000000000) := sin_encl2 _ (2447/2048) (iadd (2285502167/2500000000) (945308813/1000000000) (imul_nn (9293585539/10000000000) (9301511259/10000000000) pt17.2 hd3.1 (by norm_num)) (imul_px (-151576871/10000000000) (151576871/10000000000) pt17.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1256055771/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (415289009/2500000000) := imul_nn (1256055771/10000000000) (415289009/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (3495910981/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (774359829/2000000000) := imul_nn (3495910981/10000000000) (774359829/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (1513229507/1000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (15913890957/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (3561549943/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (7877606857/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have e1 := imul_py (-596770911/2000000000) (-1891536883/10000000000) hM hS3 (by norm_num)
  have e2 := imul_nn (46745343/62500000) (1772461543/2000000000) hT hI3 (by norm_num)
  have e3 := icmul (3768167313/10000000000) (1245867027/2500000000) (((3:ℕ)):ℝ) (by positivity) hr3 (by norm_num)
  have hPR : (4131783819/5000000000) ≤ PRe 3 σ t ∧ PRe 3 σ t ≤ (597711947/500000000) := iadd (4131783819/5000000000) (597711947/500000000) (iadd (179816013/400000000) (435673177/625000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (15888909823/10000000000) (17903127327/10000000000) hT hS3 (by norm_num)
  have f2 := imul_py (-738525643/5000000000) (-178077497/2000000000) hM hI3 (by norm_num)
  have f3 := icmul (10487732943/10000000000) (2323079487/2000000000) (((3:ℕ)):ℝ) (by positivity) hi3 (by norm_num)
  have hPI : (5163899873/10000000000) ≤ PIm 3 σ t ∧ PIm 3 σ t ≤ (889244567/1000000000) := isub (5163899873/10000000000) (889244567/1000000000) (isub (4194824327/2500000000) (19380178613/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (4131783819/5000000000)^2 ≤ PRe 3 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (5163899873/10000000000)^2 ≤ PIm 3 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 3 σ t (13/16) (7/8) (9/8) (3435809/8388608) (4131783819/5000000000) (5163899873/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp3.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx5 (σ t : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (13/16)) (h3 : (9/8) ≤ t) (h4 : t ≤ (6/5)) : ZC σ t := by
  refine ⟨4, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (9/8) ≤ t ∧ t ≤ (6/5) := ⟨h3, h4⟩
  have hM : (-1/4) ≤ σ - 1 ∧ σ - 1 ≤ (-3/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (9552849/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (9975795/16777216) := rpow_mid 2 (by norm_num) rp15 rp16 h1 h2
  have hx2 : (817419/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (872181/1048576) := imul_nn (817419/1048576) (872181/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (825/1024) (27381/1048576) (by norm_num) hx2
  have hc2 : (1683903797/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7114671513/10000000000) := cos_encl2 _ (825/1024) (isub (1683903797/2500000000) (7114671513/10000000000) (imul_nn (1730990661/2500000000) (6926324057/10000000000) pt24.1 hd2.1 (by norm_num)) (imul_px (-2942929/156250000) (2942929/156250000) pt24.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (7029584387/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (7393771561/10000000000) := sin_encl2 _ (825/1024) (iadd (7029584387/10000000000) (7393771561/10000000000) (imul_nn (1442089683/2000000000) (7212907533/10000000000) pt24.2 hd2.1 (by norm_num)) (imul_px (-45216007/2500000000) (45216007/2500000000) pt24.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (3835220027/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (423041013/1000000000) := imul_nn (3835220027/10000000000) (423041013/1000000000) hp2 hc2 (by norm_num)
  have hi2 : (500325547/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (549545507/1250000000) := imul_nn (500325547/1250000000) (549545507/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (13835220027/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1423041013/1000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (500325547/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (549545507/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (6871613/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (3680011/8388608) := rpow_mid 3 (by norm_num) rp18 rp19 h1 h2
  have hx3 : (1295975/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1382809/1048576) := imul_nn (1295975/1048576) (1382809/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (327/256) (43417/1048576) (by norm_num) hx3
  have hc3 : (1246876727/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3288945469/10000000000) := cos_encl2 _ (327/256) (isub (1246876727/5000000000) (3288945469/10000000000) (imul_nn (115604387/400000000) (45196707/156250000) pt25.1 hd3.1 (by norm_num)) (imul_px (-396356221/10000000000) (396356221/10000000000) pt25.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9444533623/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9692278561/10000000000) := sin_encl2 _ (327/256) (iadd (9444533623/10000000000) (9692278561/10000000000) (imul_nn (4782151621/5000000000) (4786254471/5000000000) pt25.2 hd3.1 (by norm_num)) (imul_px (-119769619/10000000000) (119769619/10000000000) pt25.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1021391669/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1442832411/10000000000) := imul_nn (1021391669/10000000000) (1442832411/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (3868292571/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (425192019/1000000000) := imul_nn (3868292571/10000000000) (425192019/1000000000) hp3 hs3 (by norm_num)
  have hS3 : (928538231/625000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (15673242541/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (7870896947/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4324142123/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5439337/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 4 (by norm_num) rp27 rp28 h1 h2
  have hx4 : (817419/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (872181/524288) := imul_nn (817419/524288) (872181/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (825/512) (27381/524288) (by norm_num) hx4
  have hc4 : (-463514609/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (23433557/2000000000) := cos_encl2 _ (825/512) (isub (-463514609/5000000000) (23433557/2000000000) (imul_py (-202603507/5000000000) (-404654419/10000000000) pt26.1 hd4.1 (by norm_num)) (imul_px (-130455551/2500000000) (130455551/2500000000) pt26.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (622312431/625000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (400517959/400000000) := sin_encl2 _ (825/512) (iadd (622312431/625000000) (400517959/400000000) (imul_nn (9978160879/10000000000) (624486687/625000000) pt26.2 hd4.1 (by norm_num)) (imul_nx (-21161983/10000000000) (21161983/10000000000) pt26.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-40969307/1250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (8285017/2000000000) := imul_px (-40969307/1250000000) (8285017/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (3228156119/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (885028373/2500000000) := imul_nn (3228156119/10000000000) (885028373/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (363221431/250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (7857333813/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (5549526533/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (6094198869/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have e1 := imul_py (-3928666907/10000000000) (-681040183/2500000000) hM hS4 (by norm_num)
  have e2 := imul_nn (12486434699/10000000000) (7313038643/5000000000) hT hI4 (by norm_num)
  have e3 := icmul (-40969307/312500000) (8285017/500000000) (((4:ℕ)):ℝ) (by positivity) hr4 (by norm_num)
  have hPR : (452921873/625000000) ≤ PRe 4 σ t ∧ PRe 4 σ t ≤ (6033808447/5000000000) := iadd (452921873/625000000) (6033808447/5000000000) (iadd (534860487/625000000) (5950958277/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (3268992879/2000000000) (147325009/78125000) hT hS4 (by norm_num)
  have f2 := imul_py (-609419887/2000000000) (-2081072449/10000000000) hM hI4 (by norm_num)
  have f3 := icmul (3228156119/2500000000) (885028373/625000000) (((4:ℕ)):ℝ) (by positivity) hi4 (by norm_num)
  have hPI : (1066395719/2500000000) ≤ PIm 4 σ t ∧ PIm 4 σ t ≤ (8992076111/10000000000) := isub (1066395719/2500000000) (8992076111/10000000000) (isub (4606509211/2500000000) (21904700587/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (452921873/625000000)^2 ≤ PRe 4 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1066395719/2500000000)^2 ≤ PIm 4 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 4 σ t (3/4) (13/16) (6/5) (1482911/4194304) (452921873/625000000) (1066395719/2500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp4.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx6 (σ t : ℝ) (h1 : (13/16) ≤ σ) (h2 : σ ≤ (7/8)) (h3 : (9/8) ≤ t) (h4 : t ≤ (6/5)) : ZC σ t := by
  refine ⟨3, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (9/8) ≤ t ∧ t ≤ (6/5) := ⟨h3, h4⟩
  have hM : (-3/16) ≤ σ - 1 ∧ σ - 1 ≤ (-1/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (9147839/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (4776427/8388608) := rpow_mid 2 (by norm_num) rp20 rp21 h1 h2
  have hx2 : (817419/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (872181/1048576) := imul_nn (817419/1048576) (872181/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (825/1024) (27381/1048576) (by norm_num) hx2
  have hc2 : (1683903797/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7114671513/10000000000) := cos_encl2 _ (825/1024) (isub (1683903797/2500000000) (7114671513/10000000000) (imul_nn (1730990661/2500000000) (6926324057/10000000000) pt24.1 hd2.1 (by norm_num)) (imul_px (-2942929/156250000) (2942929/156250000) pt24.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (7029584387/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (7393771561/10000000000) := sin_encl2 _ (825/1024) (iadd (7029584387/10000000000) (7393771561/10000000000) (imul_nn (1442089683/2000000000) (7212907533/10000000000) pt24.2 hd2.1 (by norm_num)) (imul_px (-45216007/2500000000) (45216007/2500000000) pt24.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (3672619063/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4051054611/10000000000) := imul_nn (3672619063/10000000000) (4051054611/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (1916453427/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2104986317/5000000000) := imul_nn (1916453427/5000000000) (2104986317/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (13672619063/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14051054611/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1916453427/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2104986317/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (1603905/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (3435809/8388608) := rpow_mid 3 (by norm_num) rp22 rp23 h1 h2
  have hx3 : (1295975/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1382809/1048576) := imul_nn (1295975/1048576) (1382809/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (327/256) (43417/1048576) (by norm_num) hx3
  have hc3 : (1246876727/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3288945469/10000000000) := cos_encl2 _ (327/256) (isub (1246876727/5000000000) (3288945469/10000000000) (imul_nn (115604387/400000000) (45196707/156250000) pt25.1 hd3.1 (by norm_num)) (imul_px (-396356221/10000000000) (396356221/10000000000) pt25.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9444533623/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9692278561/10000000000) := sin_encl2 _ (327/256) (iadd (9444533623/10000000000) (9692278561/10000000000) (imul_nn (4782151621/5000000000) (4786254471/5000000000) pt25.2 hd3.1 (by norm_num)) (imul_px (-119769619/10000000000) (119769619/10000000000) pt25.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (953613193/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1347087437/10000000000) := imul_nn (953613193/10000000000) (1347087437/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (3611596751/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (793953369/2000000000) := imul_nn (3611596751/10000000000) (793953369/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (228534879/156250000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (481191939/312500000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1488900721/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (8179739479/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have e1 := imul_py (-1443575817/5000000000) (-228534879/1250000000) hM hS3 (by norm_num)
  have e2 := imul_nn (1675013311/2000000000) (78525499/80000000) hT hI3 (by norm_num)
  have e3 := icmul (2860839579/10000000000) (4041262311/10000000000) (((3:ℕ)):ℝ) (by positivity) hr3 (by norm_num)
  have hPR : (16697509/20000000) ≤ PRe 3 σ t ∧ PRe 3 σ t ≤ (6014335327/5000000000) := iadd (16697509/20000000) (6014335327/5000000000) (iadd (5487914921/10000000000) (7987408343/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (2056813911/1250000000) (9238885229/5000000000) hT hS3 (by norm_num)
  have f2 := imul_py (-1533701153/10000000000) (-18611259/200000000) hM hI3 (by norm_num)
  have f3 := icmul (10834790253/10000000000) (2381860107/2000000000) (((3:ℕ)):ℝ) (by positivity) hi3 (by norm_num)
  have hPI : (5475773703/10000000000) ≤ PIm 3 σ t ∧ PIm 3 σ t ≤ (4588340679/5000000000) := isub (5475773703/10000000000) (4588340679/5000000000) (isub (8692537119/5000000000) (20011471611/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (16697509/20000000)^2 ≤ PRe 3 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (5475773703/10000000000)^2 ≤ PIm 3 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 3 σ t (13/16) (7/8) (6/5) (3435809/8388608) (16697509/20000000) (5475773703/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp3.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx7 (σ t : ℝ) (h1 : (7/8) ≤ σ) (h2 : σ ≤ (1)) (h3 : (21/20) ≤ t) (h4 : t ≤ (6/5)) : ZC σ t := by
  refine ⟨4, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (21/20) ≤ t ∧ t ≤ (6/5) := ⟨h3, h4⟩
  have hM : (-1/8) ≤ σ - 1 ∧ σ - 1 ≤ (0) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2286961/4194304) := rpow_mid 2 (by norm_num) rp12 rp13 h1 h2
  have hx2 : (763147/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (872181/1048576) := imul_nn (763147/1048576) (872181/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1597/2048) (54517/1048576) (by norm_num) hx2
  have hc2 : (6735469889/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (934526501/1250000000) := cos_encl2 _ (1597/2048) (isub (6735469889/10000000000) (934526501/1250000000) (imul_nn (7101035729/10000000000) (888830771/1250000000) pt29.1 hd2.1 (by norm_num)) (imul_px (-4569573/125000000) (4569573/125000000) pt29.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1663017657/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (7400959573/10000000000) := sin_encl2 _ (1597/2048) (iadd (1663017657/2500000000) (7400959573/10000000000) (imul_nn (1755440881/2500000000) (7031266677/10000000000) pt29.2 hd2.1 (by norm_num)) (imul_px (-11552903/312500000) (11552903/312500000) pt29.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (3367734141/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1019108611/2500000000) := imul_nn (3367734141/10000000000) (1019108611/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (3326034521/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4035402753/10000000000) := imul_nn (3326034521/10000000000) (4035402753/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (13367734141/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3519108611/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (3326034521/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4035402753/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (5592403/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (6415625/16777216) := rpow_mid 3 (by norm_num) rp31 rp32 h1 h2
  have hx3 : (1209369/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1382375/1048576) := imul_nn (1209369/1048576) (1382375/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2531/2048) (86503/1048576) (by norm_num) hx3
  have hc3 : (124849263/500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1016597579/2500000000) := cos_encl2 _ (2531/2048) (isub (124849263/500000000) (1016597579/2500000000) (imul_nn (1638047429/5000000000) (1643640359/5000000000) pt30.1 hd3.1 (by norm_num)) (imul_px (-389554799/5000000000) (389554799/5000000000) pt30.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (365636923/400000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1214429081/1250000000) := sin_encl2 _ (2531/2048) (iadd (365636923/400000000) (1214429081/1250000000) (imul_nn (1882421913/2000000000) (4722123079/5000000000) pt30.2 hd3.1 (by norm_num)) (imul_px (-27118649/1000000000) (27118649/1000000000) pt30.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (104041009/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (388747981/2500000000) := imul_nn (104041009/1250000000) (388747981/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (3046973087/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1857595819/5000000000) := imul_nn (3046973087/10000000000) (1857595819/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (14200062213/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (244241037/156250000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (796625951/1250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (7750594391/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2097151/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4987899/16777216) := rpow_mid 4 (by norm_num) rp34 rp35 h1 h2
  have hx4 : (763147/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (872181/524288) := imul_nn (763147/524288) (872181/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1597/1024) (54517/524288) (by norm_num) hx4
  have hc4 : (-23202821/250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (14400269/125000000) := cos_encl2 _ (1597/1024) (isub (-23202821/250000000) (14400269/125000000) (imul_nn (55825447/5000000000) (56128893/5000000000) pt33.1 hd4.1 (by norm_num)) (imul_px (-519881867/5000000000) (519881867/5000000000) pt33.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4966819079/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (10011042783/10000000000) := sin_encl2 _ (1597/1024) (iadd (4966819079/5000000000) (10011042783/10000000000) (imul_nn (9945311051/10000000000) (999936989/1000000000) pt33.2 hd4.1 (by norm_num)) (imul_px (-11672893/10000000000) (11672893/10000000000) pt33.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (-68982439/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (342498243/10000000000) := imul_px (-68982439/2500000000) (342498243/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (496681671/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1488151261/5000000000) := imul_nn (496681671/2000000000) (1488151261/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (13924132457/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (15973924611/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (8856415963/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (10726896913/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have e1 := imul_py (-1996740577/10000000000) (0) hM hS4 (by norm_num)
  have e2 := imul_nn (9299236761/10000000000) (1609034537/1250000000) hT hI4 (by norm_num)
  have e3 := icmul (-68982439/625000000) (342498243/2500000000) (((4:ℕ)):ℝ) (by positivity) hr4 (by norm_num)
  have hPR : (154969429/250000000) ≤ PRe 4 σ t ∧ PRe 4 σ t ≤ (3560567317/2500000000) := iadd (154969429/250000000) (3560567317/2500000000) (iadd (912812023/1250000000) (1609034537/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (14620339079/10000000000) (9584354767/5000000000) hT hS4 (by norm_num)
  have f2 := imul_py (-268172423/2000000000) (0) hM hI4 (by norm_num)
  have f3 := icmul (496681671/500000000) (1488151261/1250000000) (((4:ℕ)):ℝ) (by positivity) hi4 (by norm_num)
  have hPI : (2715128991/10000000000) ≤ PIm 4 σ t ∧ PIm 4 σ t ≤ (10575938229/10000000000) := isub (2715128991/10000000000) (10575938229/10000000000) (isub (14620339079/10000000000) (20509571649/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (154969429/250000000)^2 ≤ PRe 4 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (2715128991/10000000000)^2 ≤ PIm 4 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 4 σ t (7/8) (1) (6/5) (4987899/16777216) (154969429/250000000) (2715128991/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp4.2 hdR hdI (by norm_num)

theorem cover (σ t : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (1)) (h3 : (9/10) ≤ t) (h4 : t ≤ (6/5)) : ZC σ t := by
  rcases le_total t (21/20) with g1 | g1
  · 
    rcases le_total σ (7/8) with g2 | g2
    · 
      rcases le_total t (39/40) with g3 | g3
      · 
        exact bx0 σ t h1 g2 h3 g3
      · 
        exact bx1 σ t h1 g2 g3 g1
    · 
      exact bx2 σ t g2 h2 h3 g1
  · 
    rcases le_total σ (7/8) with g4 | g4
    · 
      rcases le_total t (9/8) with g5 | g5
      · 
        rcases le_total σ (13/16) with g6 | g6
        · 
          exact bx3 σ t h1 g6 g1 g5
        · 
          exact bx4 σ t g6 g4 g1 g5
      · 
        rcases le_total σ (13/16) with g7 | g7
        · 
          exact bx5 σ t h1 g7 g5 h4
        · 
          exact bx6 σ t g7 g4 g5 h4
    · 
      exact bx7 σ t g4 h2 g1 h4

theorem zeta_ne_zero_rect (s : ℂ) : (3/4) ≤ s.re → s.re < 1 → (9/10) ≤ |s.im| → |s.im| ≤ (6/5) → riemannZeta s ≠ 0 := by
  intro h1 h2 h0 h3
  exact zeta_of_ZC s (by linarith) h2 (cover s.re |s.im| h1 h2.le h0 h3)

end RB_T120_c96
end EM

#print axioms EM.RB_T120_c96.zeta_ne_zero_rect
