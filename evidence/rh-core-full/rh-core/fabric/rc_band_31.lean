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

theorem emD_bound_strict (a : ℝ) (ha : 0 < a) (s : ℂ) (hs0 : 0 < s.re) (hs : s ≠ 1) :
    ‖emD a s‖ < ‖s‖ * ((a ^ (-s.re) - (a + 1) ^ (-s.re)) / s.re) := by
  have hsn : 0 < ‖s‖ := norm_pos_iff.2 (by rintro rfl; simp at hs0)
  rw [emD_integral a ha s hs, norm_mul]
  apply mul_lt_mul_of_pos_left _ hsn
  have hc1 : ContinuousOn (fun u : ℝ => (u - a) * u ^ (-(s.re + 1))) (Set.Icc a (a+1)) := by
    intro u hu
    have hup : 0 < u := lt_of_lt_of_le ha hu.1
    exact ((continuousAt_id.sub continuousAt_const).mul
      (Real.continuousAt_rpow_const _ _ (Or.inl hup.ne'))).continuousWithinAt
  have hc2 : ContinuousOn (fun u : ℝ => u ^ (-(s.re + 1))) (Set.Icc a (a+1)) := by
    intro u hu
    have hup : 0 < u := lt_of_lt_of_le ha hu.1
    exact (Real.continuousAt_rpow_const _ _ (Or.inl hup.ne')).continuousWithinAt
  have hle := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume)
    (f := fun u : ℝ => (((u - a : ℝ)) : ℂ) * (u : ℂ) ^ (-s - 1))
    (g := fun u : ℝ => (u - a) * u ^ (-(s.re + 1))) (a := a) (b := a + 1) (by linarith)
    (Filter.Eventually.of_forall (fun u hu => by
      have hup : 0 < u := lt_of_lt_of_le ha hu.1.le
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hup, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [hu.1])]
      have : (-s - 1).re = -(s.re + 1) := by simp; ring
      rw [this]))
    (hc1.intervalIntegrable_of_Icc (by linarith))
  have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (show a < a + 1 by linarith) hc1 hc2
    (fun u hu => by
      have hup : 0 < u := lt_of_lt_of_le ha hu.1.le
      have hp : 0 ≤ u ^ (-(s.re + 1)) := by positivity
      nlinarith [hu.2])
    ⟨a, ⟨le_rfl, by linarith⟩, by simp; positivity⟩
  refine lt_of_le_of_lt hle (lt_of_lt_of_le hlt (le_of_eq ?_))
  rw [integral_rpow (Or.inr ⟨by linarith, by
    rw [Set.uIcc_of_le (by linarith)]; intro h; linarith [h.1]⟩)]
  have : -(s.re + 1) + 1 = -s.re := by ring
  rw [this]
  field_simp
  ring

theorem emTail_bound_strict (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (hs0 : 0 < s.re) (hs : s ≠ 1) :
    ‖emTail N s‖ < ‖s‖ * (N:ℝ) ^ (-s.re) / s.re := by
  have ht := tele_real N hN s.re hs0
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  unfold emTail
  refine lt_of_le_of_lt (norm_tsum_le_tsum_norm (emTail_summable N hN s hs0 hs).norm) ?_
  have h0 : ‖emD ((N:ℝ) + (0:ℕ)) s‖ <
      ‖s‖ / s.re * (((N:ℝ) + (0:ℕ)) ^ (-s.re) - ((N:ℝ) + (0+1:ℕ)) ^ (-s.re)) := by
    have := emD_bound_strict ((N:ℝ) + (0:ℕ)) (by simp; linarith) s hs0 hs
    refine this.trans_le (le_of_eq ?_)
    push_cast; ring_nf
  refine lt_of_lt_of_le (Summable.tsum_lt_tsum (i := 0) (emD_shift_bound N hN s hs0 hs) h0
    (emTail_summable N hN s hs0 hs).norm (ht.1.mul_left _)) (le_of_eq ?_)
  rw [tsum_mul_left, ht.2]; ring

/-- R3 (general form): ζ(s) ≠ 0 when 0 < Re s, s ≠ 1 and ‖s - 1‖ ≤ Re s. -/
theorem zeta_ne_zero_of_norm_sub_one_le (s : ℂ) (h0 : 0 < s.re) (h1 : s ≠ 1)
    (h : ‖s - 1‖ ≤ s.re) : riemannZeta s ≠ 0 := by
  intro hz
  have e := zeta_euler_maclaurin 1 le_rfl s h0 h1
  rw [hz] at e
  have hb := emTail_bound_strict 1 le_rfl s h0 h1
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.2 h1
  have hT : emTail 1 s = s / (s - 1) := by
    unfold emTail
    simp only [Nat.cast_one] at e ⊢
    simp at e
    have eT : ∑' (k : ℕ), emD (1 + (k:ℝ)) s = 1 + (s - 1)⁻¹ := by linear_combination e
    rw [eT, eq_div_iff hs1]
    field_simp
    ring
  rw [hT, norm_div] at hb
  simp at hb
  have hn1 : 0 < ‖s - 1‖ := norm_pos_iff.2 hs1
  have hsn : 0 < ‖s‖ := norm_pos_iff.2 (by rintro rfl; simp at h0)
  rw [div_lt_div_iff₀ hn1 h0] at hb
  nlinarith

/-- R3 (THE CARVE): a parabola-shaped zero-free region inside Q. -/
theorem zeta_ne_zero_parabola (s : ℂ) (h1 : 1 / 2 < s.re) (h2 : s.re < 1)
    (h3 : s.im ^ 2 ≤ 2 * s.re - 1) : riemannZeta s ≠ 0 := by
  have hs1 : s ≠ 1 := by rintro rfl; simp at h2
  apply zeta_ne_zero_of_norm_sub_one_le s (by linarith) hs1
  have hsq : ‖s - 1‖ ^ 2 = (s.re - 1) ^ 2 + s.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have hn := norm_nonneg (s - 1)
  nlinarith

theorem emD_bound_half (a : ℝ) (ha : 0 < a) (s : ℂ) (hs0 : 0 < s.re) (hs : s ≠ 1) :
    ‖emD a s‖ ≤ ‖s‖ * (a ^ (-(s.re + 1)) / 2) := by
  rw [emD_integral a ha s hs, norm_mul]
  gcongr
  have hle := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume)
    (f := fun u : ℝ => (((u - a : ℝ)) : ℂ) * (u : ℂ) ^ (-s - 1))
    (g := fun u : ℝ => (u - a) * a ^ (-(s.re + 1))) (a := a) (b := a + 1) (by linarith)
    (Filter.Eventually.of_forall (fun u hu => by
      have hup : 0 < u := lt_of_lt_of_le ha hu.1.le
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hup, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [hu.1])]
      have : (-s - 1).re = -(s.re + 1) := by simp; ring
      rw [this]
      have h1 : u ^ (-(s.re + 1)) ≤ a ^ (-(s.re + 1)) :=
        Real.rpow_le_rpow_of_nonpos ha hu.1.le (by linarith)
      have h2 : 0 ≤ u - a := by linarith [hu.1]
      exact mul_le_mul_of_nonneg_left h1 h2))
    (((continuous_id.sub continuous_const).mul continuous_const).intervalIntegrable _ _)
  refine hle.trans (le_of_eq ?_)
  have hI : ∫ x in a..(a+1), (x - a) = 1/2 := by
    rw [intervalIntegral.integral_comp_sub_right (fun x => x)]
    simp [integral_id]
  rw [intervalIntegral.integral_mul_const, hI]
  ring

theorem pgen_tele (σ : ℝ) (hσ : 0 < σ) (n : ℝ) (hn : 1 ≤ n) :
    (n + 1) ^ (-(σ+1)) ≤ (n ^ (-σ) - (n + 1) ^ (-σ)) / σ := by
  have hc : ContinuousOn (fun u : ℝ => u ^ (-(σ+1))) (Set.uIcc n (n+1)) := by
    intro u hu
    rw [Set.uIcc_of_le (by linarith)] at hu
    have hup : 0 < u := by linarith [hu.1]
    exact (Real.continuousAt_rpow_const _ _ (Or.inl hup.ne')).continuousWithinAt
  have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (show n ≤ n + 1 by linarith)
    (intervalIntegrable_const (c := (n + 1) ^ (-(σ+1)))) hc.intervalIntegrable
    (fun u hu => Real.rpow_le_rpow_of_nonpos (by linarith [hu.1]) hu.2 (by linarith))
  rw [intervalIntegral.integral_const, integral_rpow (Or.inr ⟨by intro h; linarith, by
    rw [Set.uIcc_of_le (by linarith)]; intro h; linarith [h.1]⟩)] at hmono
  have e : -(σ+1) + 1 = -σ := by ring
  rw [e] at hmono
  simp only [add_sub_cancel_left, smul_eq_mul, one_mul] at hmono
  have e2 : ((n + 1) ^ (-σ) - n ^ (-σ)) / (-σ) = (n ^ (-σ) - (n + 1) ^ (-σ)) / σ := by
    rw [div_neg, ← neg_div, neg_sub]
  linarith

theorem sumgen (σ : ℝ) (hσ : 0 < σ) : Summable (fun k : ℕ => ((k:ℝ) + 1) ^ (-(σ+1))) ∧
    ∑' k : ℕ, ((k:ℝ) + 1) ^ (-(σ+1)) ≤ 1 + 1 / σ := by
  have hs : Summable (fun k : ℕ => ((k:ℝ) + 1) ^ (-(σ+1))) := by
    have h := (Real.summable_nat_rpow (p := -(σ+1))).2 (by linarith)
    have := (summable_nat_add_iff 1).2 h
    simpa using this
  refine ⟨hs, ?_⟩
  have ht := tele_real 1 le_rfl σ hσ
  have hsplit := hs.sum_add_tsum_nat_add 1
  have hb : ∀ k : ℕ, ((((k + 1 : ℕ) : ℝ)) + 1) ^ (-(σ+1)) ≤
      1 / σ * ((((1:ℕ):ℝ) + k) ^ (-σ) - (((1:ℕ):ℝ) + (k+1:ℕ)) ^ (-σ)) := by
    intro k
    have hk := (Nat.cast_nonneg k : (0:ℝ) ≤ k)
    have := pgen_tele σ hσ ((1:ℝ) + k) (by linarith)
    have e1 : (((k + 1 : ℕ) : ℝ)) + 1 = (1:ℝ) + k + 1 := by push_cast; ring
    have e2 : (((1:ℕ):ℝ) + (k+1:ℕ)) = (1:ℝ) + k + 1 := by push_cast; ring
    have e3 : (((1:ℕ):ℝ) + k) = (1:ℝ) + k := by push_cast; ring
    rw [e1, e2, e3]
    rw [one_div_mul_eq_div]
    exact this
  have hs2 : Summable (fun k : ℕ => ((((k + 1 : ℕ) : ℝ)) + 1) ^ (-(σ+1))) :=
    (summable_nat_add_iff 1).2 hs
  have hle := Summable.tsum_le_tsum hb hs2 (ht.1.mul_left (1 / σ))
  rw [tsum_mul_left, ht.2] at hle
  beta_reduce at hsplit
  rw [← hsplit, Finset.sum_range_one]
  have f0 : (((0:ℕ):ℝ) + 1) ^ (-(σ+1)) = 1 := by simp
  rw [f0]
  simp only [Nat.cast_one, Real.one_rpow, mul_one] at hle
  linarith
theorem sumgen2 (σ : ℝ) (hσ : 0 < σ) :
    ∑' k : ℕ, ((k:ℝ) + 1) ^ (-(σ+1)) ≤ 1 + 2 ^ (-(σ+1)) + 2 ^ (-σ) / σ := by
  have hs := (sumgen σ hσ).1
  have ht := tele_real 2 (by norm_num) σ hσ
  have hsplit := hs.sum_add_tsum_nat_add 2
  have hb : ∀ k : ℕ, ((((k + 2 : ℕ) : ℝ)) + 1) ^ (-(σ+1)) ≤
      1 / σ * ((((2:ℕ):ℝ) + k) ^ (-σ) - (((2:ℕ):ℝ) + (k+1:ℕ)) ^ (-σ)) := by
    intro k
    have hk := (Nat.cast_nonneg k : (0:ℝ) ≤ k)
    have := pgen_tele σ hσ ((2:ℝ) + k) (by linarith)
    have e1 : (((k + 2 : ℕ) : ℝ)) + 1 = (2:ℝ) + k + 1 := by push_cast; ring
    have e2 : (((2:ℕ):ℝ) + (k+1:ℕ)) = (2:ℝ) + k + 1 := by push_cast; ring
    have e3 : (((2:ℕ):ℝ) + k) = (2:ℝ) + k := by push_cast; ring
    rw [e1, e2, e3, one_div_mul_eq_div]
    exact this
  have hs2 : Summable (fun k : ℕ => ((((k + 2 : ℕ) : ℝ)) + 1) ^ (-(σ+1))) :=
    (summable_nat_add_iff 2).2 hs
  have hle := Summable.tsum_le_tsum hb hs2 (ht.1.mul_left (1 / σ))
  rw [tsum_mul_left, ht.2] at hle
  beta_reduce at hsplit
  rw [← hsplit, Finset.sum_range_succ, Finset.sum_range_one]
  have f0 : (((0:ℕ):ℝ) + 1) ^ (-(σ+1)) = 1 := by simp
  have f1 : (((1:ℕ):ℝ) + 1) ^ (-(σ+1)) = 2 ^ (-(σ+1)) := by norm_num
  rw [f0, f1]
  have : 1 / σ * ((2:ℕ):ℝ) ^ (-σ) = 2 ^ (-σ) / σ := by push_cast; ring
  linarith
end EM

namespace RCL

/-- log(1-x) enclosure from the Mercator series (Mathlib's abs_log_sub_add_sum_range_le). -/
theorem log_one_sub_encl (x : ℝ) (n : ℕ) (h0 : 0 ≤ x) (h1 : x < 1) (lo hi : ℝ)
    (hlo : lo ≤ -(∑ i ∈ Finset.range n, x^(i+1)/(i+1)) - x^(n+1)/(1-x))
    (hhi : -(∑ i ∈ Finset.range n, x^(i+1)/(i+1)) + x^(n+1)/(1-x) ≤ hi) :
    lo ≤ Real.log (1 - x) ∧ Real.log (1 - x) ≤ hi := by
  have hx : |x| < 1 := by rw [abs_of_nonneg h0]; exact h1
  have h := Real.abs_log_sub_add_sum_range_le hx n
  rw [abs_of_nonneg h0] at h
  have := abs_le.1 h
  constructor <;> linarith [this.1, this.2]

theorem log3_encl : (10986122883/10000000000 : ℝ) < Real.log 3 ∧ Real.log 3 < 10986122890/10000000000 := by
  have e := log_one_sub_encl (1/3) 40 (by norm_num) (by norm_num) (-(4054651081081644/10000000000000000)) (-(4054651081081643/10000000000000000))
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
  have h23 : Real.log (1 - 1/3) = Real.log 2 - Real.log 3 := by
    rw [show (1:ℝ) - 1/3 = 2/3 by norm_num, Real.log_div (by norm_num) (by norm_num)]
  rw [h23] at e
  have l0 := Real.log_two_gt_d9
  have l1 := Real.log_two_lt_d9
  constructor <;> linarith [e.1, e.2]


theorem log5_encl : (16094379118/10000000000 : ℝ) < Real.log 5 ∧ Real.log 5 < 16094379131/10000000000 := by
  have e := log_one_sub_encl (1/5) 40 (by norm_num) (by norm_num) (-(2231435513142098/10000000000000000)) (-(2231435513142097/10000000000000000))
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
  have h : Real.log (1 - 1/5) = 2 * Real.log 2 - Real.log 5 := by
    rw [show (1:ℝ) - 1/5 = 2^2/5 by norm_num, Real.log_div (by norm_num) (by norm_num), Real.log_pow]; push_cast; ring
  rw [h] at e
  have l0 := Real.log_two_gt_d9
  have l1 := Real.log_two_lt_d9
  constructor <;> linarith [e.1, e.2]

theorem log7_encl : (19459101482/10000000000 : ℝ) < Real.log 7 ∧ Real.log 7 < 19459101499/10000000000 := by
  have e := log_one_sub_encl (1/8) 40 (by norm_num) (by norm_num) (-(1335313926245227/10000000000000000)) (-(1335313926245226/10000000000000000))
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
  have h : Real.log (1 - 1/8) = Real.log 7 - 3 * Real.log 2 := by
    rw [show (1:ℝ) - 1/8 = 7/2^3 by norm_num, Real.log_div (by norm_num) (by norm_num), Real.log_pow]; push_cast; ring
  rw [h] at e
  have l0 := Real.log_two_gt_d9
  have l1 := Real.log_two_lt_d9
  constructor <;> linarith [e.1, e.2]

end RCL

namespace EM
open Complex

noncomputable def Rr (σ t : ℝ) : ℝ := (σ-1) + (2:ℝ)^(-σ)*((σ+1)*Real.cos (t*Real.log 2) + t*Real.sin (t*Real.log 2))
noncomputable def Ii (σ t : ℝ) : ℝ := t + (2:ℝ)^(-σ)*(t*Real.cos (t*Real.log 2) - (σ+1)*Real.sin (t*Real.log 2))
def CN2 (σ t : ℝ) : Prop := (σ^2+t^2)*((σ-1)^2+t^2)*((2:ℝ)^(-σ))^2 < σ^2*(Rr σ t^2 + Ii σ t^2)

theorem CN2_of_abs (σ t : ℝ) (h : CN2 σ |t|) : CN2 σ t := by
  unfold CN2 Rr Ii at *
  rcases abs_cases t with ⟨h1, _⟩ | ⟨h1, _⟩
  · rw [h1] at h; exact h
  · rw [h1] at h
    simp only [neg_mul, Real.cos_neg, Real.sin_neg, sq_abs, neg_sq] at h ⊢
    nlinarith [h]

theorem w_eq (s : ℂ) : (2:ℂ)^(-s) = ⟨(2:ℝ)^(-s.re)*Real.cos (s.im*Real.log 2), -((2:ℝ)^(-s.re)*Real.sin (s.im*Real.log 2))⟩ := by
  rw [Complex.cpow_def_of_ne_zero (by norm_num)]
  have hre : (Complex.log 2).re = Real.log 2 := by
    rw [Complex.log_re]; simp
  have him : (Complex.log 2).im = 0 := by
    rw [Complex.log_im]; simpa using Complex.arg_ofReal_of_nonneg (x := 2) (by norm_num)
  rw [Real.rpow_def_of_pos (by norm_num)]
  apply Complex.ext
  · simp [Complex.exp_re, hre, him, mul_comm]
  · simp [Complex.exp_im, hre, him, mul_comm]
theorem zeta_ne_zero_N2 (s : ℂ) (h0 : 0 < s.re) (h1 : s ≠ 1) (hC : CN2 s.re s.im) :
    riemannZeta s ≠ 0 := by
  apply zeta_ne_zero_of_main_gt 2 (by norm_num) s h0 h1
  have hu : s - 1 ≠ 0 := sub_ne_zero.2 h1
  set w : ℂ := (2:ℂ)^(-s) with hw
  have h2 : (2:ℂ)^(1-s) = 2*w := by
    rw [hw, Complex.cpow_sub _ _ (by norm_num), Complex.cpow_neg, Complex.cpow_one]; ring
  have h3 : (1:ℂ)/(((1:ℕ):ℂ)+1)^s = w := by
    rw [hw, Complex.cpow_neg]; norm_num
  have hsum : ∑ n ∈ Finset.range 2, 1 / ((n : ℂ) + 1) ^ s + ((2:ℕ) : ℂ) ^ (1 - s) / (s - 1)
      = ((s - 1) + w * (s + 1)) / (s - 1) := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.cast_ofNat, h2]
    simp only [Nat.cast_zero, zero_add, Complex.one_cpow, div_one] 
    rw [h3]
    field_simp
    ring
  rw [hsum, norm_div]
  have hwre : w.re = (2:ℝ)^(-s.re)*Real.cos (s.im*Real.log 2) := by rw [hw, w_eq]
  have hwim : w.im = -((2:ℝ)^(-s.re)*Real.sin (s.im*Real.log 2)) := by rw [hw, w_eq]
  have hQ : ‖(s - 1) + w * (s + 1)‖^2 = Rr s.re s.im ^2 + Ii s.re s.im ^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.one_re, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.one_im, hwre, hwim]
    unfold Rr Ii
    ring
  have hs2 : ‖s‖^2 = s.re^2 + s.im^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hu2 : ‖s - 1‖^2 = (s.re-1)^2 + s.im^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have hun : 0 < ‖s - 1‖ := norm_pos_iff.2 hu
  simp only [Nat.cast_ofNat]
  rw [div_lt_div_iff₀ h0 hun]
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  have : (‖s‖ * 2 ^ (-s.re) * ‖s - 1‖)^2 = (s.re^2 + s.im^2) * ((s.re-1)^2 + s.im^2) * ((2:ℝ)^(-s.re))^2 := by
    rw [mul_pow, mul_pow, hs2, hu2]; ring
  rw [this, mul_pow, hQ]
  unfold CN2 at hC
  linarith
theorem two_rpow_lo (q : ℝ) (k m : ℕ) (hq : 0 ≤ q) (hm : 0 < m) (h : q^m * 2^k ≤ 1) :
    q ≤ (2:ℝ)^(-((k:ℝ)/m)) := by
  have h2 : (0:ℝ) < 2^k := by positivity
  have e : ((2:ℝ)^(-((k:ℝ)/m)))^m = 1 / 2^k := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have : -((k:ℝ)/m) * m = -(k:ℝ) := by field_simp
    rw [this, Real.rpow_neg (by norm_num), Real.rpow_natCast]; simp
  have hp : 0 ≤ (2:ℝ)^(-((k:ℝ)/m)) := by positivity
  by_contra hc
  push_neg at hc
  have := pow_lt_pow_left₀ hc hp (Nat.pos_iff_ne_zero.1 hm)
  rw [e] at this
  have h3 : q^m ≤ 1 / 2^k := by rw [le_div_iff₀ h2]; exact h
  linarith

theorem two_rpow_hi (q : ℝ) (k m : ℕ) (hq : 0 ≤ q) (hm : 0 < m) (h : 1 ≤ q^m * 2^k) :
    (2:ℝ)^(-((k:ℝ)/m)) ≤ q := by
  have h2 : (0:ℝ) < 2^k := by positivity
  have e : ((2:ℝ)^(-((k:ℝ)/m)))^m = 1 / 2^k := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have : -((k:ℝ)/m) * m = -(k:ℝ) := by field_simp
    rw [this, Real.rpow_neg (by norm_num), Real.rpow_natCast]; simp
  by_contra hc
  push_neg at hc
  have := pow_lt_pow_left₀ hc hq (Nat.pos_iff_ne_zero.1 hm)
  rw [e] at this
  have h3 : 1 / 2^k ≤ q^m := by rw [div_le_iff₀ h2]; linarith
  linarith

theorem sqaux (a σ R Iv Rl Il : ℝ) (ha : 0 ≤ a) (h1 : a * Rl ≤ σ * R) (h2 : a * Il ≤ σ * Iv)
    (h3 : 0 ≤ a * Rl) (h4 : 0 ≤ a * Il) : a^2*(Rl^2 + Il^2) ≤ σ^2*(R^2+Iv^2) := by
  have e1 := pow_le_pow_left₀ h3 h1 2
  have e2 := pow_le_pow_left₀ h4 h2 2
  rw [mul_pow] at e1 e2 
  rw [mul_pow] at e1 e2
  nlinarith



noncomputable def emE (a : ℝ) (s : ℂ) : ℂ :=
  emD a s - ((((a:ℝ):ℂ) ^ (-s) - (((a + 1 : ℝ)) : ℂ) ^ (-s)) / 2)

theorem cpow_one_sub_eq (y : ℝ) (hy : 0 < y) (s : ℂ) : (y:ℂ) ^ (1 - s) = (y:ℂ) * (y:ℂ) ^ (-s) := by
  have hy0 : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  rw [show 1 - s = -s + 1 by ring, Complex.cpow_add _ _ hy0, Complex.cpow_one]; ring

theorem emE_integral (a : ℝ) (ha : 0 < a) (s : ℂ) (hs : s ≠ 1) :
    emE a s = s * (s + 1) * ∫ u in a..(a+1), ((((u - a) * (u - a - 1) / 2 : ℝ)) : ℂ) * (u : ℂ) ^ (-s - 2) := by
  have h1s : (1 - s) ≠ 0 := sub_ne_zero.2 (Ne.symm hs)
  set P : ℝ → ℂ := fun u => ((((u - a) * (u - a - 1) / 2 : ℝ)) : ℂ) with hP
  set F : ℝ → ℂ := fun u => s * (u : ℂ) ^ (1 - s) / (1 - s) + (((a + 1/2 : ℝ)) : ℂ) * (u : ℂ) ^ (-s)
      - s * P u * (u : ℂ) ^ (-s - 1) with hF
  have hd : ∀ x ∈ Set.uIcc a (a+1), HasDerivAt F (s * (s + 1) * (P x * (x : ℂ) ^ (-s - 2))) x := by
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    have hxp : 0 < x := lt_of_lt_of_le ha hx.1
    have hsl := Complex.ofReal_mem_slitPlane.2 hxp
    have d1 := (Complex.hasStrictDerivAt_cpow_const (c := 1 - s) hsl).hasDerivAt.comp_ofReal
    have d2 := (Complex.hasStrictDerivAt_cpow_const (c := -s) hsl).hasDerivAt.comp_ofReal
    have d3 := (Complex.hasStrictDerivAt_cpow_const (c := -s - 1) hsl).hasDerivAt.comp_ofReal
    have dPr : HasDerivAt (fun u : ℝ => (u - a) * (u - a - 1) / 2) (x - a - 1/2) x := by
      have := (((hasDerivAt_id' x).sub_const a).mul ((hasDerivAt_id' x).sub_const (a + 1))).div_const 2
      convert this using 1
      · funext u; simp only [Pi.mul_apply]; ring
      · ring
    have dP : HasDerivAt P (((x - a - 1/2 : ℝ)) : ℂ) x := by
      have := dPr.ofReal_comp
      simpa [hP] using this
    have := (((d1.const_mul s).div_const (1 - s)).add (d2.const_mul (((a + 1/2 : ℝ)) : ℂ))).sub
      ((dP.const_mul s).mul d3)
    convert this using 1
    have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hxp.ne'
    have e1 : (1 - s - 1) = -s := by ring
    have e2 : (-s - 1 - 1) = -s - 2 := by ring
    have p1 : (x : ℂ) ^ (-s) = (x : ℂ) ^ (-s - 2) * x * x := by
      rw [show -s = (-s - 2) + 1 + 1 by ring, Complex.cpow_add _ _ hx0, Complex.cpow_add _ _ hx0,
        Complex.cpow_one]; ring_nf
    have p2 : (x : ℂ) ^ (-s - 1) = (x : ℂ) ^ (-s - 2) * x := by
      rw [show -s - 1 = (-s - 2) + 1 by ring, Complex.cpow_add _ _ hx0, Complex.cpow_one]
    rw [e1, e2, p2, p1]
    simp only [hP]
    field_simp
    push_cast
    ring
  have hcont : ContinuousOn (fun x : ℝ => s * (s + 1) * (P x * (x : ℂ) ^ (-s - 2))) (Set.uIcc a (a+1)) := by
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    have hxp : 0 < x := lt_of_lt_of_le ha hx.1
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.mul continuousAt_const
    apply ContinuousAt.mul (by simp only [hP]; fun_prop)
    exact (Complex.hasStrictDerivAt_cpow_const (c := -s - 2) (Complex.ofReal_mem_slitPlane.2 hxp)).hasDerivAt.continuousAt.comp Complex.continuous_ofReal.continuousAt
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable)
  rw [intervalIntegral.integral_const_mul] at hI
  rw [hI]
  have hPa : P a = 0 := by simp [hP]
  have hPb : P (a + 1) = 0 := by simp [hP]
  simp only [hF, hPa, hPb, mul_zero, zero_mul, sub_zero]
  unfold emE emD
  rw [cpow_one_sub_eq a ha, cpow_one_sub_eq (a+1) (by linarith)]
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.2 hs
  field_simp
  push_cast
  ring

theorem int_bump (a : ℝ) : ∫ x in a..(a+1), (x - a) * (a + 1 - x) / 2 = 1/12 := by
  have h := intervalIntegral.integral_comp_sub_right (fun x : ℝ => x * (1 - x) / 2) (a := a) (b := a + 1) a
  simp only [sub_self, add_sub_cancel_left] at h
  have e : (fun x : ℝ => (x - a) * (a + 1 - x) / 2) = fun x => (x - a) * (1 - (x - a)) / 2 := by
    ext x; ring
  rw [e, h]
  have e2 : (fun x : ℝ => x * (1 - x) / 2) = fun x => x / 2 - x ^ 2 / 2 := by ext x; ring
  rw [e2]
  have hd : ∀ x ∈ Set.uIcc (0:ℝ) 1, HasDerivAt (fun x : ℝ => x^2/4 - x^3/6) (x / 2 - x ^ 2 / 2) x := by
    intro x _
    have := ((hasDerivAt_pow 2 x).div_const 4).sub ((hasDerivAt_pow 3 x).div_const 6)
    convert this using 1; push_cast; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous (fun x : ℝ => x / 2 - x ^ 2 / 2)).intervalIntegrable _ _)]
  norm_num

theorem emE_bound (a : ℝ) (ha : 0 < a) (s : ℂ) (hs0 : 0 < s.re) (hs : s ≠ 1) :
    ‖emE a s‖ ≤ ‖s‖ * ‖s + 1‖ * (a ^ (-(s.re + 2)) / 12) := by
  rw [emE_integral a ha s hs, norm_mul, norm_mul]
  gcongr
  have hle := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume)
    (f := fun u : ℝ => ((((u - a) * (u - a - 1) / 2 : ℝ)) : ℂ) * (u : ℂ) ^ (-s - 2))
    (g := fun u : ℝ => (u - a) * (a + 1 - u) / 2 * a ^ (-(s.re + 2))) (a := a) (b := a + 1) (by linarith)
    (Filter.Eventually.of_forall (fun u hu => by
      have hup : 0 < u := lt_of_lt_of_le ha hu.1.le
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hup, Complex.norm_real,
        Real.norm_eq_abs]
      have : (-s - 2).re = -(s.re + 2) := by simp; ring
      rw [this]
      have h1 : u ^ (-(s.re + 2)) ≤ a ^ (-(s.re + 2)) :=
        Real.rpow_le_rpow_of_nonpos ha hu.1.le (by linarith)
      have hab : |(u - a) * (u - a - 1) / 2| = (u - a) * (a + 1 - u) / 2 := by
        rw [abs_of_nonpos]
        · ring
        · have h3 : 0 ≤ u - a := by linarith [hu.1]
          have h4 : u - a - 1 ≤ 0 := by linarith [hu.2]
          have := mul_nonpos_of_nonneg_of_nonpos h3 h4
          linarith
      rw [hab]
      have h2 : 0 ≤ (u - a) * (a + 1 - u) / 2 := by
        have h3 : 0 ≤ u - a := by linarith [hu.1]
        have h4 : 0 ≤ a + 1 - u := by linarith [hu.2]
        positivity
      exact mul_le_mul_of_nonneg_left h1 h2))
    ((by fun_prop : Continuous (fun u : ℝ => (u - a) * (a + 1 - u) / 2 * a ^ (-(s.re + 2)))).intervalIntegrable _ _)
  refine hle.trans (le_of_eq ?_)
  rw [intervalIntegral.integral_mul_const, int_bump]
  ring

theorem sum_sig2 (N : ℕ) (hN : 1 ≤ N) (σ : ℝ) (hσ : 0 < σ) :
    Summable (fun k : ℕ => ((N:ℝ) + k) ^ (-(σ+2))) ∧
    ∑' k : ℕ, ((N:ℝ) + k) ^ (-(σ+2)) ≤ (N:ℝ) ^ (-(σ+2)) + (N:ℝ) ^ (-(σ+1)) / (σ+1) := by
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have ht := tele_real N hN (σ+1) (by linarith)
  have hb : ∀ k : ℕ, ((N:ℝ) + (k+1:ℕ)) ^ (-(σ+2)) ≤
      1 / (σ+1) * (((N:ℝ) + k) ^ (-(σ+1)) - ((N:ℝ) + (k+1:ℕ)) ^ (-(σ+1))) := by
    intro k
    have hk := (Nat.cast_nonneg k : (0:ℝ) ≤ k)
    have := pgen_tele (σ+1) (by linarith) ((N:ℝ) + k) (by linarith)
    have e1 : ((N:ℝ) + (k+1:ℕ)) = (N:ℝ) + k + 1 := by push_cast; ring
    have e2 : -(σ+1+1) = -(σ+2) := by ring
    rw [e1, one_div_mul_eq_div]; rw [e2] at this; exact this
  have hnn : ∀ k : ℕ, 0 ≤ ((N:ℝ) + (k+1:ℕ)) ^ (-(σ+2)) := fun k => by positivity
  have hs1 : Summable (fun k : ℕ => ((N:ℝ) + (k+1:ℕ)) ^ (-(σ+2))) :=
    Summable.of_nonneg_of_le hnn hb (ht.1.mul_left _)
  have hs : Summable (fun k : ℕ => ((N:ℝ) + k) ^ (-(σ+2))) :=
    (summable_nat_add_iff 1).1 hs1
  refine ⟨hs, ?_⟩
  have hsplit := hs.sum_add_tsum_nat_add 1
  have hle := Summable.tsum_le_tsum hb hs1 (ht.1.mul_left (1 / (σ+1)))
  rw [tsum_mul_left, ht.2] at hle
  rw [← hsplit, Finset.sum_range_one]
  simp only [Nat.cast_zero, add_zero]
  have e3 : 1 / (σ + 1) * (N:ℝ) ^ (-(σ + 1)) = (N:ℝ) ^ (-(σ+1)) / (σ+1) := by ring
  rw [e3] at hle
  linarith

theorem emE_summable (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (hs0 : 0 < s.re) (hs : s ≠ 1) :
    Summable (fun k : ℕ => emE ((N:ℝ) + k) s) := by
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  refine Summable.of_norm_bounded (((sum_sig2 N hN s.re hs0).1.mul_left (‖s‖ * ‖s + 1‖ / 12))) ?_
  intro k
  have := emE_bound ((N:ℝ) + k) (by positivity) s hs0 hs
  refine this.trans (le_of_eq ?_); ring

theorem cpow_tend_zero (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (hs0 : 0 < s.re) :
    Filter.Tendsto (fun k : ℕ => ((((N:ℝ) + k : ℝ)) : ℂ) ^ (-s) / 2) Filter.atTop (nhds 0) := by
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h := (rpow_tend_zero N hN s.re hs0).div_const 2
  simp only [zero_div] at h
  refine h.congr (fun k => ?_)
  rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
  simp

theorem emTail_eq_E (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (hs0 : 0 < s.re) (hs : s ≠ 1) :
    emTail N s = ∑' k : ℕ, emE ((N:ℝ) + k) s + ((N:ℂ)) ^ (-s) / 2 := by
  set f : ℕ → ℂ := fun k => ((((N:ℝ) + k : ℝ)) : ℂ) ^ (-s) / 2 with hf
  have hD : ∀ k : ℕ, emD ((N:ℝ) + k) s = emE ((N:ℝ) + k) s + (f k - f (k+1)) := by
    intro k
    unfold emE
    simp only [hf]
    push_cast
    ring
  have hsD : Summable (fun k : ℕ => f k - f (k+1)) := by
    have := (emTail_summable N hN s hs0 hs).sub (emE_summable N hN s hs0 hs)
    refine this.congr (fun k => ?_)
    rw [hD k]; ring
  have htel := tele_tsum f 0 hsD (cpow_tend_zero N hN s hs0)
  unfold emTail
  rw [tsum_congr hD, (emE_summable N hN s hs0 hs).tsum_add hsD, htel]
  simp [hf]

theorem emE_tail_bound (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (hs0 : 0 < s.re) (hs : s ≠ 1) :
    ‖∑' k : ℕ, emE ((N:ℝ) + k) s‖ ≤
      ‖s‖ * ‖s + 1‖ / 12 * ((N:ℝ) ^ (-(s.re+2)) + (N:ℝ) ^ (-(s.re+1)) / (s.re+1)) := by
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hS := sum_sig2 N hN s.re hs0
  have hb : ∀ k : ℕ, ‖emE ((N:ℝ) + k) s‖ ≤ ‖s‖ * ‖s + 1‖ / 12 * ((N:ℝ) + k) ^ (-(s.re+2)) := by
    intro k
    have := emE_bound ((N:ℝ) + k) (by positivity) s hs0 hs
    refine this.trans (le_of_eq ?_); ring
  have hsn : Summable (fun k : ℕ => ‖emE ((N:ℝ) + k) s‖) :=
    Summable.of_nonneg_of_le (fun k => norm_nonneg _) hb (hS.1.mul_left _)
  refine (norm_tsum_le_tsum_norm hsn).trans ?_
  refine (Summable.tsum_le_tsum hb hsn (hS.1.mul_left _)).trans ?_
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hS.2 (by positivity)

/-- Second-order (trapezoid) Euler-Maclaurin certificate criterion. -/
theorem zeta_ne_zero_EM2 (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (h0 : 0 < s.re) (h1 : s ≠ 1)
    (h : ‖s‖ * ‖s + 1‖ / 12 * ((N:ℝ) ^ (-(s.re+2)) + (N:ℝ) ^ (-(s.re+1)) / (s.re+1)) <
      ‖∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ s - (N:ℂ) ^ (-s) / 2 + (N : ℂ) ^ (1 - s) / (s - 1)‖) :
    riemannZeta s ≠ 0 := by
  intro hz
  have e := zeta_euler_maclaurin N hN s h0 h1
  rw [hz] at e
  have hT := emTail_eq_E N hN s h0 h1
  have hb := emE_tail_bound N hN s h0 h1
  have : ∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ s - (N:ℂ) ^ (-s) / 2 + (N : ℂ) ^ (1 - s) / (s - 1)
      = ∑' k : ℕ, emE ((N:ℝ) + k) s := by
    unfold emTail at hT
    linear_combination -e + hT
  rw [this] at h
  linarith


/-! Certified trig enclosures, abs-free (every side condition is a rational inequality for norm_num). -/

theorem mul_lb (x y x0 x1 y0 y1 m : ℝ) (hx0 : x0 ≤ x) (hx1 : x ≤ x1) (hy0 : y0 ≤ y) (hy1 : y ≤ y1)
    (h1 : m ≤ x0*y0) (h2 : m ≤ x0*y1) (h3 : m ≤ x1*y0) (h4 : m ≤ x1*y1) : m ≤ x*y := by
  rcases le_total 0 x with hx | hx
  · rcases le_total 0 y0 with hy | hy
    · nlinarith [mul_le_mul_of_nonneg_left hy0 hx, mul_le_mul_of_nonneg_right hx0 hy]
    · nlinarith [mul_le_mul_of_nonneg_left hy0 hx, mul_le_mul_of_nonpos_right hx1 hy]
  · rcases le_total 0 y1 with hy | hy
    · nlinarith [mul_le_mul_of_nonpos_left hy1 hx, mul_le_mul_of_nonneg_right hx0 hy]
    · nlinarith [mul_le_mul_of_nonpos_left hy1 hx, mul_le_mul_of_nonpos_right hx1 hy]

theorem mul_ub (x y x0 x1 y0 y1 m : ℝ) (hx0 : x0 ≤ x) (hx1 : x ≤ x1) (hy0 : y0 ≤ y) (hy1 : y ≤ y1)
    (h1 : x0*y0 ≤ m) (h2 : x0*y1 ≤ m) (h3 : x1*y0 ≤ m) (h4 : x1*y1 ≤ m) : x*y ≤ m := by
  have := mul_lb (-x) y (-x1) (-x0) y0 y1 (-m) (by linarith) (by linarith) hy0 hy1
    (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith)
  nlinarith

theorem trig_base (y clo chi slo shi : ℝ) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (h1 : clo ≤ 1 - y^2/2 - y^4*(5/96)) (h2 : 1 - y^2/2 + y^4*(5/96) ≤ chi)
    (h3 : slo ≤ y - y^3/6 - y^4*(5/96)) (h4 : y - y^3/6 + y^4*(5/96) ≤ shi) :
    (clo ≤ Real.cos y ∧ Real.cos y ≤ chi) ∧ (slo ≤ Real.sin y ∧ Real.sin y ≤ shi) := by
  have hy : |y| ≤ 1 := by rw [abs_of_nonneg hy0]; exact hy1
  have hc := abs_le.1 (Real.cos_bound hy)
  have hs := abs_le.1 (Real.sin_bound hy)
  rw [abs_of_nonneg hy0] at hc hs
  exact ⟨⟨by linarith [hc.1], by linarith [hc.2]⟩, ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩

theorem trig_dbl (y c0 c1 s0 s1 Q0 Q1 c0' c1' s0' s1' : ℝ)
    (hc : c0 ≤ Real.cos y ∧ Real.cos y ≤ c1) (hs : s0 ≤ Real.sin y ∧ Real.sin y ≤ s1)
    (hQ0 : Q0 ≤ c0*c0 ∧ Q0 ≤ c0*c1 ∧ Q0 ≤ c1*c1 ∨ Q0 ≤ 0)
    (hQa : c0*c0 ≤ Q1) (hQb : c1*c1 ≤ Q1)
    (hc0 : c0' ≤ 2*Q0 - 1) (hc1 : 2*Q1 - 1 ≤ c1')
    (hm1 : s0' ≤ 2*(s0*c0)) (hm2 : s0' ≤ 2*(s0*c1)) (hm3 : s0' ≤ 2*(s1*c0)) (hm4 : s0' ≤ 2*(s1*c1))
    (hn1 : 2*(s0*c0) ≤ s1') (hn2 : 2*(s0*c1) ≤ s1') (hn3 : 2*(s1*c0) ≤ s1') (hn4 : 2*(s1*c1) ≤ s1') :
    (c0' ≤ Real.cos (2*y) ∧ Real.cos (2*y) ≤ c1') ∧ (s0' ≤ Real.sin (2*y) ∧ Real.sin (2*y) ≤ s1') := by
  set c := Real.cos y
  set s := Real.sin y
  have hcc_lo : Q0 ≤ c*c := by
    rcases hQ0 with ⟨h1, h2, h3⟩ | h
    · exact mul_lb c c c0 c1 c0 c1 Q0 hc.1 hc.2 hc.1 hc.2 h1 h2 (by linarith [mul_comm c0 c1]) h3
    · nlinarith [mul_self_nonneg c]
  have hcc_hi : c*c ≤ Q1 := by
    rcases le_total 0 c with h | h
    · rcases le_total 0 c0 with h' | h'
      · nlinarith [hc.1, hc.2]
      · nlinarith [hc.1, hc.2]
    · nlinarith [hc.1, hc.2]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [Real.cos_two_mul]; nlinarith
  · rw [Real.cos_two_mul]; nlinarith
  · rw [Real.sin_two_mul]
    have := mul_lb s c s0 s1 c0 c1 (s0'/2) hs.1 hs.2 hc.1 hc.2 (by linarith) (by linarith) (by linarith) (by linarith)
    linarith
  · rw [Real.sin_two_mul]
    have := mul_ub s c s0 s1 c0 c1 (s1'/2) hs.1 hs.2 hc.1 hc.2 (by linarith) (by linarith) (by linarith) (by linarith)
    linarith

/-- Lipschitz widening: an enclosure at x0 gives one at any x with |x - x0| ≤ δ. -/
theorem trig_shift (x x0 c0 c1 s0 s1 δ : ℝ)
    (hc : c0 ≤ Real.cos x0 ∧ Real.cos x0 ≤ c1) (hs : s0 ≤ Real.sin x0 ∧ Real.sin x0 ≤ s1)
    (hx1 : x0 - δ ≤ x) (hx2 : x ≤ x0 + δ) :
    (c0 - δ ≤ Real.cos x ∧ Real.cos x ≤ c1 + δ) ∧ (s0 - δ ≤ Real.sin x ∧ Real.sin x ≤ s1 + δ) := by
  have hd : |x - x0| ≤ δ := abs_le.2 ⟨by linarith, by linarith⟩
  have h1 := abs_le.1 ((Real.abs_cos_sub_cos_le x x0).trans hd)
  have h2 := abs_le.1 ((Real.abs_sin_sub_sin_le x x0).trans hd)
  exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, ⟨by linarith [h2.1], by linarith [h2.2]⟩⟩

/-- linear lower bound of r * X from a lower bound X0 of X and r ∈ [r0,r1], r0 > 0. -/
theorem scal_lb (r X r0 r1 X0 m : ℝ) (hr : r0 ≤ r ∧ r ≤ r1) (hr0 : 0 < r0) (hX : X0 ≤ X)
    (h1 : m ≤ r0*X0) (h2 : m ≤ r1*X0) : m ≤ r*X := by
  rcases le_total 0 X0 with h | h
  · nlinarith [mul_le_mul_of_nonneg_right hr.1 h, mul_le_mul_of_nonneg_left hX (le_trans hr0.le hr.1)]
  · nlinarith [mul_le_mul_of_nonpos_right hr.2 h, mul_le_mul_of_nonneg_left hX (le_trans hr0.le hr.1)]



/-! General-N projection certificate for the second-order Euler-Maclaurin criterion. -/

theorem cpow_nat_neg (n : ℕ) (hn : 0 < n) (s : ℂ) :
    ((n:ℂ))^(-s) = ⟨(n:ℝ)^(-s.re)*Real.cos (s.im*Real.log n), -((n:ℝ)^(-s.re)*Real.sin (s.im*Real.log n))⟩ := by
  have hn0 : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hnr : (0:ℝ) < n := by exact_mod_cast hn
  rw [Complex.cpow_def_of_ne_zero hn0]
  have hre : (Complex.log (n:ℂ)).re = Real.log n := by
    rw [Complex.log_re]; simp
  have him : (Complex.log (n:ℂ)).im = 0 := by
    rw [Complex.log_im]
    have := Complex.arg_ofReal_of_nonneg (x := (n:ℝ)) hnr.le
    simpa using this
  rw [Real.rpow_def_of_pos hnr]
  apply Complex.ext
  · simp [Complex.exp_re, hre, him, mul_comm]
  · simp [Complex.exp_im, hre, him, mul_comm]

/-- projection of z * n^(-s) onto (α, β). -/
noncomputable def tproj (α β : ℝ) (n : ℕ) (u v σ τ : ℝ) : ℝ :=
  (n:ℝ)^(-σ) * (Real.cos (τ*Real.log n) * (α*u + β*v) + Real.sin (τ*Real.log n) * (α*v - β*u))

theorem tproj_eq (α β : ℝ) (n : ℕ) (hn : 0 < n) (z s : ℂ) :
    α * (z * ((n:ℂ))^(-s)).re + β * (z * ((n:ℂ))^(-s)).im = tproj α β n z.re z.im s.re s.im := by
  rw [cpow_nat_neg n hn s]
  simp only [Complex.mul_re, Complex.mul_im]
  unfold tproj
  ring

/-- Main sum times (s - 1), split as N-1 plain terms plus the corrected last term. -/
theorem mainQ_eq (M : ℕ) (s : ℂ) (h1 : s ≠ 1) :
    (s - 1) * (∑ n ∈ Finset.range (M+1), 1 / ((n : ℂ) + 1) ^ s - (((M+1:ℕ)):ℂ) ^ (-s) / 2
        + (((M+1:ℕ)) : ℂ) ^ (1 - s) / (s - 1))
      = ∑ n ∈ Finset.range M, (s - 1) * (((n+1:ℕ)):ℂ)^(-s)
        + ((s - 1)/2 + ((M+1:ℕ):ℂ)) * (((M+1:ℕ)):ℂ)^(-s) := by
  have hu : s - 1 ≠ 0 := sub_ne_zero.2 h1
  have hM0 : (((M+1:ℕ)):ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero M)
  have e1 : ∀ n : ℕ, 1 / ((n : ℂ) + 1) ^ s = (((n+1:ℕ)):ℂ)^(-s) := by
    intro n; rw [Complex.cpow_neg, one_div]; push_cast; ring_nf
  have e2 : (((M+1:ℕ)) : ℂ) ^ (1 - s) = ((M+1:ℕ):ℂ) * (((M+1:ℕ)):ℂ)^(-s) := by
    rw [show 1 - s = -s + 1 by ring, Complex.cpow_add _ _ hM0, Complex.cpow_one]; ring
  simp only [e1, e2]
  rw [Finset.sum_range_succ, ← Finset.mul_sum]
  generalize (∑ x ∈ Finset.range M, (((x+1:ℕ)):ℂ) ^ (-s)) = S
  generalize (((M+1:ℕ)):ℂ) ^ (-s) = P
  field_simp
  ring

theorem norm_ge_of_proj (z : ℂ) (α β ℓ : ℝ) (hab : α^2 + β^2 ≤ 1) (hl : 0 ≤ ℓ)
    (h : ℓ ≤ α * z.re + β * z.im) : ℓ ≤ ‖z‖ := by
  have h1 : (α*z.re + β*z.im)^2 ≤ (α^2+β^2)*(z.re^2+z.im^2) := by nlinarith [sq_nonneg (α*z.im - β*z.re)]
  have h2 : (α^2+β^2)*(z.re^2+z.im^2) ≤ z.re^2 + z.im^2 := by nlinarith [sq_nonneg z.re, sq_nonneg z.im]
  have h3 : ℓ^2 ≤ (α*z.re + β*z.im)^2 := pow_le_pow_left₀ hl h 2
  have h4 : ‖z‖^2 = z.re^2 + z.im^2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have : ℓ^2 ≤ ‖z‖^2 := by linarith
  exact (pow_le_pow_iff_left₀ hl (norm_nonneg _) (by norm_num)).1 this

/-- THE general certificate: a projection floor of (s-1)·main beating the second-order tail. -/
theorem zeta_ne_zero_projN (M : ℕ) (s : ℂ) (h0 : 0 < s.re) (h1 : s ≠ 1) (α β ℓ : ℝ)
    (hab : α^2 + β^2 ≤ 1) (hl : 0 ≤ ℓ)
    (hproj : ℓ ≤ ∑ n ∈ Finset.range M, tproj α β (n+1) (s.re - 1) s.im s.re s.im
        + tproj α β (M+1) ((s.re - 1)/2 + (M+1:ℕ)) (s.im/2) s.re s.im)
    (hK : (s.re^2+s.im^2)*((s.re+1)^2+s.im^2)*((s.re-1)^2+s.im^2)
        * (((M+1:ℕ):ℝ) ^ (-(s.re+2)) + ((M+1:ℕ):ℝ) ^ (-(s.re+1)) / (s.re+1))^2 < 144 * ℓ^2) :
    riemannZeta s ≠ 0 := by
  apply zeta_ne_zero_EM2 (M+1) (by omega) s h0 h1
  set Mn := ∑ n ∈ Finset.range (M+1), 1 / ((n : ℂ) + 1) ^ s - (((M+1:ℕ)):ℂ) ^ (-s) / 2
        + (((M+1:ℕ)) : ℂ) ^ (1 - s) / (s - 1) with hMn
  have hQ := mainQ_eq M s h1
  rw [← hMn] at hQ
  have hpr : ℓ ≤ α * ((s - 1) * Mn).re + β * ((s - 1) * Mn).im := by
    rw [hQ]
    simp only [Complex.add_re, Complex.add_im, Complex.re_sum, Complex.im_sum]
    have ht : ∀ n ∈ Finset.range M, α * ((s - 1) * (((n+1:ℕ)):ℂ)^(-s)).re + β * ((s - 1) * (((n+1:ℕ)):ℂ)^(-s)).im
        = tproj α β (n+1) (s.re - 1) s.im s.re s.im := by
      intro n _
      rw [tproj_eq α β (n+1) (Nat.succ_pos n) (s - 1) s]; simp
    have hl2 := tproj_eq α β (M+1) (Nat.succ_pos M) ((s - 1)/2 + ((M+1:ℕ):ℂ)) s
    have e3 : ((s - 1)/2 + ((M+1:ℕ):ℂ)).re = (s.re - 1)/2 + (M+1:ℕ) := by simp
    have e4 : ((s - 1)/2 + ((M+1:ℕ):ℂ)).im = s.im/2 := by simp
    rw [e3, e4] at hl2
    have hs : α * ∑ n ∈ Finset.range M, ((s - 1) * (((n+1:ℕ)):ℂ)^(-s)).re
        + β * ∑ n ∈ Finset.range M, ((s - 1) * (((n+1:ℕ)):ℂ)^(-s)).im
        = ∑ n ∈ Finset.range M, tproj α β (n+1) (s.re - 1) s.im s.re s.im := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl ht
    nlinarith [hs, hl2, hproj]
  have hn := norm_ge_of_proj _ α β ℓ hab hl hpr
  rw [norm_mul] at hn
  have hu : 0 < ‖s - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 h1)
  set B := ((M+1:ℕ):ℝ) ^ (-(s.re+2)) + ((M+1:ℕ):ℝ) ^ (-(s.re+1)) / (s.re+1) with hB
  have hB0 : 0 ≤ B := by positivity
  have hs2 : ‖s‖^2 = s.re^2 + s.im^2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hp2 : ‖s + 1‖^2 = (s.re+1)^2 + s.im^2 := by rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have hu2 : ‖s - 1‖^2 = (s.re-1)^2 + s.im^2 := by rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have hA : 0 ≤ ‖s‖ * ‖s + 1‖ * ‖s - 1‖ * B := by positivity
  have hsq : (‖s‖ * ‖s + 1‖ * ‖s - 1‖ * B)^2 < (12*ℓ)^2 := by
    rw [mul_pow, mul_pow, mul_pow, hs2, hp2, hu2]; nlinarith [hK]
  have hlt : ‖s‖ * ‖s + 1‖ * ‖s - 1‖ * B < 12*ℓ := by
    exact (pow_lt_pow_iff_left₀ hA (by positivity) (by norm_num)).1 hsq
  -- ‖s‖‖s+1‖/12 B < ‖Mn‖  ⇐  ‖s‖‖s+1‖‖s-1‖B < 12 ℓ ≤ 12 ‖s-1‖ ‖Mn‖
  have : ‖s‖ * ‖s + 1‖ * B * ‖s - 1‖ < 12 * (‖s - 1‖ * ‖Mn‖) := by nlinarith
  have h12 : ‖s‖ * ‖s + 1‖ / 12 * B * ‖s - 1‖ < ‖Mn‖ * ‖s - 1‖ := by nlinarith
  exact lt_of_mul_lt_mul_right h12 hu.le

/-- Generic per-term box floor: m ≤ tproj given enclosures. -/
theorem tproj_lb (α β : ℝ) (n : ℕ) (u v σ τ ρ0 ρ1 C0 C1 S0 S1 A0 A1 B0 B1 Pc Ps m : ℝ)
    (hρ : ρ0 ≤ (n:ℝ)^(-σ) ∧ (n:ℝ)^(-σ) ≤ ρ1) (hρ0 : 0 < ρ0)
    (hc : C0 ≤ Real.cos (τ*Real.log n) ∧ Real.cos (τ*Real.log n) ≤ C1)
    (hs : S0 ≤ Real.sin (τ*Real.log n) ∧ Real.sin (τ*Real.log n) ≤ S1)
    (hA : A0 ≤ α*u + β*v ∧ α*u + β*v ≤ A1) (hB : B0 ≤ α*v - β*u ∧ α*v - β*u ≤ B1)
    (h1 : Pc ≤ C0*A0) (h2 : Pc ≤ C0*A1) (h3 : Pc ≤ C1*A0) (h4 : Pc ≤ C1*A1)
    (h5 : Ps ≤ S0*B0) (h6 : Ps ≤ S0*B1) (h7 : Ps ≤ S1*B0) (h8 : Ps ≤ S1*B1)
    (hm1 : m ≤ ρ0*(Pc+Ps)) (hm2 : m ≤ ρ1*(Pc+Ps)) : m ≤ tproj α β n u v σ τ := by
  unfold tproj
  have a := mul_lb _ _ C0 C1 A0 A1 Pc hc.1 hc.2 hA.1 hA.2 h1 h2 h3 h4
  have b := mul_lb _ _ S0 S1 B0 B1 Ps hs.1 hs.2 hB.1 hB.2 h5 h6 h7 h8
  exact scal_lb _ _ ρ0 ρ1 (Pc+Ps) m hρ hρ0 (by linarith) hm1 hm2


theorem nat_rpow_lo (n : ℕ) (hn : 0 < n) (q : ℝ) (k m : ℕ) (hq : 0 ≤ q) (hm : 0 < m) (h : q^m * (n:ℝ)^k ≤ 1) :
    q ≤ (n:ℝ)^(-((k:ℝ)/m)) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h2 : (0:ℝ) < (n:ℝ)^k := by positivity
  have e : ((n:ℝ)^(-((k:ℝ)/m)))^m = 1 / (n:ℝ)^k := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn'.le]
    have : -((k:ℝ)/m) * m = -(k:ℝ) := by field_simp
    rw [this, Real.rpow_neg hn'.le, Real.rpow_natCast]; simp
  have hp : 0 ≤ (n:ℝ)^(-((k:ℝ)/m)) := by positivity
  by_contra hc
  push_neg at hc
  have := pow_lt_pow_left₀ hc hp (Nat.pos_iff_ne_zero.1 hm)
  rw [e] at this
  have h3 : q^m ≤ 1 / (n:ℝ)^k := by rw [le_div_iff₀ h2]; exact h
  linarith

theorem nat_rpow_hi (n : ℕ) (hn : 0 < n) (q : ℝ) (k m : ℕ) (hq : 0 ≤ q) (hm : 0 < m) (h : 1 ≤ q^m * (n:ℝ)^k) :
    (n:ℝ)^(-((k:ℝ)/m)) ≤ q := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h2 : (0:ℝ) < (n:ℝ)^k := by positivity
  have e : ((n:ℝ)^(-((k:ℝ)/m)))^m = 1 / (n:ℝ)^k := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn'.le]
    have : -((k:ℝ)/m) * m = -(k:ℝ) := by field_simp
    rw [this, Real.rpow_neg hn'.le, Real.rpow_natCast]; simp
  by_contra hc
  push_neg at hc
  have := pow_lt_pow_left₀ hc hq (Nat.pos_iff_ne_zero.1 hm)
  rw [e] at this
  have h3 : 1 / (n:ℝ)^k ≤ q^m := by rw [div_le_iff₀ h2]; linarith
  linarith

theorem rpowN_encl (n : ℕ) (hn : 1 ≤ n) (σ : ℝ) (ka kb : ℕ) (r0 r1 : ℝ) (hr0 : 0 < r0) (hr1 : 0 < r1)
    (hr0' : r0^64 * (n:ℝ)^kb ≤ 1) (hr1' : 1 ≤ r1^64 * (n:ℝ)^ka)
    (h1 : (ka:ℝ)/64 ≤ σ) (h2 : σ ≤ (kb:ℝ)/64) : r0 ≤ (n:ℝ)^(-σ) ∧ (n:ℝ)^(-σ) ≤ r1 := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hlo := nat_rpow_lo n (by omega) r0 kb 64 hr0.le (by norm_num) hr0'
  have hhi := nat_rpow_hi n (by omega) r1 ka 64 hr1.le (by norm_num) hr1'
  push_cast at hlo hhi
  constructor
  · exact le_trans hlo (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith))
  · exact le_trans (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)) hhi

theorem phase_boundN (n : ℕ) (L0 L1 : ℝ) (hL : L0 < Real.log (n:ℝ) ∧ Real.log (n:ℝ) < L1)
    (τ t0 t1 xc δ : ℝ) (h3 : t0 ≤ τ) (h4 : τ ≤ t1) (ht0 : 0 ≤ t0)
    (hlo : xc - δ ≤ t0 * L0) (hhi : t1 * L1 ≤ xc + δ) (hL0 : 0 ≤ L0) :
    xc - δ ≤ τ * Real.log (n:ℝ) ∧ τ * Real.log (n:ℝ) ≤ xc + δ := by
  have hτ : 0 ≤ τ := le_trans ht0 h3
  constructor
  · nlinarith [hL.1]
  · nlinarith [hL.2]

theorem tproj_one (α β u v σ τ : ℝ) : tproj α β 1 u v σ τ = α*u + β*v := by
  simp [tproj]

theorem rpow_shift (n : ℕ) (hn : 0 < n) (σ : ℝ) (k : ℕ) :
    (n:ℝ)^(-(σ + k)) = (n:ℝ)^(-σ) / (n:ℝ)^k := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [show -(σ + k) = -σ + (-(k:ℝ)) by ring, Real.rpow_add hn', Real.rpow_neg hn'.le (k:ℝ), Real.rpow_natCast]
  ring

/-- Box bound for the second-order tail side. -/
theorem K_box (N : ℕ) (hN : 0 < N) (σ τ a b t1 ρ1 ℓ : ℝ) (ha : 0 < a) (h1 : a ≤ σ) (h2 : σ ≤ b) (hb : b ≤ 1)
    (h3 : 0 ≤ τ) (h4 : τ ≤ t1) (hρ : (N:ℝ)^(-σ) ≤ ρ1)
    (hfin : (b^2+t1^2)*((b+1)^2+t1^2)*((1-a)^2+t1^2)*(ρ1/(N:ℝ)^2 + ρ1/((N:ℝ)*(a+1)))^2 < 144*ℓ^2) :
    (σ^2+τ^2)*((σ+1)^2+τ^2)*((σ-1)^2+τ^2)
      * ((N:ℝ) ^ (-(σ+2)) + (N:ℝ) ^ (-(σ+1)) / (σ+1))^2 < 144 * ℓ^2 := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have e2 := rpow_shift N hN σ 2
  have e1 := rpow_shift N hN σ 1
  push_cast at e1 e2
  rw [e1, e2]
  set ρ := (N:ℝ)^(-σ)
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : 0 ≤ ρ1 := le_trans hρ0.le hρ
  have hσ1 : 0 < σ + 1 := by linarith
  have ha1 : 0 < a + 1 := by linarith
  have hB : ρ/(N:ℝ)^2 + ρ/(N:ℝ)^1/(σ+1) ≤ ρ1/(N:ℝ)^2 + ρ1/((N:ℝ)*(a+1)) := by
    have i1 : ρ/(N:ℝ)^2 ≤ ρ1/(N:ℝ)^2 := div_le_div_of_nonneg_right hρ (by positivity)
    have i2 : ρ/(N:ℝ)^1/(σ+1) ≤ ρ1/((N:ℝ)*(a+1)) := by
      rw [pow_one, div_div]
      exact div_le_div₀ hρ1 hρ (by positivity) (by nlinarith)
    linarith
  have hB0 : 0 ≤ ρ/(N:ℝ)^2 + ρ/(N:ℝ)^1/(σ+1) :=
    add_nonneg (div_nonneg hρ0.le (by positivity)) (div_nonneg (div_nonneg hρ0.le (by positivity)) hσ1.le)
  have hB2 := pow_le_pow_left₀ hB0 hB 2
  have s1 : σ^2 ≤ b^2 := pow_le_pow_left₀ (by linarith) h2 2
  have s2 : τ^2 ≤ t1^2 := pow_le_pow_left₀ h3 h4 2
  have s3 : (σ+1)^2 ≤ (b+1)^2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have s4 : (1-σ)^2 ≤ (1-a)^2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have e3 : (σ-1)^2+τ^2 ≤ (1-a)^2+t1^2 := by
    have : (σ-1)^2 = (1-σ)^2 := by ring
    linarith
  have hL : (σ^2+τ^2)*((σ+1)^2+τ^2)*((σ-1)^2+τ^2) ≤ (b^2+t1^2)*((b+1)^2+t1^2)*((1-a)^2+t1^2) := by
    apply mul_le_mul _ e3 (by positivity) (by positivity)
    exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have hP : 0 ≤ (b^2+t1^2)*((b+1)^2+t1^2)*((1-a)^2+t1^2) := by positivity
  have := mul_le_mul hL hB2 (sq_nonneg _) hP
  linarith

theorem log4_encl : (13862943606/10000000000 : ℝ) < Real.log ((4:ℕ):ℝ) ∧ Real.log ((4:ℕ):ℝ) < 13862943616/10000000000 := by
  have l0 := Real.log_two_gt_d9
  have l1 := Real.log_two_lt_d9
  have e : Real.log ((4:ℕ):ℝ) = 2 * Real.log 2 := by
    rw [show ((4:ℕ):ℝ) = 2^2 by norm_num, Real.log_pow]; push_cast; ring
  rw [e]; constructor <;> linarith

theorem log6_encl : (17917594686/10000000000 : ℝ) < Real.log ((6:ℕ):ℝ) ∧ Real.log ((6:ℕ):ℝ) < 17917594698/10000000000 := by
  have l0 := Real.log_two_gt_d9
  have l1 := Real.log_two_lt_d9
  have l3 := RCL.log3_encl
  have e : Real.log ((6:ℕ):ℝ) = Real.log 2 + Real.log 3 := by
    rw [show ((6:ℕ):ℝ) = 2*3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  rw [e]; constructor <;> linarith [l3.1, l3.2]

theorem log2_encl : (6931471803/10000000000 : ℝ) < Real.log ((2:ℕ):ℝ) ∧ Real.log ((2:ℕ):ℝ) < 6931471808/10000000000 := by
  have l0 := Real.log_two_gt_d9
  have l1 := Real.log_two_lt_d9
  push_cast; constructor <;> linarith

theorem log3n_encl : (10986122883/10000000000 : ℝ) < Real.log ((3:ℕ):ℝ) ∧ Real.log ((3:ℕ):ℝ) < 10986122890/10000000000 := by
  push_cast; exact RCL.log3_encl

theorem log5n_encl : (16094379118/10000000000 : ℝ) < Real.log ((5:ℕ):ℝ) ∧ Real.log ((5:ℕ):ℝ) < 16094379131/10000000000 := by
  push_cast; exact RCL.log5_encl


/-! Fourth-order Euler-Maclaurin (B2 correction term; sign-definite kernel x²(1-x)²/24). -/

noncomputable def emF (a : ℝ) (s : ℂ) : ℂ :=
  emE a s + s * ((((a:ℝ):ℂ)) ^ (-s - 1) - (((a + 1 : ℝ)) : ℂ) ^ (-s - 1)) / 12

set_option maxHeartbeats 1000000 in
theorem emF_integral (a : ℝ) (ha : 0 < a) (s : ℂ) (hs : s ≠ 1) :
    emF a s = s * (s + 1) * (s + 2) * (s + 3) *
      ∫ u in a..(a+1), ((((u - a)^2 * (u - a - 1)^2 / 24 : ℝ)) : ℂ) * (u : ℂ) ^ (-s - 4) := by
  set P : ℝ → ℂ := fun u => ((((u - a) * (u - a - 1) / 2 : ℝ)) : ℂ) with hP
  set R1 : ℝ → ℂ := fun u => ((((u - a) * (u - a - 1) * (2 * (u - a) - 1) / 12 : ℝ)) : ℂ) with hR1
  set R2 : ℝ → ℂ := fun u => ((((u - a)^2 * (u - a - 1)^2 / 24 : ℝ)) : ℂ) with hR2
  set Ψ : ℝ → ℂ := fun u => -(s * (s + 1)) * (R1 u * (u : ℂ) ^ (-s - 2) + (s + 2) * R2 u * (u : ℂ) ^ (-s - 3))
      - s / 12 * (u : ℂ) ^ (-s - 1) with hΨ
  have hd : ∀ x ∈ Set.uIcc a (a+1), HasDerivAt Ψ
      (s * (s + 1) * (s + 2) * (s + 3) * (R2 x * (x : ℂ) ^ (-s - 4)) - s * (s + 1) * (P x * (x : ℂ) ^ (-s - 2))) x := by
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    have hxp : 0 < x := lt_of_lt_of_le ha hx.1
    have hsl := Complex.ofReal_mem_slitPlane.2 hxp
    have d1 := (Complex.hasStrictDerivAt_cpow_const (c := -s - 2) hsl).hasDerivAt.comp_ofReal
    have d2 := (Complex.hasStrictDerivAt_cpow_const (c := -s - 3) hsl).hasDerivAt.comp_ofReal
    have d3 := (Complex.hasStrictDerivAt_cpow_const (c := -s - 1) hsl).hasDerivAt.comp_ofReal
    have e1 : HasDerivAt (fun u : ℝ => (u - a) * (u - a - 1) * (2 * (u - a) - 1) / 12)
        ((x - a) * (x - a - 1) / 2 + 1/12) x := by
      have h := ((((hasDerivAt_id' x).sub_const a).mul ((hasDerivAt_id' x).sub_const (a + 1))).mul
        ((((hasDerivAt_id' x).sub_const a).const_mul 2).sub_const 1)).div_const 12
      convert h using 1
      · funext u; (try simp only [Pi.mul_apply, Pi.pow_apply]); beta_reduce; ring
      · (try simp only [Pi.mul_apply, Pi.pow_apply]); beta_reduce; ring
    have e2 : HasDerivAt (fun u : ℝ => (u - a)^2 * (u - a - 1)^2 / 24)
        ((x - a) * (x - a - 1) * (2 * (x - a) - 1) / 12) x := by
      have h := ((((hasDerivAt_id' x).sub_const a).pow 2).mul (((hasDerivAt_id' x).sub_const (a + 1)).pow 2)).div_const 24
      convert h using 1
      · funext u; (try simp only [Pi.mul_apply, Pi.pow_apply]); beta_reduce; ring
      · (try simp only [Pi.mul_apply, Pi.pow_apply]); beta_reduce; push_cast; ring
    have dR1 : HasDerivAt R1 (((((x - a) * (x - a - 1) / 2 + 1/12 : ℝ)) : ℂ)) x := by
      simpa [hR1] using e1.ofReal_comp
    have dR2 : HasDerivAt R2 (((((x - a) * (x - a - 1) * (2 * (x - a) - 1) / 12 : ℝ)) : ℂ)) x := by
      simpa [hR2] using e2.ofReal_comp
    have := (((dR1.mul d1).add ((dR2.const_mul (s + 2)).mul d2)).const_mul (-(s * (s + 1)))).sub (d3.const_mul (s / 12))
    convert this using 1
    have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hxp.ne'
    have q1 : (x : ℂ) ^ (-s - 1) = (x : ℂ) ^ (-s - 4) * x * x * x := by
      rw [show -s - 1 = (-s - 4) + 1 + 1 + 1 by ring, Complex.cpow_add _ _ hx0, Complex.cpow_add _ _ hx0,
        Complex.cpow_add _ _ hx0, Complex.cpow_one]
    have q2 : (x : ℂ) ^ (-s - 2) = (x : ℂ) ^ (-s - 4) * x * x := by
      rw [show -s - 2 = (-s - 4) + 1 + 1 by ring, Complex.cpow_add _ _ hx0, Complex.cpow_add _ _ hx0,
        Complex.cpow_one]
    have q3 : (x : ℂ) ^ (-s - 3) = (x : ℂ) ^ (-s - 4) * x := by
      rw [show -s - 3 = (-s - 4) + 1 by ring, Complex.cpow_add _ _ hx0, Complex.cpow_one]
    have r1 : (-s - 2 - 1) = -s - 3 := by ring
    have r2 : (-s - 3 - 1) = -s - 4 := by ring
    have r3 : (-s - 1 - 1) = -s - 2 := by ring
    simp only [r1, r2, r3]
    simp only [q1, q2, q3]
    simp only [hP, hR1, hR2]
    push_cast
    ring
  have cpc : ∀ c : ℂ, ContinuousOn (fun x : ℝ => (x : ℂ) ^ c) (Set.uIcc a (a+1)) := by
    intro c x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    have hxp : 0 < x := lt_of_lt_of_le ha hx.1
    exact ((Complex.hasStrictDerivAt_cpow_const (c := c) (Complex.ofReal_mem_slitPlane.2 hxp)).hasDerivAt.continuousAt.comp
      Complex.continuous_ofReal.continuousAt).continuousWithinAt
  have cR2 : ContinuousOn (fun x : ℝ => R2 x * (x : ℂ) ^ (-s - 4)) (Set.uIcc a (a+1)) :=
    ((by simp only [hR2]; fun_prop : Continuous R2).continuousOn).mul (cpc _)
  have cP : ContinuousOn (fun x : ℝ => P x * (x : ℂ) ^ (-s - 2)) (Set.uIcc a (a+1)) :=
    ((by simp only [hP]; fun_prop : Continuous P).continuousOn).mul (cpc _)
  have i1 : IntervalIntegrable (fun x : ℝ => s * (s + 1) * (s + 2) * (s + 3) * (R2 x * (x : ℂ) ^ (-s - 4)))
      MeasureTheory.volume a (a+1) :=
    (cR2.intervalIntegrable (μ := MeasureTheory.volume)).const_mul _
  have i2 : IntervalIntegrable (fun x : ℝ => s * (s + 1) * (P x * (x : ℂ) ^ (-s - 2)))
      MeasureTheory.volume a (a+1) :=
    (cP.intervalIntegrable (μ := MeasureTheory.volume)).const_mul _
  have hI : ∫ x in a..(a+1), (s * (s + 1) * (s + 2) * (s + 3) * (R2 x * (x : ℂ) ^ (-s - 4))
      - s * (s + 1) * (P x * (x : ℂ) ^ (-s - 2))) = Ψ (a + 1) - Ψ a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd (i1.sub i2)
  rw [intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hI
  have hE := emE_integral a ha s hs
  have hR1a : R1 a = 0 := by simp [hR1]
  have hR1b : R1 (a + 1) = 0 := by simp [hR1]
  have hR2a : R2 a = 0 := by simp [hR2]
  have hR2b : R2 (a + 1) = 0 := by simp [hR2]
  have hΨ1 : Ψ (a + 1) = -(s / 12 * (((a + 1 : ℝ) : ℂ)) ^ (-s - 1)) := by
    simp only [hΨ, hR1b, hR2b]; push_cast; ring
  have hΨ0 : Ψ a = -(s / 12 * ((a : ℝ) : ℂ) ^ (-s - 1)) := by
    simp only [hΨ, hR1a, hR2a]; ring
  rw [hΨ1, hΨ0] at hI
  unfold emF
  rw [hE]
  simp only [hP, hR2] at hI ⊢
  linear_combination -hI

theorem int_bump4 (a : ℝ) : ∫ x in a..(a+1), (x - a)^2 * (x - a - 1)^2 / 24 = 1/720 := by
  have h := intervalIntegral.integral_comp_sub_right (fun x : ℝ => x^2 * (x - 1)^2 / 24) (a := a) (b := a + 1) a
  simp only [sub_self, add_sub_cancel_left] at h
  have e : (fun x : ℝ => (x - a)^2 * (x - a - 1)^2 / 24) = fun x => (x - a)^2 * ((x - a) - 1)^2 / 24 := by
    ext x; ring
  rw [e, h]
  have hd : ∀ x ∈ Set.uIcc (0:ℝ) 1, HasDerivAt (fun x : ℝ => x^5/120 - x^4/48 + x^3/72) (x^2 * (x - 1)^2 / 24) x := by
    intro x _
    have := (((hasDerivAt_pow 5 x).div_const 120).sub ((hasDerivAt_pow 4 x).div_const 48)).add ((hasDerivAt_pow 3 x).div_const 72)
    convert this using 1; push_cast; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous (fun x : ℝ => x^2 * (x - 1)^2 / 24)).intervalIntegrable _ _)]
  norm_num

theorem emF_bound (a : ℝ) (ha : 0 < a) (s : ℂ) (hs0 : 0 < s.re) (hs : s ≠ 1) :
    ‖emF a s‖ ≤ ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ * (a ^ (-(s.re + 4)) / 720) := by
  rw [emF_integral a ha s hs, norm_mul, norm_mul, norm_mul, norm_mul]
  gcongr
  have hle := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume)
    (f := fun u : ℝ => ((((u - a)^2 * (u - a - 1)^2 / 24 : ℝ)) : ℂ) * (u : ℂ) ^ (-s - 4))
    (g := fun u : ℝ => (u - a)^2 * (u - a - 1)^2 / 24 * a ^ (-(s.re + 4))) (a := a) (b := a + 1) (by linarith)
    (Filter.Eventually.of_forall (fun u hu => by
      have hup : 0 < u := lt_of_lt_of_le ha hu.1.le
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hup, Complex.norm_real, Real.norm_eq_abs]
      have : (-s - 4).re = -(s.re + 4) := by simp; ring
      rw [this]
      have h1 : u ^ (-(s.re + 4)) ≤ a ^ (-(s.re + 4)) :=
        Real.rpow_le_rpow_of_nonpos ha hu.1.le (by linarith)
      have h2 : 0 ≤ (u - a)^2 * (u - a - 1)^2 / 24 := by positivity
      rw [abs_of_nonneg h2]
      exact mul_le_mul_of_nonneg_left h1 h2))
    ((by fun_prop : Continuous (fun u : ℝ => (u - a)^2 * (u - a - 1)^2 / 24 * a ^ (-(s.re + 4)))).intervalIntegrable _ _)
  refine hle.trans (le_of_eq ?_)
  rw [intervalIntegral.integral_mul_const, int_bump4]
  ring

theorem sum_sigc (N : ℕ) (hN : 1 ≤ N) (c : ℝ) (hc : 0 < c) :
    Summable (fun k : ℕ => ((N:ℝ) + k) ^ (-(c+1))) ∧
    ∑' k : ℕ, ((N:ℝ) + k) ^ (-(c+1)) ≤ (N:ℝ) ^ (-(c+1)) + (N:ℝ) ^ (-(c)) / (c) := by
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have ht := tele_real N hN (c) (by linarith)
  have hb : ∀ k : ℕ, ((N:ℝ) + (k+1:ℕ)) ^ (-(c+1)) ≤
      1 / (c) * (((N:ℝ) + k) ^ (-(c)) - ((N:ℝ) + (k+1:ℕ)) ^ (-(c))) := by
    intro k
    have hk := (Nat.cast_nonneg k : (0:ℝ) ≤ k)
    have := pgen_tele (c) (by linarith) ((N:ℝ) + k) (by linarith)
    have e1 : ((N:ℝ) + (k+1:ℕ)) = (N:ℝ) + k + 1 := by push_cast; ring
    rw [e1, one_div_mul_eq_div]; exact this
  have hnn : ∀ k : ℕ, 0 ≤ ((N:ℝ) + (k+1:ℕ)) ^ (-(c+1)) := fun k => by positivity
  have hs1 : Summable (fun k : ℕ => ((N:ℝ) + (k+1:ℕ)) ^ (-(c+1))) :=
    Summable.of_nonneg_of_le hnn hb (ht.1.mul_left _)
  have hs : Summable (fun k : ℕ => ((N:ℝ) + k) ^ (-(c+1))) :=
    (summable_nat_add_iff 1).1 hs1
  refine ⟨hs, ?_⟩
  have hsplit := hs.sum_add_tsum_nat_add 1
  have hle := Summable.tsum_le_tsum hb hs1 (ht.1.mul_left (1 / (c)))
  rw [tsum_mul_left, ht.2] at hle
  rw [← hsplit, Finset.sum_range_one]
  simp only [Nat.cast_zero, add_zero]
  have e3 : 1 / (c) * (N:ℝ) ^ (-(c)) = (N:ℝ) ^ (-(c)) / (c) := by ring
  rw [e3] at hle
  linarith



theorem emF_summable (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (hs0 : 0 < s.re) (hs : s ≠ 1) :
    Summable (fun k : ℕ => emF ((N:ℝ) + k) s) := by
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  refine Summable.of_norm_bounded (((sum_sigc N hN (s.re + 3) (by linarith)).1.mul_left
    (‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ / 720))) ?_
  intro k
  have := emF_bound ((N:ℝ) + k) (by positivity) s hs0 hs
  refine this.trans (le_of_eq ?_)
  rw [show -(s.re + 4) = -(s.re + 3 + 1) by ring]; ring

theorem cpow_tend_zero1 (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (hs0 : 0 < s.re) :
    Filter.Tendsto (fun k : ℕ => -(s * ((((N:ℝ) + k : ℝ)) : ℂ) ^ (-s - 1) / 12)) Filter.atTop (nhds 0) := by
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h := ((rpow_tend_zero N hN (s.re + 1) (by linarith)).const_mul (‖s‖ / 12))
  simp only [mul_zero] at h
  refine h.congr (fun k => ?_)
  rw [norm_neg, norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
  have : (-s - 1).re = -(s.re + 1) := by simp; ring
  rw [this]; simp; ring

theorem emTail_eq_F (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (hs0 : 0 < s.re) (hs : s ≠ 1) :
    emTail N s = ∑' k : ℕ, emF ((N:ℝ) + k) s + ((N:ℂ)) ^ (-s) / 2 - s * ((N:ℂ)) ^ (-s - 1) / 12 := by
  rw [emTail_eq_E N hN s hs0 hs]
  set g : ℕ → ℂ := fun k => -(s * ((((N:ℝ) + k : ℝ)) : ℂ) ^ (-s - 1) / 12) with hg
  have hD : ∀ k : ℕ, emE ((N:ℝ) + k) s = emF ((N:ℝ) + k) s + (g k - g (k+1)) := by
    intro k
    unfold emF
    simp only [hg]
    push_cast
    ring
  have hsD : Summable (fun k : ℕ => g k - g (k+1)) := by
    have := (emE_summable N hN s hs0 hs).sub (emF_summable N hN s hs0 hs)
    refine this.congr (fun k => ?_)
    rw [hD k]; ring
  have htel := tele_tsum g 0 hsD (cpow_tend_zero1 N hN s hs0)
  rw [tsum_congr hD, (emF_summable N hN s hs0 hs).tsum_add hsD, htel]
  simp [hg]
  ring

theorem emF_tail_bound (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (hs0 : 0 < s.re) (hs : s ≠ 1) :
    ‖∑' k : ℕ, emF ((N:ℝ) + k) s‖ ≤
      ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ / 720 * ((N:ℝ) ^ (-(s.re+4)) + (N:ℝ) ^ (-(s.re+3)) / (s.re+3)) := by
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hS := sum_sigc N hN (s.re + 3) (by linarith)
  rw [show -(s.re + 3 + 1) = -(s.re + 4) by ring] at hS
  have hb : ∀ k : ℕ, ‖emF ((N:ℝ) + k) s‖ ≤ ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ / 720 * ((N:ℝ) + k) ^ (-(s.re+4)) := by
    intro k
    have := emF_bound ((N:ℝ) + k) (by positivity) s hs0 hs
    refine this.trans (le_of_eq ?_); ring
  have hsn : Summable (fun k : ℕ => ‖emF ((N:ℝ) + k) s‖) :=
    Summable.of_nonneg_of_le (fun k => norm_nonneg _) hb (hS.1.mul_left _)
  refine (norm_tsum_le_tsum_norm hsn).trans ?_
  refine (Summable.tsum_le_tsum hb hsn (hS.1.mul_left _)).trans ?_
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hS.2 (by positivity)

/-- Fourth-order Euler-Maclaurin certificate criterion. -/
theorem zeta_ne_zero_EM4 (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (h0 : 0 < s.re) (h1 : s ≠ 1)
    (h : ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ / 720 * ((N:ℝ) ^ (-(s.re+4)) + (N:ℝ) ^ (-(s.re+3)) / (s.re+3)) <
      ‖∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ s - (N:ℂ) ^ (-s) / 2 + (N : ℂ) ^ (1 - s) / (s - 1)
        + s * (N:ℂ) ^ (-s - 1) / 12‖) :
    riemannZeta s ≠ 0 := by
  intro hz
  have e := zeta_euler_maclaurin N hN s h0 h1
  rw [hz] at e
  have hT := emTail_eq_F N hN s h0 h1
  have hb := emF_tail_bound N hN s h0 h1
  have : ∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ s - (N:ℂ) ^ (-s) / 2 + (N : ℂ) ^ (1 - s) / (s - 1)
      + s * (N:ℂ) ^ (-s - 1) / 12 = ∑' k : ℕ, emF ((N:ℝ) + k) s := by
    unfold emTail at hT
    linear_combination -e + hT
  rw [this] at h
  linarith


theorem mainQ4_eq (M : ℕ) (s : ℂ) (h1 : s ≠ 1) :
    (s - 1) * (∑ n ∈ Finset.range (M+1), 1 / ((n : ℂ) + 1) ^ s - (((M+1:ℕ)):ℂ) ^ (-s) / 2
        + (((M+1:ℕ)) : ℂ) ^ (1 - s) / (s - 1) + s * (((M+1:ℕ)):ℂ) ^ (-s - 1) / 12)
      = ∑ n ∈ Finset.range M, (s - 1) * (((n+1:ℕ)):ℂ)^(-s)
        + ((s - 1)/2 + ((M+1:ℕ):ℂ) + s * (s - 1) / (12 * ((M+1:ℕ):ℂ))) * (((M+1:ℕ)):ℂ)^(-s) := by
  have hu : s - 1 ≠ 0 := sub_ne_zero.2 h1
  have hM0 : (((M+1:ℕ)):ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero M)
  have e3 : (((M+1:ℕ)):ℂ) ^ (-s - 1) = (((M+1:ℕ)):ℂ) ^ (-s) / ((M+1:ℕ):ℂ) := by
    rw [Complex.cpow_sub _ _ hM0, Complex.cpow_one]
  have hQ := mainQ_eq M s h1
  rw [mul_add, hQ, e3]
  field_simp
  ring

theorem zeta_ne_zero_projN4 (M : ℕ) (s : ℂ) (h0 : 0 < s.re) (h1 : s ≠ 1) (α β ℓ : ℝ)
    (hab : α^2 + β^2 ≤ 1) (hl : 0 ≤ ℓ)
    (hproj : ℓ ≤ ∑ n ∈ Finset.range M, tproj α β (n+1) (s.re - 1) s.im s.re s.im
        + tproj α β (M+1) ((s.re - 1)/2 + (M+1:ℕ) + (s.re^2 - s.re - s.im^2)/(12*(M+1:ℕ)))
            (s.im/2 + (2*s.re*s.im - s.im)/(12*(M+1:ℕ))) s.re s.im)
    (hK : (s.re^2+s.im^2)*((s.re+1)^2+s.im^2)*((s.re+2)^2+s.im^2)*((s.re+3)^2+s.im^2)*((s.re-1)^2+s.im^2)
        * (((M+1:ℕ):ℝ) ^ (-(s.re+4)) + ((M+1:ℕ):ℝ) ^ (-(s.re+3)) / (s.re+3))^2 < 518400 * ℓ^2) :
    riemannZeta s ≠ 0 := by
  apply zeta_ne_zero_EM4 (M+1) (by omega) s h0 h1
  set Mn := ∑ n ∈ Finset.range (M+1), 1 / ((n : ℂ) + 1) ^ s - (((M+1:ℕ)):ℂ) ^ (-s) / 2
        + (((M+1:ℕ)) : ℂ) ^ (1 - s) / (s - 1) + s * (((M+1:ℕ)):ℂ) ^ (-s - 1) / 12 with hMn
  have hQ := mainQ4_eq M s h1
  rw [← hMn] at hQ
  have hpr : ℓ ≤ α * ((s - 1) * Mn).re + β * ((s - 1) * Mn).im := by
    rw [hQ]
    simp only [Complex.add_re, Complex.add_im, Complex.re_sum, Complex.im_sum]
    have ht : ∀ n ∈ Finset.range M, α * ((s - 1) * (((n+1:ℕ)):ℂ)^(-s)).re + β * ((s - 1) * (((n+1:ℕ)):ℂ)^(-s)).im
        = tproj α β (n+1) (s.re - 1) s.im s.re s.im := by
      intro n _
      rw [tproj_eq α β (n+1) (Nat.succ_pos n) (s - 1) s]; simp
    set z : ℂ := (s - 1)/2 + ((M+1:ℕ):ℂ) + s * (s - 1) / (12 * ((M+1:ℕ):ℂ)) with hz
    have hl2 := tproj_eq α β (M+1) (Nat.succ_pos M) z s
    have hN0 : ((M+1:ℕ):ℝ) ≠ 0 := by positivity
    have e3 : z.re = (s.re - 1)/2 + (M+1:ℕ) + (s.re^2 - s.re - s.im^2)/(12*(M+1:ℕ)) := by
      rw [hz]
      simp only [Complex.add_re, Complex.div_re, Complex.mul_re, Complex.mul_im, Complex.sub_re,
        Complex.sub_im, Complex.one_re, Complex.one_im, Complex.natCast_re, Complex.natCast_im,
        Complex.re_ofNat, Complex.im_ofNat, Complex.normSq_apply]
      field_simp
      ring
    have e4 : z.im = s.im/2 + (2*s.re*s.im - s.im)/(12*(M+1:ℕ)) := by
      rw [hz]
      simp only [Complex.add_im, Complex.div_im, Complex.div_re, Complex.mul_re, Complex.mul_im, Complex.sub_re,
        Complex.sub_im, Complex.one_re, Complex.one_im, Complex.natCast_re, Complex.natCast_im,
        Complex.re_ofNat, Complex.im_ofNat, Complex.normSq_apply]
      field_simp
      ring
    rw [e3, e4] at hl2
    have hs : α * ∑ n ∈ Finset.range M, ((s - 1) * (((n+1:ℕ)):ℂ)^(-s)).re
        + β * ∑ n ∈ Finset.range M, ((s - 1) * (((n+1:ℕ)):ℂ)^(-s)).im
        = ∑ n ∈ Finset.range M, tproj α β (n+1) (s.re - 1) s.im s.re s.im := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl ht
    nlinarith [hs, hl2, hproj]
  have hn := norm_ge_of_proj _ α β ℓ hab hl hpr
  rw [norm_mul] at hn
  have hu : 0 < ‖s - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 h1)
  set B := ((M+1:ℕ):ℝ) ^ (-(s.re+4)) + ((M+1:ℕ):ℝ) ^ (-(s.re+3)) / (s.re+3) with hB
  have hB0 : 0 ≤ B := add_nonneg (by positivity) (div_nonneg (by positivity) (by linarith))
  have n2 : ∀ c : ℝ, ‖s + c‖^2 = (s.re + c)^2 + s.im^2 := by
    intro c; rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have hs2 : ‖s‖^2 = s.re^2 + s.im^2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hu2 : ‖s - 1‖^2 = (s.re-1)^2 + s.im^2 := by rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have h1' := n2 1; have h2' := n2 2; have h3' := n2 3
  push_cast at h1' h2' h3'
  have hA : 0 ≤ ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ * ‖s - 1‖ * B := by positivity
  have hsq : (‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ * ‖s - 1‖ * B)^2 < (720*ℓ)^2 := by
    rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, hs2, h1', h2', h3', hu2]; nlinarith [hK]
  have hlt : ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ * ‖s - 1‖ * B < 720*ℓ :=
    (pow_lt_pow_iff_left₀ hA (by positivity) (by norm_num)).1 hsq
  have h12 : ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ / 720 * B * ‖s - 1‖ < ‖Mn‖ * ‖s - 1‖ := by nlinarith
  exact lt_of_mul_lt_mul_right h12 hu.le

theorem K_box4 (N : ℕ) (hN : 0 < N) (σ τ a b t1 ρ1 ℓ : ℝ) (ha : 0 < a) (h1 : a ≤ σ) (h2 : σ ≤ b) (hb : b ≤ 1)
    (h3 : 0 ≤ τ) (h4 : τ ≤ t1) (hρ : (N:ℝ)^(-σ) ≤ ρ1)
    (hfin : (b^2+t1^2)*((b+1)^2+t1^2)*((b+2)^2+t1^2)*((b+3)^2+t1^2)*((1-a)^2+t1^2)
        *(ρ1/(N:ℝ)^4 + ρ1/((N:ℝ)^3*(a+3)))^2 < 518400*ℓ^2) :
    (σ^2+τ^2)*((σ+1)^2+τ^2)*((σ+2)^2+τ^2)*((σ+3)^2+τ^2)*((σ-1)^2+τ^2)
      * ((N:ℝ) ^ (-(σ+4)) + (N:ℝ) ^ (-(σ+3)) / (σ+3))^2 < 518400 * ℓ^2 := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have e4 := rpow_shift N hN σ 4
  have e3 := rpow_shift N hN σ 3
  push_cast at e3 e4
  rw [e3, e4]
  set ρ := (N:ℝ)^(-σ)
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : 0 ≤ ρ1 := le_trans hρ0.le hρ
  have hσ3 : 0 < σ + 3 := by linarith
  have hB : ρ/(N:ℝ)^4 + ρ/(N:ℝ)^3/(σ+3) ≤ ρ1/(N:ℝ)^4 + ρ1/((N:ℝ)^3*(a+3)) := by
    have i1 : ρ/(N:ℝ)^4 ≤ ρ1/(N:ℝ)^4 := div_le_div_of_nonneg_right hρ (by positivity)
    have i2 : ρ/(N:ℝ)^3/(σ+3) ≤ ρ1/((N:ℝ)^3*(a+3)) := by
      rw [div_div]
      exact div_le_div₀ hρ1 hρ (by positivity) (by nlinarith [pow_pos hN' 3])
    linarith
  have hB0 : 0 ≤ ρ/(N:ℝ)^4 + ρ/(N:ℝ)^3/(σ+3) :=
    add_nonneg (div_nonneg hρ0.le (by positivity)) (div_nonneg (div_nonneg hρ0.le (by positivity)) hσ3.le)
  have hB2 := pow_le_pow_left₀ hB0 hB 2
  have s1 : σ^2 ≤ b^2 := pow_le_pow_left₀ (by linarith) h2 2
  have s2 : τ^2 ≤ t1^2 := pow_le_pow_left₀ h3 h4 2
  have s3 : (σ+1)^2 ≤ (b+1)^2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have s5 : (σ+2)^2 ≤ (b+2)^2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have s6 : (σ+3)^2 ≤ (b+3)^2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have s4 : (1-σ)^2 ≤ (1-a)^2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have e5 : (σ-1)^2+τ^2 ≤ (1-a)^2+t1^2 := by
    have : (σ-1)^2 = (1-σ)^2 := by ring
    linarith
  have hL : (σ^2+τ^2)*((σ+1)^2+τ^2)*((σ+2)^2+τ^2)*((σ+3)^2+τ^2)*((σ-1)^2+τ^2) ≤
      (b^2+t1^2)*((b+1)^2+t1^2)*((b+2)^2+t1^2)*((b+3)^2+t1^2)*((1-a)^2+t1^2) := by
    apply mul_le_mul _ e5 (by positivity) (by positivity)
    apply mul_le_mul _ (by linarith) (by positivity) (by positivity)
    apply mul_le_mul _ (by linarith) (by positivity) (by positivity)
    exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have hP : 0 ≤ (b^2+t1^2)*((b+1)^2+t1^2)*((b+2)^2+t1^2)*((b+3)^2+t1^2)*((1-a)^2+t1^2) := by positivity
  have := mul_le_mul hL hB2 (sq_nonneg _) hP
  linarith

/-- box bounds for the quadratic atoms σ², τ², στ. -/
theorem box_quad (σ τ a b t0 t1 : ℝ) (ha : 0 ≤ a) (h1 : a ≤ σ) (h2 : σ ≤ b) (ht : 0 ≤ t0) (h3 : t0 ≤ τ) (h4 : τ ≤ t1) :
    (a^2 ≤ σ^2 ∧ σ^2 ≤ b^2) ∧ (t0^2 ≤ τ^2 ∧ τ^2 ≤ t1^2) ∧ (a*t0 ≤ σ*τ ∧ σ*τ ≤ b*t1) := by
  refine ⟨⟨pow_le_pow_left₀ ha h1 2, pow_le_pow_left₀ (by linarith) h2 2⟩,
    ⟨pow_le_pow_left₀ ht h3 2, pow_le_pow_left₀ (by linarith) h4 2⟩,
    ⟨mul_le_mul h1 h3 ht (by linarith), mul_le_mul h2 h4 (by linarith) (by linarith)⟩⟩

-- @@PRELUDE_END
theorem cs31_0 : ((-6246661323367/6250000000000) ≤ Real.cos (19235/2048) ∧ Real.cos (19235/2048) ≤ (-9994657868291/10000000000000)) ∧ ((3268165552503/100000000000000) ≤ Real.sin (19235/2048) ∧ Real.sin (19235/2048) ≤ (1634121630573/50000000000000)) := by
  have h0 := trig_base (19235/33554432) (49999991784677/50000000000000) (24999995892339/25000000000000) (14331190993/25000000000000) (28662381987/50000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (19235/33554432) (49999991784677/50000000000000) (24999995892339/25000000000000) (14331190993/25000000000000) (28662381987/50000000000000) (9999996713871/10000000000000) (19999993427743/20000000000000) (4999996713871/5000000000000) (9999993427743/10000000000000) (57324754553/50000000000000) (114649509111/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(19235/33554432) = (19235/16777216) by norm_num] at h1
  have h2 := trig_dbl (19235/16777216) (4999996713871/5000000000000) (9999993427743/10000000000000) (57324754553/50000000000000) (114649509111/100000000000000) (99999868554883/100000000000000) (12499983569363/12500000000000) (49999868554883/50000000000000) (6249983569363/6250000000000) (22929886751/10000000000000) (229298867521/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(19235/16777216) = (19235/8388608) by norm_num] at h2
  have h3 := trig_dbl (19235/8388608) (49999868554883/50000000000000) (6249983569363/6250000000000) (22929886751/10000000000000) (229298867521/100000000000000) (99999474220223/100000000000000) (24999868555077/25000000000000) (49999474220223/50000000000000) (12499868555077/12500000000000) (458596529411/100000000000000) (229298264717/50000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(19235/8388608) = (19235/4194304) by norm_num] at h3
  have h4 := trig_dbl (19235/4194304) (49999474220223/50000000000000) (12499868555077/12500000000000) (458596529411/100000000000000) (229298264717/50000000000000) (99997896891949/100000000000000) (9999789689229/10000000000000) (49997896891949/50000000000000) (4999789689229/5000000000000) (91718341399/10000000000000) (917183414039/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(19235/4194304) = (19235/2097152) by norm_num] at h4
  have h5 := trig_dbl (19235/2097152) (49997896891949/50000000000000) (4999789689229/5000000000000) (91718341399/10000000000000) (917183414039/100000000000000) (49995793872359/50000000000000) (99991587746083/100000000000000) (24995793872359/25000000000000) (49991587746083/50000000000000) (1834289670547/100000000000000) (917144835329/50000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(19235/2097152) = (19235/1048576) by norm_num] at h5
  have h6 := trig_dbl (19235/1048576) (24995793872359/25000000000000) (49991587746083/50000000000000) (1834289670547/100000000000000) (917144835329/50000000000000) (99966353809513/100000000000000) (99966353814973/100000000000000) (49966353809513/50000000000000) (49966353814973/50000000000000) (146718484823/4000000000000) (1833981060449/50000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(19235/1048576) = (19235/524288) by norm_num] at h6
  have h7 := trig_dbl (19235/524288) (49966353809513/50000000000000) (49966353814973/50000000000000) (146718484823/4000000000000) (1833981060449/50000000000000) (99865460520697/100000000000000) (99865460542523/100000000000000) (49865460520697/50000000000000) (49865460542523/50000000000000) (7330987723061/100000000000000) (7330987724509/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(19235/524288) = (19235/262144) by norm_num] at h7
  have h8 := trig_dbl (19235/262144) (49865460520697/50000000000000) (49865460542523/50000000000000) (7330987723061/100000000000000) (7330987724509/100000000000000) (99462566117647/100000000000000) (99462566204717/100000000000000) (49462566117647/50000000000000) (49462566204717/50000000000000) (182781539441/1250000000000) (14622523164569/100000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(19235/262144) = (19235/131072) by norm_num] at h8
  have h9 := trig_dbl (19235/131072) (49462566117647/50000000000000) (49462566204717/50000000000000) (182781539441/1250000000000) (14622523164569/100000000000000) (12232727234713/12500000000000) (97861818222241/100000000000000) (5982727234713/6250000000000) (47861818222241/50000000000000) (14465350367497/50000000000000) (28930700804301/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(19235/131072) = (19235/65536) by norm_num] at h9
  have h10 := trig_dbl (19235/65536) (5982727234713/6250000000000) (47861818222241/50000000000000) (14465350367497/50000000000000) (28930700804301/100000000000000) (4581507221117/5000000000000) (45815072870777/50000000000000) (2081507221117/2500000000000) (20815072870777/25000000000000) (11077407437221/20000000000000) (22154815087/40000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(19235/65536) = (19235/32768) by norm_num] at h10
  have h11 := trig_dbl (19235/32768) (2081507221117/2500000000000) (20815072870777/25000000000000) (11077407437221/20000000000000) (22154815087/40000000000) (13864551396999/20000000000000) (34661380689261/50000000000000) (3864551396999/10000000000000) (9661380689261/25000000000000) (46115407143661/50000000000000) (92230818094899/100000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(19235/32768) = (19235/16384) by norm_num] at h11
  have h12 := trig_dbl (19235/16384) (3864551396999/10000000000000) (9661380689261/25000000000000) (46115407143661/50000000000000) (92230818094899/100000000000000) (7467378750023/50000000000000) (14934764291653/100000000000000) (-17532621249977/25000000000000) (-35065235708347/50000000000000) (14257228888017/20000000000000) (14257232718349/20000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(19235/16384) = (19235/8192) by norm_num] at h12
  have h13 := trig_dbl (19235/8192) (-17532621249977/25000000000000) (-35065235708347/50000000000000) (14257228888017/20000000000000) (14257232718349/20000000000000) (49182830211277/100000000000000) (6147856157903/12500000000000) (-817169788723/50000000000000) (-102143842097/6250000000000) (-49993332264719/50000000000000) (-49993309150617/50000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(19235/8192) = (19235/4096) by norm_num] at h13
  have h14 := trig_dbl (19235/4096) (-817169788723/50000000000000) (-102143842097/6250000000000) (-49993332264719/50000000000000) (-49993309150617/50000000000000) (3338676633/12500000000000) (5342131709/20000000000000) (-6246661323367/6250000000000) (-9994657868291/10000000000000) (3268165552503/100000000000000) (1634121630573/50000000000000) h13.1 h13.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(19235/4096) = (19235/2048) by norm_num] at h14
  exact h14

theorem cs31_1 : ((-34047708832569/50000000000000) ≤ Real.cos (30487/2048) ∧ Real.cos (30487/2048) ≤ (-34047651598369/50000000000000)) ∧ ((36616274257997/50000000000000) ≤ Real.sin (30487/2048) ∧ Real.sin (30487/2048) ≤ (73232758554969/100000000000000)) := by
  have h0 := trig_base (30487/33554432) (49999979361903/50000000000000) (49999979361907/50000000000000) (45429163879/50000000000000) (45429163883/50000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (30487/33554432) (49999979361903/50000000000000) (49999979361907/50000000000000) (45429163879/50000000000000) (45429163883/50000000000000) (99999917447629/100000000000000) (49999958723823/50000000000000) (49999917447629/50000000000000) (24999958723823/25000000000000) (18171658051/10000000000000) (181716580527/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(30487/33554432) = (30487/16777216) by norm_num] at h1
  have h2 := trig_dbl (30487/16777216) (49999917447629/50000000000000) (24999958723823/25000000000000) (18171658051/10000000000000) (181716580527/100000000000000) (24999917447697/25000000000000) (99999669790857/100000000000000) (12499917447697/12500000000000) (49999669790857/50000000000000) (181716280487/50000000000000) (363432561009/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(30487/16777216) = (30487/8388608) by norm_num] at h2
  have h3 := trig_dbl (30487/8388608) (12499917447697/12500000000000) (49999669790857/50000000000000) (181716280487/50000000000000) (363432561009/100000000000000) (99998679167513/100000000000000) (9999867916779/10000000000000) (49998679167513/50000000000000) (4999867916779/5000000000000) (181715080399/25000000000000) (181715080417/25000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(30487/8388608) = (30487/4194304) by norm_num] at h3
  have h4 := trig_dbl (30487/4194304) (49998679167513/50000000000000) (4999867916779/5000000000000) (181715080399/25000000000000) (181715080417/25000000000000) (19998943347967/20000000000000) (6249669796309/6250000000000) (9998943347967/10000000000000) (3124669796309/3125000000000) (726841120381/50000000000000) (290736448183/20000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(30487/4194304) = (30487/2097152) by norm_num] at h4
  have h5 := trig_dbl (30487/2097152) (9998943347967/10000000000000) (3124669796309/3125000000000) (726841120381/50000000000000) (290736448183/20000000000000) (99978868075853/100000000000000) (9997886808029/10000000000000) (49978868075853/50000000000000) (4997886808029/5000000000000) (363382159283/12500000000000) (726764318659/25000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(30487/2097152) = (30487/1048576) by norm_num] at h5
  have h6 := trig_dbl (30487/1048576) (49978868075853/50000000000000) (4997886808029/5000000000000) (363382159283/12500000000000) (726764318659/25000000000000) (4995774508287/5000000000000) (49957745091741/50000000000000) (2495774508287/2500000000000) (24957745091741/25000000000000) (232466291199/4000000000000) (1452914320309/25000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(30487/1048576) = (30487/524288) by norm_num] at h6
  have h7 := trig_dbl (30487/524288) (2495774508287/2500000000000) (24957745091741/25000000000000) (232466291199/4000000000000) (1452914320309/25000000000000) (99662246339443/100000000000000) (24915561602573/25000000000000) (49662246339443/50000000000000) (12415561602573/12500000000000) (11603668872209/100000000000000) (2900917219713/25000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(30487/524288) = (30487/262144) by norm_num] at h7
  have h8 := trig_dbl (30487/262144) (49662246339443/50000000000000) (12415561602573/12500000000000) (11603668872209/100000000000000) (2900917219713/25000000000000) (4932677422959/5000000000000) (98653548740663/100000000000000) (2432677422959/2500000000000) (48653548740663/50000000000000) (11525285239459/50000000000000) (922022821/4000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(30487/262144) = (30487/131072) by norm_num] at h8
  have h9 := trig_dbl (30487/131072) (2432677422959/2500000000000) (48653548740663/50000000000000) (11525285239459/50000000000000) (922022821/4000000000) (94686711106791/100000000000000) (94686712202403/100000000000000) (44686711106791/50000000000000) (44686712202403/50000000000000) (44859681912311/100000000000000) (5607460282691/12500000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(30487/131072) = (30487/65536) by norm_num] at h9
  have h10 := trig_dbl (30487/65536) (44686711106791/50000000000000) (44686712202403/50000000000000) (44859681912311/100000000000000) (5607460282691/12500000000000) (79876085981671/100000000000000) (4992255618651/6250000000000) (29876085981671/50000000000000) (1867255618651/3125000000000) (80185265838319/100000000000000) (40092634214243/50000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(30487/65536) = (30487/32768) by norm_num] at h10
  have h11 := trig_dbl (30487/32768) (29876085981671/50000000000000) (1867255618651/3125000000000) (80185265838319/100000000000000) (40092634214243/50000000000000) (35703220543367/100000000000000) (3570322990473/10000000000000) (-14296779456633/50000000000000) (-1429677009527/5000000000000) (1916497517319/2000000000000) (95824891523923/100000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(30487/32768) = (30487/16384) by norm_num] at h11
  have h12 := trig_dbl (30487/16384) (-14296779456633/50000000000000) (-1429677009527/5000000000000) (1916497517319/2000000000000) (95824891523923/100000000000000) (204397635157/2500000000000) (1635183222653/20000000000000) (-1045602364843/1250000000000) (-8364816777347/10000000000000) (-54799493622933/100000000000000) (-5479944878653/10000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(30487/16384) = (30487/8192) by norm_num] at h12
  have h13 := trig_dbl (30487/8192) (-1045602364843/1250000000000) (-8364816777347/10000000000000) (-54799493622933/100000000000000) (-5479944878653/10000000000000) (13994031943717/20000000000000) (34985097771689/50000000000000) (3994031943717/10000000000000) (9985097771689/25000000000000) (45838734859893/50000000000000) (91677568198941/100000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(30487/8192) = (30487/4096) by norm_num] at h13
  have h14 := trig_dbl (30487/4096) (3994031943717/10000000000000) (9985097771689/25000000000000) (45838734859893/50000000000000) (91677568198941/100000000000000) (15952291167431/100000000000000) (15952348401631/100000000000000) (-34047708832569/50000000000000) (-34047651598369/50000000000000) (36616274257997/50000000000000) (73232758554969/100000000000000) h13.1 h13.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(30487/4096) = (30487/2048) by norm_num] at h14
  exact h14

theorem cs31_2 : ((49893185904191/50000000000000) ≤ Real.cos (19235/1024) ∧ Real.cos (19235/1024) ≤ (24946595441727/25000000000000)) ∧ ((-3266497403961/50000000000000) ≤ Real.sin (19235/1024) ∧ Real.sin (19235/1024) ≤ (-163320982771/2500000000000)) := by
  have h := trig_dbl (19235/2048) (-6246661323367/6250000000000) (-9994657868291/10000000000000) (3268165552503/100000000000000) (1634121630573/50000000000000) (99893185904191/100000000000000) (49946595441727/50000000000000) (49893185904191/50000000000000) (24946595441727/25000000000000) (-3266497403961/50000000000000) (-163320982771/2500000000000) cs31_0.1 cs31_0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(19235/2048) = (19235/1024) by norm_num] at h
  exact h

theorem cs31_3 : ((-49162505454101/50000000000000) ≤ Real.cos (89325/4096) ∧ Real.cos (89325/4096) ≤ (-24581244499731/25000000000000)) ∧ ((18226129429161/100000000000000) ≤ Real.sin (89325/4096) ∧ Real.sin (89325/4096) ≤ (9113165070953/50000000000000)) := by
  have h0 := trig_base (89325/134217728) (24999994463487/25000000000000) (99999977853951/100000000000000) (16638076567/25000000000000) (66552306271/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (89325/134217728) (24999994463487/25000000000000) (99999977853951/100000000000000) (16638076567/25000000000000) (66552306271/100000000000000) (999999557079/1000000000000) (99999955707907/100000000000000) (499999557079/500000000000) (49999955707907/50000000000000) (66552291529/50000000000000) (26620916613/20000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(89325/134217728) = (89325/67108864) by norm_num] at h1
  have h2 := trig_dbl (89325/67108864) (499999557079/500000000000) (49999955707907/50000000000000) (66552291529/50000000000000) (26620916613/20000000000000) (49999911415839/50000000000000) (99999822831707/100000000000000) (24999911415839/25000000000000) (49999822831707/50000000000000) (33276116287/12500000000000) (266208930311/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(89325/67108864) = (89325/33554432) by norm_num] at h2
  have h3 := trig_dbl (89325/33554432) (24999911415839/25000000000000) (49999822831707/50000000000000) (33276116287/12500000000000) (266208930311/100000000000000) (99999291327967/100000000000000) (24999822832021/25000000000000) (49999291327967/50000000000000) (12499822832021/12500000000000) (13310399351/2500000000000) (532415974071/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(89325/33554432) = (89325/16777216) by norm_num] at h3
  have h4 := trig_dbl (89325/16777216) (49999291327967/50000000000000) (12499822832021/12500000000000) (13310399351/2500000000000) (532415974071/100000000000000) (24999291332989/25000000000000) (3999886613297/4000000000000) (12499291332989/12500000000000) (1999886613297/2000000000000) (1064816855747/100000000000000) (1064816855813/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(89325/16777216) = (89325/8388608) by norm_num] at h4
  have h5 := trig_dbl (89325/8388608) (12499291332989/12500000000000) (1999886613297/2000000000000) (1064816855747/100000000000000) (1064816855813/100000000000000) (99988661649237/100000000000000) (49994330825557/50000000000000) (49988661649237/50000000000000) (24994330825557/25000000000000) (2129512975401/100000000000000) (1064756487777/50000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(89325/8388608) = (89325/4194304) by norm_num] at h5
  have h6 := trig_dbl (89325/4194304) (49988661649237/50000000000000) (24994330825557/25000000000000) (2129512975401/100000000000000) (1064756487777/50000000000000) (3998186069571/4000000000000) (99954651746783/100000000000000) (1998186069571/2000000000000) (49954651746783/50000000000000) (4258060144199/100000000000000) (2129030072333/50000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(89325/4194304) = (89325/2097152) by norm_num] at h6
  have h7 := trig_dbl (89325/2097152) (1998186069571/2000000000000) (49954651746783/50000000000000) (4258060144199/100000000000000) (2129030072333/50000000000000) (9981868921569/10000000000000) (19963737849139/20000000000000) (4981868921569/5000000000000) (9963737849139/10000000000000) (8508396463533/100000000000000) (4254198232873/50000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(89325/2097152) = (89325/1048576) by norm_num] at h7
  have h8 := trig_dbl (89325/1048576) (4981868921569/5000000000000) (9963737849139/10000000000000) (8508396463533/100000000000000) (4254198232873/50000000000000) (4963803590339/5000000000000) (49638035963183/50000000000000) (2463803590339/2500000000000) (24638035963183/25000000000000) (5425627637/32000000000) (16955086380247/100000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(89325/1048576) = (89325/524288) by norm_num] at h8
  have h9 := trig_dbl (89325/524288) (2463803590339/2500000000000) (24638035963183/25000000000000) (5425627637/32000000000) (16955086380247/100000000000000) (97125250108277/100000000000000) (6070328161231/6250000000000) (47125250108277/50000000000000) (2945328161231/3125000000000) (33419202129707/100000000000000) (2088700139977/6250000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(89325/524288) = (89325/262144) by norm_num] at h9
  have h10 := trig_dbl (89325/262144) (47125250108277/50000000000000) (2945328161231/3125000000000) (33419202129707/100000000000000) (2088700139977/6250000000000) (44415783955353/50000000000000) (44415784843983/50000000000000) (19415783955353/25000000000000) (19415784843983/25000000000000) (3149776517563/5000000000000) (7874441398581/12500000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(89325/262144) = (89325/131072) by norm_num] at h10
  have h11 := trig_dbl (89325/131072) (19415783955353/25000000000000) (19415784843983/25000000000000) (3149776517563/5000000000000) (7874441398581/12500000000000) (1206312533123/2000000000000) (12063126435451/20000000000000) (206312533123/1000000000000) (2063126435451/10000000000000) (19569721719247/20000000000000) (97848614375297/100000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(89325/131072) = (89325/65536) by norm_num] at h11
  have h12 := trig_dbl (89325/65536) (206312533123/1000000000000) (2063126435451/10000000000000) (19569721719247/20000000000000) (97848614375297/100000000000000) (2128243066181/50000000000000) (4256490688657/100000000000000) (-22871756933819/25000000000000) (-45743509311343/50000000000000) (403747886041/1000000000000) (20187406298993/50000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(89325/65536) = (89325/32768) by norm_num] at h12
  have h13 := trig_dbl (89325/32768) (-22871756933819/25000000000000) (-45743509311343/50000000000000) (403747886041/1000000000000) (20187406298993/50000000000000) (20924686441169/25000000000000) (5231172652397/6250000000000) (8424686441169/12500000000000) (2106172652397/3125000000000) (-73875431999171/100000000000000) (-36937690369103/50000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(89325/32768) = (89325/16384) by norm_num] at h13
  have h14 := trig_dbl (89325/16384) (8424686441169/12500000000000) (2106172652397/3125000000000) (-73875431999171/100000000000000) (-36937690369103/50000000000000) (4542421864449/10000000000000) (2271213179753/5000000000000) (-457578135551/5000000000000) (-228786820247/2500000000000) (-24895106329707/25000000000000) (-99580306950617/100000000000000) h13.1 h13.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(89325/16384) = (89325/8192) by norm_num] at h14
  have h15 := trig_dbl (89325/8192) (-457578135551/5000000000000) (-228786820247/2500000000000) (-24895106329707/25000000000000) (-99580306950617/100000000000000) (837494545899/100000000000000) (418755500269/50000000000000) (-49162505454101/50000000000000) (-24581244499731/25000000000000) (18226129429161/100000000000000) (9113165070953/50000000000000) h14.1 h14.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(89325/8192) = (89325/4096) by norm_num] at h15
  exact h15

theorem cs31_4 : ((4104094553837/6250000000000) ≤ Real.cos (24861/1024) ∧ Real.cos (24861/1024) ≤ (16416417132009/25000000000000)) ∧ ((-75419145428667/100000000000000) ≤ Real.sin (24861/1024) ∧ Real.sin (24861/1024) ≤ (-75418911554151/100000000000000)) := by
  have h0 := trig_base (24861/33554432) (49999986276103/50000000000000) (9999997255221/10000000000000) (74091546907/100000000000000) (74091546911/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (24861/33554432) (49999986276103/50000000000000) (9999997255221/10000000000000) (74091546907/100000000000000) (74091546911/100000000000000) (99999945104419/100000000000000) (24999986276107/25000000000000) (49999945104419/50000000000000) (12499986276107/12500000000000) (148183053141/100000000000000) (2963661063/2000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(24861/33554432) = (24861/16777216) by norm_num] at h1
  have h2 := trig_dbl (24861/16777216) (49999945104419/50000000000000) (12499986276107/12500000000000) (148183053141/100000000000000) (2963661063/2000000000000) (24999945104449/25000000000000) (99999780417833/100000000000000) (12499945104449/12500000000000) (49999780417833/50000000000000) (148182890449/50000000000000) (296365780917/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(24861/16777216) = (24861/8388608) by norm_num] at h2
  have h3 := trig_dbl (24861/8388608) (12499945104449/12500000000000) (49999780417833/50000000000000) (148182890449/50000000000000) (296365780917/100000000000000) (12499890209139/12500000000000) (99999121673261/100000000000000) (6249890209139/6250000000000) (49999121673261/50000000000000) (592728958729/100000000000000) (592728958769/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(24861/8388608) = (24861/4194304) by norm_num] at h3
  have h4 := trig_dbl (24861/4194304) (6249890209139/6250000000000) (49999121673261/50000000000000) (592728958729/100000000000000) (592728958769/100000000000000) (49998243361653/50000000000000) (99996486723903/100000000000000) (24998243361653/25000000000000) (49996486723903/50000000000000) (592718546533/50000000000000) (1185437093151/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(24861/4194304) = (24861/2097152) by norm_num] at h4
  have h5 := trig_dbl (24861/2097152) (24998243361653/25000000000000) (49996486723903/50000000000000) (592718546533/50000000000000) (1185437093151/100000000000000) (24996486846737/25000000000000) (99985947389337/100000000000000) (12496486846737/12500000000000) (49985947389337/50000000000000) (2370707595391/100000000000000) (237070759559/10000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(24861/2097152) = (24861/1048576) by norm_num] at h5
  have h6 := trig_dbl (24861/1048576) (12496486846737/12500000000000) (49985947389337/50000000000000) (2370707595391/100000000000000) (237070759559/10000000000000) (99943797446829/100000000000000) (99943797456383/100000000000000) (49943797446829/50000000000000) (49943797456383/50000000000000) (2370041302661/50000000000000) (4740082605947/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(24861/1048576) = (24861/524288) by norm_num] at h6
  have h7 := trig_dbl (24861/524288) (49943797446829/50000000000000) (49943797456383/50000000000000) (2370041302661/50000000000000) (4740082605947/100000000000000) (19955063227279/20000000000000) (99775316174569/100000000000000) (9955063227279/10000000000000) (49775316174569/50000000000000) (9469509020857/100000000000000) (4734754511959/50000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(24861/524288) = (24861/262144) by norm_num] at h7
  have h8 := trig_dbl (24861/262144) (9955063227279/10000000000000) (49775316174569/50000000000000) (9469509020857/100000000000000) (4734754511959/50000000000000) (49551641929561/50000000000000) (99103284011133/100000000000000) (24551641929561/25000000000000) (49103284011133/50000000000000) (294592378231/1562500000000) (18853912227339/100000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(24861/262144) = (24861/131072) by norm_num] at h8
  have h9 := trig_dbl (24861/131072) (24551641929561/25000000000000) (49103284011133/50000000000000) (294592378231/1562500000000) (18853912227339/100000000000000) (4822264971499/5000000000000) (1205566250339/1250000000000) (2322264971499/2500000000000) (580566250339/625000000000) (37031560117787/100000000000000) (37031560272801/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(24861/131072) = (24861/65536) by norm_num] at h9
  have h10 := trig_dbl (24861/65536) (2322264971499/2500000000000) (580566250339/625000000000) (37031560117787/100000000000000) (37031560272801/100000000000000) (4314331678281/5000000000000) (5392914736523/6250000000000) (1814331678281/2500000000000) (2267914736523/3125000000000) (17199418980299/25000000000000) (13759535418741/20000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(24861/65536) = (24861/32768) by norm_num] at h10
  have h11 := trig_dbl (24861/32768) (1814331678281/2500000000000) (2267914736523/3125000000000) (17199418980299/25000000000000) (13759535418741/20000000000000) (52668791021023/100000000000000) (6583599682737/12500000000000) (2668791021023/50000000000000) (333599682737/6250000000000) (24964360563187/25000000000000) (49928725030197/50000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(24861/32768) = (24861/16384) by norm_num] at h11
  have h12 := trig_dbl (24861/16384) (2668791021023/50000000000000) (333599682737/6250000000000) (24964360563187/25000000000000) (49928725030197/50000000000000) (56979564111/20000000000000) (56979839141/20000000000000) (-9943020435889/10000000000000) (-9943020160859/10000000000000) (5329972905329/50000000000000) (1332496546363/12500000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(24861/16384) = (24861/8192) by norm_num] at h12
  have h13 := trig_dbl (24861/8192) (-9943020435889/10000000000000) (-9943020160859/10000000000000) (5329972905329/50000000000000) (1332496546363/12500000000000) (6178978119953/6250000000000) (98863655388507/100000000000000) (3053978119953/3125000000000) (48863655388507/50000000000000) (-21198464625983/100000000000000) (-21198411221807/100000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(24861/8192) = (24861/4096) by norm_num] at h13
  have h14 := trig_dbl (24861/4096) (3053978119953/3125000000000) (48863655388507/50000000000000) (-21198464625983/100000000000000) (-21198411221807/100000000000000) (95506251337233/100000000000000) (95506272717071/100000000000000) (45506251337233/50000000000000) (45506272717071/50000000000000) (-2071668940499/5000000000000) (-8286653958293/20000000000000) h13.1 h13.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(24861/4096) = (24861/2048) by norm_num] at h14
  have h15 := trig_dbl (24861/2048) (45506251337233/50000000000000) (45506272717071/50000000000000) (-2071668940499/5000000000000) (-8286653958293/20000000000000) (10354094553837/12500000000000) (41416417132009/50000000000000) (4104094553837/6250000000000) (16416417132009/25000000000000) (-75419145428667/100000000000000) (-75418911554151/100000000000000) h14.1 h14.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(24861/2048) = (24861/1024) by norm_num] at h15
  exact h15

theorem rcband_31_b0 (s : ℂ) (h1 : (1/2) ≤ s.re) (h2 : s.re ≤ (3/4)) (h3 : (27/2) ≤ s.im) (h4 : s.im ≤ (68/5)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hq := box_quad s.re s.im (1/2) (3/4) (27/2) (68/5) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 32 48 (148650889/250000000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (27/2) (68/5) (19235/2048) (3471181513/100000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (19235/2048) _ _ _ _ (3471181513/100000000000) cs31_0.1 cs31_0.2 hx2.1 hx2.2
  have t2 := tproj_lb (819273/1000000) (143307/250000) 2 (s.re - 1) s.im s.re s.im (148650889/250000000) (707106783/1000000000) _ _ _ _ (14657883/2000000) (151821651/20000000) (4481397/400000) (28571817/2500000) (-1962631934231/250000000000) (-11601069743/500000000000) (-69594597539/12500000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 32 48 (54836417/125000000) (577350271/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (27/2) (68/5) (30487/2048) (549645767/10000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (30487/2048) _ _ _ _ (549645767/10000000000) cs31_1.1 cs31_1.2 hx3.1 hx3.2
  have t3 := tproj_lb (819273/1000000) (143307/250000) 3 (s.re - 1) s.im s.re s.im (54836417/125000000) (577350271/1000000000) _ _ _ _ (14657883/2000000) (151821651/20000000) (4481397/400000) (28571817/2500000) (-43643906303/7812500000) (1897201964431/250000000000) (878430201519/1000000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ4 := rpowN_encl 4 (by norm_num) s.re 32 48 (353553389/1000000000) (500000001/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx4 := phase_boundN 4 (6931471803/5000000000) (108304247/78125000) log4_encl s.im (27/2) (68/5) (19235/1024) (3471181513/50000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc4 := trig_shift (s.im * Real.log ((4:ℕ):ℝ)) (19235/1024) _ _ _ _ (3471181513/50000000000) cs31_2.1 cs31_2.2 hx4.1 hx4.2
  have t4 := tproj_lb (819273/1000000) (143307/250000) 4 (s.re - 1) s.im s.re s.im (353553389/1000000000) (500000001/1000000000) _ _ _ _ (14657883/2000000) (151821651/20000000) (4481397/400000) (28571817/2500000) (1360896617983/200000000000) (-770030916081/500000000000) (930626988401/500000000000) hρ4 (by norm_num) hc4.1 hc4.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ5 := rpowN_encl 5 (by norm_num) s.re 32 48 (59813951/200000000) (447213597/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx5 := phase_boundN 5 (8047189559/5000000000) (16094379131/10000000000) log5n_encl s.im (27/2) (68/5) (89325/4096) (16098858007/200000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc5 := trig_shift (s.im * Real.log ((5:ℕ):ℝ)) (89325/4096) _ _ _ _ (16098858007/200000000000) cs31_3.1 cs31_3.2 hx5.1 hx5.2
  have t5 := tproj_lb (819273/1000000) (143307/250000) 5 (s.re - 1) s.im s.re s.im (59813951/200000000) (447213597/1000000000) _ _ _ _ (14657883/2000000) (151821651/20000000) (4481397/400000) (28571817/2500000) (-4037485772899/500000000000) (142518233617/125000000000) (-1550674167759/500000000000) hρ5 (by norm_num) hc5.1 hc5.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ6 := rpowN_encl 6 (by norm_num) s.re 32 48 (260847429/1000000000) (102062073/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx6 := phase_boundN 6 (8958797343/5000000000) (8958797349/5000000000) log6_encl s.im (27/2) (68/5) (24861/1024) (4480423839/50000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc6 := trig_shift (s.im * Real.log ((6:ℕ):ℝ)) (24861/1024) _ _ _ _ (4480423839/50000000000) cs31_4.1 cs31_4.2 hx6.1 hx6.2
  have t6 := tproj_lb (819273/1000000) (143307/250000) 6 ((s.re - 1)/2 + 6 + (s.re^2 - s.re - s.im^2)/(12*6)) (s.im/2 + (2*s.re*s.im - s.im)/(12*6)) s.re s.im (260847429/1000000000) (102062073/250000000) _ _ _ _ (809080343177/125000000000) (6689399170313/1000000000000) (115675341/32000000) (1913460299167/500000000000) (734058079461/200000000000) (-201822208567/62500000000) (115068946303/1000000000000) hρ6 (by norm_num) hc6.1 hc6.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN4 5 s (by linarith) hs1 (819273/1000000) (143307/250000) (757389242993/500000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3, t4, t5, t6]
  · exact K_box4 6 (by norm_num) s.re s.im (1/2) (3/4) (68/5) (102062073/250000000) (757389242993/500000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ6.2 (by norm_num)

theorem rcband_31_b1 (s : ℂ) (h1 : (3/4) ≤ s.re) (h2 : s.re ≤ (1)) (h3 : (27/2) ≤ s.im) (h4 : s.im ≤ (68/5)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hq := box_quad s.re s.im (3/4) (1) (27/2) (68/5) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 48 64 (499999999/1000000000) (594603559/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (27/2) (68/5) (19235/2048) (3471181513/100000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (19235/2048) _ _ _ _ (3471181513/100000000000) cs31_0.1 cs31_0.2 hx2.1 hx2.2
  have t2 := tproj_lb (150829/250000) (12459/15625) 2 (s.re - 1) s.im s.re s.im (499999999/1000000000) (594603559/1000000000) _ _ _ _ (10613747/1000000) (847212/78125) (4072383/500000) (656597/78125) (-11214946503869/1000000000000) (-17062357839/1000000000000) (-1669648110973/250000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 48 64 (83333333/250000000) (438691339/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (27/2) (68/5) (30487/2048) (549645767/10000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (30487/2048) _ _ _ _ (549645767/10000000000) cs31_1.1 cs31_1.2 hx3.1 hx3.2
  have t3 := tproj_lb (150829/250000) (12459/15625) 3 (s.re - 1) s.im s.re s.im (83333333/250000000) (438691339/1000000000) _ _ _ _ (10613747/1000000) (847212/78125) (4072383/500000) (656597/78125) (-997566718183/125000000000) (5516946096953/1000000000000) (-108075456427/100000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ4 := rpowN_encl 4 (by norm_num) s.re 48 64 (249999999/1000000000) (22097087/62500000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx4 := phase_boundN 4 (6931471803/5000000000) (108304247/78125000) log4_encl s.im (27/2) (68/5) (19235/1024) (3471181513/50000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc4 := trig_shift (s.im * Real.log ((4:ℕ):ℝ)) (19235/1024) _ _ _ _ (3471181513/50000000000) cs31_2.1 cs31_2.2 hx4.1 hx4.2
  have t4 := tproj_lb (150829/250000) (12459/15625) 4 (s.re - 1) s.im s.re s.im (249999999/1000000000) (22097087/62500000) _ _ _ _ (10613747/1000000) (847212/78125) (4072383/500000) (656597/78125) (9854228196819/1000000000000) (-1132528579543/1000000000000) (2180424895597/1000000000000) hρ4 (by norm_num) hc4.1 hc4.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ5 := rpowN_encl 5 (by norm_num) s.re 48 64 (199999999/1000000000) (149534879/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx5 := phase_boundN 5 (8047189559/5000000000) (16094379131/10000000000) log5n_encl s.im (27/2) (68/5) (89325/4096) (16098858007/200000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc5 := trig_shift (s.im * Real.log ((5:ℕ):ℝ)) (89325/4096) _ _ _ _ (16098858007/200000000000) cs31_3.1 cs31_3.2 hx5.1 hx5.2
  have t5 := tproj_lb (150829/250000) (12459/15625) 5 (s.re - 1) s.im s.re s.im (199999999/1000000000) (149534879/500000000) _ _ _ _ (10613747/1000000) (847212/78125) (4072383/500000) (656597/78125) (-11535577854269/1000000000000) (828868436191/1000000000000) (-3202052994641/1000000000000) hρ5 (by norm_num) hc5.1 hc5.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ6 := rpowN_encl 6 (by norm_num) s.re 48 64 (33333333/200000000) (32605929/125000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx6 := phase_boundN 6 (8958797343/5000000000) (8958797349/5000000000) log6_encl s.im (27/2) (68/5) (24861/1024) (4480423839/50000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc6 := trig_shift (s.im * Real.log ((6:ℕ):ℝ)) (24861/1024) _ _ _ _ (4480423839/50000000000) cs31_4.1 cs31_4.2 hx6.1 hx6.2
  have t6 := tproj_lb (150829/250000) (12459/15625) 6 ((s.re - 1)/2 + 6 + (s.re^2 - s.re - s.im^2)/(12*6)) (s.im/2 + (2*s.re*s.im - s.im)/(12*6)) s.re s.im (33333333/200000000) (32605929/125000000) _ _ _ _ (3725050297847/500000000000) (7665524641667/1000000000000) (10904367/8000000) (395592833889/250000000000) (2112277299307/500000000000) (-267040964773/200000000000) (19262331639/40000000000) hρ6 (by norm_num) hc6.1 hc6.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN4 5 s (by linarith) hs1 (150829/250000) (12459/15625) (2314330183769/1000000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3, t4, t5, t6]
  · exact K_box4 6 (by norm_num) s.re s.im (3/4) (1) (68/5) (32605929/125000000) (2314330183769/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ6.2 (by norm_num)

set_option maxHeartbeats 8000000 in
theorem rcband_31 (s : ℂ) (h1 : (1/2) ≤ s.re) (h2 : s.re ≤ 1) (h3 : (27/2) ≤ s.im) (h4 : s.im ≤ (68/5)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  rcases le_total s.re (3/4) with hh | hh
  · 
    exact rcband_31_b0 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
  · 
    exact rcband_31_b1 s (by linarith) (by linarith) (by linarith) (by linarith) hs1

end EM

#print axioms EM.rcband_31
