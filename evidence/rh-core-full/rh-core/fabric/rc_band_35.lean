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
theorem cs35_0 : ((-48713678789841/50000000000000) ≤ Real.cos (39535/4096) ∧ Real.cos (39535/4096) ≤ (-48713670432541/50000000000000)) ∧ ((-5634234063493/25000000000000) ≤ Real.sin (39535/4096) ∧ Real.sin (39535/4096) ≤ (-11268426449033/50000000000000)) := by
  have h0 := trig_base (39535/67108864) (99999982647033/100000000000000) (19999996529407/20000000000000) (58911737371/100000000000000) (58911737373/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (39535/67108864) (99999982647033/100000000000000) (19999996529407/20000000000000) (58911737371/100000000000000) (58911737373/100000000000000) (99999965294069/100000000000000) (49999982647037/50000000000000) (49999965294069/50000000000000) (24999982647037/25000000000000) (14727931787/12500000000000) (117823454301/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(39535/67108864) = (39535/33554432) by norm_num] at h1
  have h2 := trig_dbl (39535/33554432) (49999965294069/50000000000000) (24999982647037/25000000000000) (14727931787/12500000000000) (117823454301/100000000000000) (24999965294081/25000000000000) (19999972235269/20000000000000) (12499965294081/12500000000000) (9999972235269/10000000000000) (9425869801/4000000000000) (58911686259/25000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(39535/33554432) = (39535/16777216) by norm_num] at h2
  have h3 := trig_dbl (39535/16777216) (12499965294081/12500000000000) (9999972235269/10000000000000) (9425869801/4000000000000) (58911686259/25000000000000) (49999722353033/50000000000000) (99999444706151/100000000000000) (24999722353033/25000000000000) (49999444706151/50000000000000) (117823045379/25000000000000) (471292181539/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(39535/16777216) = (39535/8388608) by norm_num] at h3
  have h4 := trig_dbl (39535/8388608) (24999722353033/25000000000000) (49999444706151/50000000000000) (117823045379/25000000000000) (471292181539/100000000000000) (49998889418299/50000000000000) (99997778836939/100000000000000) (24998889418299/25000000000000) (49997778836939/50000000000000) (235643473701/25000000000000) (942573894853/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(39535/8388608) = (39535/4194304) by norm_num] at h4
  have h5 := trig_dbl (39535/4194304) (24998889418299/25000000000000) (49997778836939/50000000000000) (235643473701/25000000000000) (942573894853/100000000000000) (49995557771867/50000000000000) (99991115545099/100000000000000) (24995557771867/25000000000000) (49991115545099/50000000000000) (942532022591/50000000000000) (942532022647/50000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(39535/4194304) = (39535/2097152) by norm_num] at h5
  have h6 := trig_dbl (39535/2097152) (24995557771867/25000000000000) (49991115545099/50000000000000) (942532022591/50000000000000) (942532022647/50000000000000) (49982232666139/50000000000000) (49982232668869/50000000000000) (24982232666139/25000000000000) (24982232668869/25000000000000) (3769458179601/100000000000000) (3769458179929/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(39535/2097152) = (39535/1048576) by norm_num] at h6
  have h7 := trig_dbl (39535/1048576) (24982232666139/25000000000000) (24982232668869/25000000000000) (3769458179601/100000000000000) (3769458179929/100000000000000) (6241119489851/6250000000000) (99857911859441/100000000000000) (3116119489851/3125000000000) (49857911859441/50000000000000) (1506711700289/20000000000000) (301342340117/4000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(39535/1048576) = (39535/524288) by norm_num] at h7
  have h8 := trig_dbl (39535/524288) (3116119489851/3125000000000) (49857911859441/50000000000000) (1506711700289/20000000000000) (301342340117/4000000000000) (99432454912299/100000000000000) (12429056874919/12500000000000) (49432454912299/50000000000000) (6179056874919/6250000000000) (7512149911771/50000000000000) (939018739567/6250000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(39535/524288) = (39535/262144) by norm_num] at h8
  have h9 := trig_dbl (39535/262144) (49432454912299/50000000000000) (6179056874919/6250000000000) (7512149911771/50000000000000) (939018739567/6250000000000) (48871351973129/50000000000000) (97742704290519/100000000000000) (23871351973129/25000000000000) (47742704290519/50000000000000) (7426880236161/25000000000000) (5941504203161/20000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(39535/262144) = (39535/131072) by norm_num] at h9
  have h10 := trig_dbl (39535/131072) (23871351973129/25000000000000) (47742704290519/50000000000000) (7426880236161/25000000000000) (5941504203161/20000000000000) (91174631204001/100000000000000) (45587316259439/50000000000000) (41174631204001/50000000000000) (20587316259439/25000000000000) (11346539019499/20000000000000) (56732695642479/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(39535/131072) = (39535/65536) by norm_num] at h10
  have h11 := trig_dbl (39535/65536) (41174631204001/50000000000000) (20587316259439/25000000000000) (11346539019499/20000000000000) (56732695642479/100000000000000) (67814010191419/100000000000000) (33907007261293/50000000000000) (17814010191419/50000000000000) (8907007261293/25000000000000) (18687582382787/20000000000000) (93437915795377/100000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(39535/65536) = (39535/32768) by norm_num] at h11
  have h12 := trig_dbl (39535/32768) (17814010191419/50000000000000) (8907007261293/25000000000000) (18687582382787/20000000000000) (93437915795377/100000000000000) (12693558363999/100000000000000) (12693564536437/100000000000000) (-37306441636001/50000000000000) (-37306435463563/50000000000000) (66580156603989/100000000000000) (66580175557561/100000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(39535/32768) = (39535/16384) by norm_num] at h12
  have h13 := trig_dbl (39535/16384) (-37306441636001/50000000000000) (-37306435463563/50000000000000) (66580156603989/100000000000000) (66580175557561/100000000000000) (55670805079879/100000000000000) (27835411750807/50000000000000) (5670805079879/50000000000000) (2835411750807/25000000000000) (-49677388671057/50000000000000) (-3974189304801/4000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(39535/16384) = (39535/8192) by norm_num] at h13
  have h14 := trig_dbl (39535/8192) (5670805079879/50000000000000) (2835411750807/25000000000000) (-49677388671057/50000000000000) (-3974189304801/4000000000000) (1286321210159/100000000000000) (1286329567459/100000000000000) (-48713678789841/50000000000000) (-48713670432541/50000000000000) (-5634234063493/25000000000000) (-11268426449033/50000000000000) h13.1 h13.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(39535/8192) = (39535/4096) by norm_num] at h14
  exact h14

theorem cs35_1 : ((-45858708664083/50000000000000) ≤ Real.cos (62661/4096) ∧ Real.cos (62661/4096) ≤ (-45858674870137/50000000000000)) ∧ ((4981078522221/12500000000000) ≤ Real.sin (62661/4096) ∧ Real.sin (62661/4096) ≤ (39848835708241/100000000000000)) := by
  have h0 := trig_base (62661/67108864) (24999989102047/25000000000000) (99999956408197/100000000000000) (18674430517/20000000000000) (46686076297/50000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (62661/67108864) (24999989102047/25000000000000) (99999956408197/100000000000000) (18674430517/20000000000000) (46686076297/50000000000000) (19999982563279/20000000000000) (49999956408207/50000000000000) (9999982563279/10000000000000) (24999956408207/25000000000000) (46686055941/25000000000000) (186744223783/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(62661/67108864) = (62661/33554432) by norm_num] at h1
  have h2 := trig_dbl (62661/33554432) (9999982563279/10000000000000) (24999956408207/25000000000000) (46686055941/25000000000000) (186744223783/100000000000000) (24999912816471/25000000000000) (99999651265961/100000000000000) (12499912816471/12500000000000) (49999651265961/50000000000000) (186743898143/50000000000000) (14939511853/4000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(62661/33554432) = (62661/16777216) by norm_num] at h2
  have h3 := trig_dbl (62661/16777216) (12499912816471/12500000000000) (49999651265961/50000000000000) (186743898143/50000000000000) (14939511853/4000000000000) (249996512671/250000000000) (99998605068709/100000000000000) (124996512671/125000000000) (49998605068709/50000000000000) (373485191327/50000000000000) (373485191367/50000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(62661/16777216) = (62661/8388608) by norm_num] at h3
  have h4 := trig_dbl (62661/8388608) (124996512671/125000000000) (49998605068709/50000000000000) (373485191327/50000000000000) (373485191367/50000000000000) (99994420351433/100000000000000) (9999442035267/10000000000000) (49994420351433/50000000000000) (4999442035267/5000000000000) (373474771601/25000000000000) (746949543287/50000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(62661/8388608) = (62661/4194304) by norm_num] at h4
  have h5 := trig_dbl (62661/4194304) (49994420351433/50000000000000) (4999442035267/5000000000000) (373474771601/25000000000000) (746949543287/50000000000000) (99977682651031/100000000000000) (99977682655979/100000000000000) (49977682651031/50000000000000) (49977682655979/50000000000000) (746866188883/25000000000000) (2987464755947/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(62661/4194304) = (62661/2097152) by norm_num] at h5
  have h6 := trig_dbl (62661/2097152) (49977682651031/50000000000000) (49977682655979/50000000000000) (746866188883/25000000000000) (2987464755947/100000000000000) (49955375263343/50000000000000) (9991075054647/10000000000000) (24955375263343/25000000000000) (4991075054647/5000000000000) (1493065654831/25000000000000) (2986131310373/50000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(62661/2097152) = (62661/1048576) by norm_num] at h6
  have h7 := trig_dbl (62661/1048576) (24955375263343/25000000000000) (4991075054647/5000000000000) (1493065654831/25000000000000) (2986131310373/50000000000000) (99643320725483/100000000000000) (99643320804479/100000000000000) (49643320725483/50000000000000) (49643320804479/50000000000000) (11923204386917/100000000000000) (11923204394483/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(62661/1048576) = (62661/524288) by norm_num] at h7
  have h8 := trig_dbl (62661/524288) (49643320725483/50000000000000) (49643320804479/50000000000000) (11923204386917/100000000000000) (11923204394483/100000000000000) (49289185853063/50000000000000) (98578372019857/100000000000000) (24289185853063/25000000000000) (48578372019857/50000000000000) (739884324319/3125000000000) (5919074607727/25000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(62661/524288) = (62661/262144) by norm_num] at h8
  have h9 := trig_dbl (62661/262144) (24289185853063/25000000000000) (48578372019857/50000000000000) (739884324319/3125000000000) (5919074607727/25000000000000) (94394327904741/100000000000000) (47197164561993/50000000000000) (44394327904741/50000000000000) (22197164561993/25000000000000) (46006240929669/100000000000000) (46006241329193/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(62661/262144) = (62661/131072) by norm_num] at h9
  have h10 := trig_dbl (62661/131072) (44394327904741/50000000000000) (22197164561993/25000000000000) (46006240929669/100000000000000) (46006241329193/100000000000000) (39417127002273/50000000000000) (2463570572961/3125000000000) (14417127002273/25000000000000) (901070572961/1562500000000) (81696645819849/100000000000000) (81696648773029/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(62661/131072) = (62661/65536) by norm_num] at h10
  have h11 := trig_dbl (62661/65536) (14417127002273/25000000000000) (901070572961/1562500000000) (81696645819849/100000000000000) (81696648773029/100000000000000) (33256568159947/100000000000000) (33256578148609/100000000000000) (-16743431840053/50000000000000) (-16743421851391/50000000000000) (47113236737779/50000000000000) (94226491032201/100000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(62661/65536) = (62661/32768) by norm_num] at h11
  have h12 := trig_dbl (62661/32768) (-16743431840053/50000000000000) (-16743421851391/50000000000000) (47113236737779/50000000000000) (94226491032201/100000000000000) (2242737402349/20000000000000) (11213700391301/100000000000000) (-7757262597651/10000000000000) (-38786299608699/50000000000000) (-63106993205001/100000000000000) (-31553471899403/50000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(62661/32768) = (62661/16384) by norm_num] at h12
  have h13 := trig_dbl (62661/16384) (-7757262597651/10000000000000) (-38786299608699/50000000000000) (-63106993205001/100000000000000) (-31553471899403/50000000000000) (6017508149343/10000000000000) (15043780752229/25000000000000) (1017508149343/5000000000000) (2543780752229/12500000000000) (12238424147849/12500000000000) (783260028863/800000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(62661/16384) = (62661/8192) by norm_num] at h13
  have h14 := trig_dbl (62661/8192) (1017508149343/5000000000000) (2543780752229/12500000000000) (12238424147849/12500000000000) (783260028863/800000000000) (4141291335917/100000000000000) (4141325129863/100000000000000) (-45858708664083/50000000000000) (-45858674870137/50000000000000) (4981078522221/12500000000000) (39848835708241/100000000000000) h13.1 h13.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(62661/8192) = (62661/4096) by norm_num] at h14
  exact h14

theorem cs35_2 : ((5615108435051/6250000000000) ≤ Real.cos (39535/2048) ∧ Real.cos (39535/2048) ≤ (44920900049593/50000000000000)) ∧ ((43914112986521/100000000000000) ≤ Real.sin (39535/2048) ∧ Real.sin (39535/2048) ≤ (1756571317733/4000000000000)) := by
  have h := trig_dbl (39535/4096) (-48713678789841/50000000000000) (-48713670432541/50000000000000) (-5634234063493/25000000000000) (-11268426449033/50000000000000) (11865108435051/12500000000000) (94920900049593/100000000000000) (5615108435051/6250000000000) (44920900049593/50000000000000) (43914112986521/100000000000000) (1756571317733/4000000000000) cs35_0.1 cs35_0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(39535/4096) = (39535/2048) by norm_num] at h
  exact h

theorem cs35_3 : ((-22824901621311/25000000000000) ≤ Real.cos (91797/4096) ∧ Real.cos (91797/4096) ≤ (-1426554925957/1562500000000)) ∧ ((-4079707392649/10000000000000) ≤ Real.sin (91797/4096) ∧ Real.sin (91797/4096) ≤ (-40796801266657/100000000000000)) := by
  have h0 := trig_base (91797/134217728) (99999976611237/100000000000000) (99999976611241/100000000000000) (17098522343/25000000000000) (109430543/160000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (91797/134217728) (99999976611237/100000000000000) (99999976611241/100000000000000) (17098522343/25000000000000) (109430543/160000000000) (99999953222479/100000000000000) (12499994152811/12500000000000) (49999953222479/50000000000000) (6249994152811/6250000000000) (547152587/400000000000) (136788146757/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(91797/134217728) = (91797/67108864) by norm_num] at h1
  have h2 := trig_dbl (91797/67108864) (49999953222479/50000000000000) (6249994152811/6250000000000) (547152587/400000000000) (136788146757/100000000000000) (99999812890003/100000000000000) (2499995322251/2500000000000) (49999812890003/50000000000000) (1249995322251/1250000000000) (54715207511/20000000000000) (27357603757/10000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(91797/67108864) = (91797/33554432) by norm_num] at h2
  have h3 := trig_dbl (91797/33554432) (49999812890003/50000000000000) (1249995322251/1250000000000) (54715207511/20000000000000) (27357603757/10000000000000) (24999812890353/25000000000000) (99999251561561/100000000000000) (12499812890353/12500000000000) (49999251561561/50000000000000) (547150027557/100000000000000) (136787506897/25000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(91797/33554432) = (91797/16777216) by norm_num] at h3
  have h4 := trig_dbl (91797/16777216) (12499812890353/12500000000000) (49999251561561/50000000000000) (547150027557/100000000000000) (136787506897/25000000000000) (49998503134027/50000000000000) (99997006268651/100000000000000) (24998503134027/25000000000000) (49997006268651/50000000000000) (547141837393/50000000000000) (273570918713/25000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(91797/16777216) = (91797/8388608) by norm_num] at h4
  have h5 := trig_dbl (91797/8388608) (24998503134027/25000000000000) (49997006268651/50000000000000) (547141837393/50000000000000) (273570918713/25000000000000) (99988025430713/100000000000000) (49994012716551/50000000000000) (49988025430713/50000000000000) (24994012716551/25000000000000) (547109077473/25000000000000) (2188436310051/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(91797/8388608) = (91797/4194304) by norm_num] at h5
  have h6 := trig_dbl (91797/4194304) (49988025430713/50000000000000) (24994012716551/25000000000000) (547109077473/25000000000000) (2188436310051/100000000000000) (3123503358077/3125000000000) (99952107468019/100000000000000) (1561003358077/1562500000000) (49952107468019/50000000000000) (875164879299/20000000000000) (4375824397023/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(91797/4194304) = (91797/2097152) by norm_num] at h6
  have h7 := trig_dbl (91797/2097152) (1561003358077/1562500000000) (49952107468019/50000000000000) (875164879299/20000000000000) (4375824397023/100000000000000) (99808521581677/100000000000000) (99808521619861/100000000000000) (49808521581677/50000000000000) (49808521619861/50000000000000) (8743266018923/100000000000000) (8743266021651/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(91797/2097152) = (91797/1048576) by norm_num] at h7
  have h8 := trig_dbl (91797/1048576) (49808521581677/50000000000000) (49808521619861/50000000000000) (8743266018923/100000000000000) (8743266021651/100000000000000) (19847110577219/20000000000000) (99235553038247/100000000000000) (9847110577219/10000000000000) (49235553038247/50000000000000) (8709783083957/50000000000000) (1088722886669/6250000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(91797/1048576) = (91797/524288) by norm_num] at h8
  have h9 := trig_dbl (91797/524288) (9847110577219/10000000000000) (49235553038247/50000000000000) (8709783083957/50000000000000) (1088722886669/6250000000000) (48482793359989/50000000000000) (48482793659641/50000000000000) (23482793359989/25000000000000) (23482793659641/25000000000000) (17153239426263/50000000000000) (34306478995549/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(91797/524288) = (91797/262144) by norm_num] at h9
  have h10 := trig_dbl (91797/262144) (23482793359989/25000000000000) (23482793659641/25000000000000) (17153239426263/50000000000000) (34306478995549/100000000000000) (8823065343807/10000000000000) (17646131137961/20000000000000) (3823065343807/5000000000000) (7646131137961/10000000000000) (8056119538027/12500000000000) (64448957395303/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(91797/262144) = (91797/131072) by norm_num] at h10
  have h11 := trig_dbl (91797/131072) (3823065343807/5000000000000) (7646131137961/10000000000000) (8056119538027/12500000000000) (64448957395303/100000000000000) (7307914311509/12500000000000) (58463321378897/100000000000000) (1057914311509/6250000000000) (8463321378897/50000000000000) (98557028516471/100000000000000) (9855703598987/10000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(91797/131072) = (91797/65536) by norm_num] at h11
  have h12 := trig_dbl (91797/65536) (1057914311509/6250000000000) (8463321378897/50000000000000) (98557028516471/100000000000000) (9855703598987/10000000000000) (716276921917/25000000000000) (5730224701/200000000000) (-11783723078083/12500000000000) (-94269775299/100000000000) (834119127739/2500000000000) (4170599348669/12500000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(91797/65536) = (91797/32768) by norm_num] at h12
  have h13 := trig_dbl (91797/32768) (-11783723078083/12500000000000) (-94269775299/100000000000) (834119127739/2500000000000) (4170599348669/12500000000000) (88867905349239/100000000000000) (44433961465903/50000000000000) (38867905349239/50000000000000) (19433961465903/25000000000000) (-62905840376767/100000000000000) (-31452889097821/50000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(91797/32768) = (91797/16384) by norm_num] at h13
  have h14 := trig_dbl (91797/16384) (38867905349239/50000000000000) (19433961465903/25000000000000) (-62905840376767/100000000000000) (-31452889097821/50000000000000) (7553570331187/12500000000000) (60428617321313/100000000000000) (1303570331187/6250000000000) (10428617321313/50000000000000) (-97800774228987/100000000000000) (-97800633313137/100000000000000) h13.1 h13.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(91797/16384) = (91797/8192) by norm_num] at h14
  have h15 := trig_dbl (91797/8192) (1303570331187/6250000000000) (10428617321313/50000000000000) (-97800774228987/100000000000000) (-97800633313137/100000000000000) (2175098378689/50000000000000) (135945074043/3125000000000) (-22824901621311/25000000000000) (-1426554925957/1562500000000) (-4079707392649/10000000000000) (-40796801266657/100000000000000) h14.1 h14.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(91797/8192) = (91797/4096) by norm_num] at h15
  exact h15

theorem cs35_4 : ((24584615053141/25000000000000) ≤ Real.cos (25549/1024) ∧ Real.cos (25549/1024) ≤ (12292313061113/12500000000000)) ∧ ((-18153439214213/100000000000000) ≤ Real.sin (25549/1024) ∧ Real.sin (25549/1024) ≤ (-18153192273737/100000000000000)) := by
  have h0 := trig_base (25549/33554432) (24999992753003/25000000000000) (99999971012017/100000000000000) (76141946109/100000000000000) (76141946113/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (25549/33554432) (24999992753003/25000000000000) (99999971012017/100000000000000) (76141946109/100000000000000) (76141946113/100000000000000) (3124998188251/3125000000000) (99999942024043/100000000000000) (1562498188251/1562500000000) (49999942024043/50000000000000) (152283848073/100000000000000) (76141924041/50000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(25549/33554432) = (25549/16777216) by norm_num] at h1
  have h2 := trig_dbl (25549/16777216) (1562498188251/1562500000000) (49999942024043/50000000000000) (152283848073/100000000000000) (76141924041/50000000000000) (49999884048131/50000000000000) (99999768096307/100000000000000) (24999884048131/25000000000000) (49999768096307/50000000000000) (304567342993/100000000000000) (76141835753/25000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(25549/16777216) = (25549/8388608) by norm_num] at h2
  have h3 := trig_dbl (25549/8388608) (24999884048131/25000000000000) (49999768096307/50000000000000) (304567342993/100000000000000) (76141835753/25000000000000) (99999072387199/100000000000000) (4999953619369/5000000000000) (49999072387199/50000000000000) (2499953619369/2500000000000) (609131860773/100000000000000) (609131860813/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(25549/8388608) = (25549/4194304) by norm_num] at h3
  have h4 := trig_dbl (25549/4194304) (49999072387199/50000000000000) (2499953619369/2500000000000) (609131860773/100000000000000) (609131860813/100000000000000) (49998144791607/50000000000000) (99996289583939/100000000000000) (24998144791607/25000000000000) (49996289583939/50000000000000) (243648224001/20000000000000) (121824112009/10000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(25549/4194304) = (25549/2097152) by norm_num] at h4
  have h5 := trig_dbl (25549/2097152) (24998144791607/25000000000000) (49996289583939/50000000000000) (243648224001/20000000000000) (121824112009/10000000000000) (99985158883543/100000000000000) (24996289721611/25000000000000) (49985158883543/50000000000000) (12496289721611/12500000000000) (2436301432717/100000000000000) (609075358231/25000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(25549/2097152) = (25549/1048576) by norm_num] at h5
  have h6 := trig_dbl (25549/1048576) (49985158883543/50000000000000) (12496289721611/12500000000000) (2436301432717/100000000000000) (609075358231/25000000000000) (99940644344521/100000000000000) (99940644356123/100000000000000) (49940644344521/50000000000000) (49940644356123/50000000000000) (2435578284051/50000000000000) (6088945711/125000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(25549/1048576) = (25549/524288) by norm_num] at h6
  have h7 := trig_dbl (25549/524288) (49940644344521/50000000000000) (49940644356123/50000000000000) (2435578284051/50000000000000) (6088945711/125000000000) (99762718301837/100000000000000) (99762718348191/100000000000000) (49762718301837/50000000000000) (49762718348191/50000000000000) (4865373954281/50000000000000) (4865373956109/50000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(25549/524288) = (25549/262144) by norm_num] at h7
  have h8 := trig_dbl (25549/262144) (49762718301837/50000000000000) (49762718348191/50000000000000) (4865373954281/50000000000000) (4865373956109/50000000000000) (99053125311519/100000000000000) (12381640687007/12500000000000) (49053125311519/50000000000000) (6131640687007/6250000000000) (9684569340799/50000000000000) (19369138706919/100000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(25549/262144) = (25549/131072) by norm_num] at h8
  have h9 := trig_dbl (25549/131072) (49053125311519/50000000000000) (6131640687007/6250000000000) (9684569340799/50000000000000) (19369138706919/100000000000000) (96248364113103/100000000000000) (96248364837273/100000000000000) (46248364113103/50000000000000) (46248364837273/50000000000000) (4750583934623/12500000000000) (38004671669641/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(25549/131072) = (25549/65536) by norm_num] at h9
  have h10 := trig_dbl (25549/65536) (46248364113103/50000000000000) (46248364837273/50000000000000) (4750583934623/12500000000000) (38004671669641/100000000000000) (42778223662763/50000000000000) (85556450004861/100000000000000) (17778223662763/25000000000000) (35556450004861/50000000000000) (2197067355583/3125000000000) (35153078417967/50000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(25549/65536) = (25549/32768) by norm_num] at h10
  have h11 := trig_dbl (25549/32768) (17778223662763/25000000000000) (35556450004861/50000000000000) (2197067355583/3125000000000) (35153078417967/50000000000000) (12642609464129/25000000000000) (6321305684741/12500000000000) (142609464129/12500000000000) (71305684741/6250000000000) (99993484415257/100000000000000) (99993494022833/100000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(25549/32768) = (25549/16384) by norm_num] at h11
  have h12 := trig_dbl (25549/16384) (142609464129/12500000000000) (71305684741/6250000000000) (99993484415257/100000000000000) (99993494022833/100000000000000) (520638957/4000000000000) (3254080433/25000000000000) (-1999479361043/2000000000000) (-12496745919567/12500000000000) (285200344577/12500000000000) (1140816729751/50000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(25549/16384) = (25549/8192) by norm_num] at h12
  have h13 := trig_dbl (25549/8192) (-1999479361043/2000000000000) (-12496745919567/12500000000000) (285200344577/12500000000000) (1140816729751/50000000000000) (99947941490057/100000000000000) (24986985720231/25000000000000) (49947941490057/50000000000000) (12486985720231/12500000000000) (-228103950587/5000000000000) (-456201759021/10000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(25549/8192) = (25549/4096) by norm_num] at h13
  have h14 := trig_dbl (25549/4096) (49947941490057/50000000000000) (12486985720231/12500000000000) (-228103950587/5000000000000) (-456201759021/10000000000000) (49895937181883/50000000000000) (49895939960721/50000000000000) (24895937181883/25000000000000) (24895939960721/25000000000000) (-9114658475867/100000000000000) (-569658469181/6250000000000) h13.1 h13.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(25549/4096) = (25549/2048) by norm_num] at h14
  have h15 := trig_dbl (25549/2048) (24895937181883/25000000000000) (24895939960721/25000000000000) (-9114658475867/100000000000000) (-569658469181/6250000000000) (49584615053141/50000000000000) (24792313061113/25000000000000) (24584615053141/25000000000000) (12292313061113/12500000000000) (-18153439214213/100000000000000) (-18153192273737/100000000000000) h14.1 h14.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(25549/2048) = (25549/1024) by norm_num] at h15
  exact h15

theorem cs35_5 : ((-24202892925687/25000000000000) ≤ Real.cos (39641/4096) ∧ Real.cos (39641/4096) ≤ (-2420288829339/2500000000000)) ∧ ((-6262604691829/25000000000000) ≤ Real.sin (39641/4096) ∧ Real.sin (39641/4096) ≤ (-2505033472323/10000000000000)) := by
  have h0 := trig_base (39641/67108864) (390624931851/390625000000) (49999991276929/50000000000000) (14767422413/25000000000000) (11813937931/20000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (39641/67108864) (390624931851/390625000000) (49999991276929/50000000000000) (14767422413/25000000000000) (11813937931/20000000000000) (19999993021543/20000000000000) (2499999127693/2500000000000) (9999993021543/10000000000000) (1249999127693/1250000000000) (118139358693/100000000000000) (1181393587/1000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(39641/67108864) = (39641/33554432) by norm_num] at h1
  have h2 := trig_dbl (39641/33554432) (9999993021543/10000000000000) (1249999127693/1250000000000) (118139358693/100000000000000) (1181393587/1000000000000) (24999965107727/25000000000000) (99999860430929/100000000000000) (12499965107727/12500000000000) (49999860430929/50000000000000) (236278552499/100000000000000) (118139276257/50000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(39641/33554432) = (39641/16777216) by norm_num] at h2
  have h3 := trig_dbl (39641/16777216) (12499965107727/12500000000000) (49999860430929/50000000000000) (236278552499/100000000000000) (118139276257/50000000000000) (99999441724411/100000000000000) (6249965107781/6250000000000) (49999441724411/50000000000000) (3124965107781/3125000000000) (47255578591/10000000000000) (472555785941/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(39641/16777216) = (39641/8388608) by norm_num] at h3
  have h4 := trig_dbl (39641/8388608) (49999441724411/50000000000000) (3124965107781/3125000000000) (47255578591/10000000000000) (472555785941/100000000000000) (9999776691011/10000000000000) (99997766910451/100000000000000) (4999776691011/5000000000000) (49997766910451/50000000000000) (189020203833/20000000000000) (94510101923/10000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(39641/8388608) = (39641/4194304) by norm_num] at h4
  have h5 := trig_dbl (39641/4194304) (4999776691011/5000000000000) (49997766910451/50000000000000) (189020203833/20000000000000) (94510101923/10000000000000) (99991067839907/100000000000000) (12498883480159/12500000000000) (49991067839907/50000000000000) (6248883480159/6250000000000) (472529404627/25000000000000) (472529404663/25000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(39641/4194304) = (39641/2097152) by norm_num] at h5
  have h6 := trig_dbl (39641/2097152) (49991067839907/50000000000000) (6248883480159/6250000000000) (472529404627/25000000000000) (472529404663/25000000000000) (99964274550967/100000000000000) (99964274556427/100000000000000) (49964274550967/50000000000000) (49964274556427/50000000000000) (3779559923689/100000000000000) (3779559924081/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(39641/2097152) = (39641/1048576) by norm_num] at h6
  have h7 := trig_dbl (39641/1048576) (49964274550967/50000000000000) (49964274556427/50000000000000) (3779559923689/100000000000000) (3779559924081/100000000000000) (6241071828511/6250000000000) (99857149278001/100000000000000) (3116071828511/3125000000000) (49857149278001/50000000000000) (7553718788361/100000000000000) (7553718789971/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(39641/1048576) = (39641/524288) by norm_num] at h7
  have h8 := trig_dbl (39641/524288) (3116071828511/3125000000000) (49857149278001/50000000000000) (7553718788361/100000000000000) (7553718789971/100000000000000) (12428676659763/12500000000000) (24857353341289/25000000000000) (6178676659763/6250000000000) (12357353341289/12500000000000) (15064275402819/100000000000000) (7532137706313/50000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(39641/524288) = (39641/262144) by norm_num] at h8
  have h9 := trig_dbl (39641/262144) (6178676659763/6250000000000) (12357353341289/12500000000000) (15064275402819/100000000000000) (7532137706313/50000000000000) (381760452659/390625000000) (97730676224939/100000000000000) (186447952659/195312500000) (47730676224939/50000000000000) (7446182946211/25000000000000) (2978473185669/10000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(39641/262144) = (39641/131072) by norm_num] at h9
  have h10 := trig_dbl (39641/131072) (186447952659/195312500000) (47730676224939/50000000000000) (7446182946211/25000000000000) (2978473185669/10000000000000) (711942943759/781250000000) (91128698115599/100000000000000) (321317943759/390625000000) (41128698115599/50000000000000) (56865815160643/100000000000000) (14216453926983/25000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(39641/131072) = (39641/65536) by norm_num] at h10
  have h11 := trig_dbl (39641/65536) (321317943759/390625000000) (41128698115599/50000000000000) (56865815160643/100000000000000) (14216453926983/25000000000000) (67662788022443/100000000000000) (16915698086841/25000000000000) (17662788022443/50000000000000) (4415698086841/12500000000000) (93552674803697/100000000000000) (93552678693953/100000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(39641/65536) = (39641/32768) by norm_num] at h11
  have h12 := trig_dbl (39641/32768) (17662788022443/50000000000000) (4415698086841/12500000000000) (93552674803697/100000000000000) (93552678693953/100000000000000) (1247896322903/10000000000000) (2495793868049/20000000000000) (-3752103677097/5000000000000) (-7504206131951/10000000000000) (66096042559609/100000000000000) (66096061492439/100000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(39641/32768) = (39641/16384) by norm_num] at h12
  have h13 := trig_dbl (39641/16384) (-3752103677097/5000000000000) (-7504206131951/10000000000000) (66096042559609/100000000000000) (66096061492439/100000000000000) (5631310967081/10000000000000) (2815656400737/5000000000000) (631310967081/5000000000000) (315656400737/2500000000000) (-24799927536741/25000000000000) (-49599832787351/50000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(39641/16384) = (39641/8192) by norm_num] at h13
  have h14 := trig_dbl (39641/8192) (631310967081/5000000000000) (315656400737/2500000000000) (-24799927536741/25000000000000) (-49599832787351/50000000000000) (797107074313/50000000000000) (79711170661/5000000000000) (-24202892925687/25000000000000) (-2420288829339/2500000000000) (-6262604691829/25000000000000) (-2505033472323/10000000000000) h13.1 h13.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(39641/8192) = (39641/4096) by norm_num] at h14
  exact h14

theorem cs35_6 : ((-11660379398207/12500000000000) ≤ Real.cos (31415/2048) ∧ Real.cos (31415/2048) ≤ (-11660371778009/12500000000000)) ∧ ((36031564023483/100000000000000) ≤ Real.sin (31415/2048) ∧ Real.sin (31415/2048) ≤ (36031768019009/100000000000000)) := by
  have h0 := trig_base (31415/33554432) (99999956172733/100000000000000) (49999978086371/50000000000000) (93623982099/100000000000000) (23405995527/25000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (31415/33554432) (99999956172733/100000000000000) (49999978086371/50000000000000) (93623982099/100000000000000) (23405995527/25000000000000) (19999982469097/20000000000000) (3124997260797/3125000000000) (9999982469097/10000000000000) (1562497260797/1562500000000) (46811970533/25000000000000) (187247882151/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(31415/33554432) = (31415/16777216) by norm_num] at h1
  have h2 := trig_dbl (31415/16777216) (9999982469097/10000000000000) (1562497260797/1562500000000) (46811970533/25000000000000) (187247882151/100000000000000) (99999649382247/100000000000000) (24999912345581/25000000000000) (49999649382247/50000000000000) (12499912345581/12500000000000) (374495107739/100000000000000) (187247553889/50000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(31415/16777216) = (31415/8388608) by norm_num] at h2
  have h3 := trig_dbl (31415/8388608) (49999649382247/50000000000000) (12499912345581/12500000000000) (374495107739/100000000000000) (187247553889/50000000000000) (19999719506781/20000000000000) (49999298767107/50000000000000) (9999719506781/10000000000000) (24999298767107/25000000000000) (187246240823/25000000000000) (187246240843/25000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(31415/8388608) = (31415/4194304) by norm_num] at h3
  have h4 := trig_dbl (31415/4194304) (9999719506781/10000000000000) (24999298767107/25000000000000) (187246240823/25000000000000) (187246240843/25000000000000) (12499298776787/12500000000000) (99994390215533/100000000000000) (6249298776787/6250000000000) (49994390215533/50000000000000) (1497927909543/100000000000000) (1497927909713/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(31415/4194304) = (31415/2097152) by norm_num] at h4
  have h5 := trig_dbl (31415/2097152) (6249298776787/6250000000000) (49994390215533/50000000000000) (1497927909543/100000000000000) (1497927909713/100000000000000) (99977562115971/100000000000000) (2499439053023/2500000000000) (49977562115971/50000000000000) (1249439053023/1250000000000) (2995519696903/100000000000000) (1497759848659/50000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(31415/2097152) = (31415/1048576) by norm_num] at h5
  have h6 := trig_dbl (31415/1048576) (49977562115971/50000000000000) (1249439053023/1250000000000) (2995519696903/100000000000000) (1497759848659/50000000000000) (99910268602229/100000000000000) (99910268622017/100000000000000) (49910268602229/50000000000000) (49910268622017/50000000000000) (5988350868863/100000000000000) (2994175435143/50000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(31415/1048576) = (31415/524288) by norm_num] at h6
  have h7 := trig_dbl (31415/524288) (49910268602229/50000000000000) (49910268622017/50000000000000) (5988350868863/100000000000000) (2994175435143/50000000000000) (19928279295573/20000000000000) (24910349139219/25000000000000) (9928279295573/10000000000000) (12410349139219/12500000000000) (11955208013973/100000000000000) (2391041604311/20000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(31415/524288) = (31415/262144) by norm_num] at h7
  have h8 := trig_dbl (31415/262144) (9928279295573/10000000000000) (12410349139219/12500000000000) (11955208013973/100000000000000) (2391041604311/20000000000000) (98570729770903/100000000000000) (98570730084681/100000000000000) (48570729770903/50000000000000) (48570730084681/50000000000000) (23738928839879/100000000000000) (23738928892719/100000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(31415/262144) = (31415/131072) by norm_num] at h8
  have h9 := trig_dbl (31415/131072) (48570729770903/50000000000000) (48570730084681/50000000000000) (23738928839879/100000000000000) (23738928892719/100000000000000) (94364631619123/100000000000000) (47182316419179/50000000000000) (44364631619123/50000000000000) (22182316419179/25000000000000) (23060341954649/50000000000000) (11530171077477/25000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(31415/131072) = (31415/65536) by norm_num] at h9
  have h10 := trig_dbl (31415/65536) (44364631619123/50000000000000) (22182316419179/25000000000000) (23060341954649/50000000000000) (11530171077477/25000000000000) (78728821548019/100000000000000) (78728825875293/100000000000000) (28728821548019/50000000000000) (28728825875293/50000000000000) (1023063575829/1250000000000) (20461272256629/25000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(31415/65536) = (31415/32768) by norm_num] at h10
  have h11 := trig_dbl (31415/32768) (28728821548019/50000000000000) (28728825875293/50000000000000) (1023063575829/1250000000000) (20461272256629/25000000000000) (8253451875379/25000000000000) (33013817446917/100000000000000) (-4246548124621/12500000000000) (-16986182553083/50000000000000) (47026257443631/50000000000000) (47026266227813/50000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(31415/32768) = (31415/16384) by norm_num] at h11
  have h12 := trig_dbl (31415/16384) (-4246548124621/12500000000000) (-16986182553083/50000000000000) (47026257443631/50000000000000) (47026266227813/50000000000000) (5770607954533/50000000000000) (11541229423823/100000000000000) (-19229392045467/25000000000000) (-38458770576177/50000000000000) (-3993986053153/6250000000000) (-63903727498063/100000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(31415/16384) = (31415/8192) by norm_num] at h12
  have h13 := trig_dbl (31415/8192) (-19229392045467/25000000000000) (-38458770576177/50000000000000) (-3993986053153/6250000000000) (-63903727498063/100000000000000) (1479077034231/2500000000000) (14790780737531/25000000000000) (229077034231/1250000000000) (2290780737531/12500000000000) (98306351792421/100000000000000) (19661292451893/20000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(31415/8192) = (31415/4096) by norm_num] at h13
  have h14 := trig_dbl (31415/4096) (229077034231/1250000000000) (2290780737531/12500000000000) (98306351792421/100000000000000) (19661292451893/20000000000000) (839620601793/25000000000000) (839628221991/25000000000000) (-11660379398207/12500000000000) (-11660371778009/12500000000000) (36031564023483/100000000000000) (36031768019009/100000000000000) h13.1 h13.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(31415/4096) = (31415/2048) by norm_num] at h14
  exact h14

theorem cs35_7 : ((4372476827877/5000000000000) ≤ Real.cos (39641/2048) ∧ Real.cos (39641/2048) ≤ (10931201038891/12500000000000)) ∧ ((48503236241469/100000000000000) ≤ Real.sin (39641/2048) ∧ Real.sin (39641/2048) ≤ (24251704126759/50000000000000)) := by
  have h := trig_dbl (39641/4096) (-24202892925687/25000000000000) (-2420288829339/2500000000000) (-6262604691829/25000000000000) (-2505033472323/10000000000000) (9372476827877/10000000000000) (23431201038891/25000000000000) (4372476827877/5000000000000) (10931201038891/12500000000000) (48503236241469/100000000000000) (24251704126759/50000000000000) cs35_5.1 cs35_5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(39641/4096) = (39641/2048) by norm_num] at h
  exact h

theorem cs35_8 : ((-1108437171663/1250000000000) ≤ Real.cos (23011/1024) ∧ Real.cos (23011/1024) ≤ (-44337446365681/50000000000000)) ∧ ((-23112584178189/50000000000000) ≤ Real.sin (23011/1024) ∧ Real.sin (23011/1024) ≤ (-46224950743201/100000000000000)) := by
  have h0 := trig_base (23011/33554432) (99999976485203/100000000000000) (49999988242603/50000000000000) (68578118669/100000000000000) (68578118673/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (23011/33554432) (99999976485203/100000000000000) (49999988242603/50000000000000) (68578118669/100000000000000) (68578118673/100000000000000) (99999952970411/100000000000000) (49999976485209/50000000000000) (49999952970411/50000000000000) (24999976485209/25000000000000) (27431241017/20000000000000) (68578102547/50000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(23011/33554432) = (23011/16777216) by norm_num] at h1
  have h2 := trig_dbl (23011/16777216) (49999952970411/50000000000000) (24999976485209/25000000000000) (27431241017/20000000000000) (68578102547/50000000000000) (24999952970433/25000000000000) (99999811881761/100000000000000) (12499952970433/12500000000000) (49999811881761/50000000000000) (137156076077/50000000000000) (274312152173/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(23011/16777216) = (23011/8388608) by norm_num] at h2
  have h3 := trig_dbl (23011/8388608) (12499952970433/12500000000000) (49999811881761/50000000000000) (137156076077/50000000000000) (274312152173/100000000000000) (99999247528343/100000000000000) (4999962376423/5000000000000) (49999247528343/50000000000000) (2499962376423/2500000000000) (274311120091/50000000000000) (274311120111/50000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(23011/8388608) = (23011/4194304) by norm_num] at h3
  have h4 := trig_dbl (23011/4194304) (49999247528343/50000000000000) (2499962376423/2500000000000) (274311120091/50000000000000) (274311120111/50000000000000) (4999849506801/5000000000000) (99996990136489/100000000000000) (2499849506801/2500000000000) (49996990136489/50000000000000) (34288373983/3125000000000) (54861398377/5000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(23011/4194304) = (23011/2097152) by norm_num] at h4
  have h5 := trig_dbl (23011/2097152) (2499849506801/2500000000000) (49996990136489/50000000000000) (34288373983/3125000000000) (54861398377/5000000000000) (99987960906451/100000000000000) (12498495113541/12500000000000) (49987960906451/50000000000000) (6248495113541/6250000000000) (1097161917317/50000000000000) (274290479353/12500000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(23011/2097152) = (23011/1048576) by norm_num] at h5
  have h6 := trig_dbl (23011/1048576) (49987960906451/50000000000000) (6248495113541/6250000000000) (1097161917317/50000000000000) (274290479353/12500000000000) (49975924711697/50000000000000) (49975924715451/50000000000000) (24975924711697/25000000000000) (24975924715451/25000000000000) (4387590962471/100000000000000) (548448870377/12500000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(23011/1048576) = (23011/524288) by norm_num] at h6
  have h7 := trig_dbl (23011/524288) (24975924711697/25000000000000) (24975924715451/25000000000000) (4387590962471/100000000000000) (548448870377/12500000000000) (99807490432697/100000000000000) (99807490462701/100000000000000) (49807490432697/50000000000000) (49807490462701/50000000000000) (8766731323551/100000000000000) (8766731325959/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(23011/524288) = (23011/262144) by norm_num] at h7
  have h8 := trig_dbl (23011/262144) (49807490432697/50000000000000) (49807490462701/50000000000000) (8766731323551/100000000000000) (8766731325959/100000000000000) (775245657251/781250000000) (99231444247683/100000000000000) (384620657251/390625000000) (49231444247683/50000000000000) (17465955460951/100000000000000) (17465955476271/100000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(23011/262144) = (23011/131072) by norm_num] at h8
  have h9 := trig_dbl (23011/131072) (384620657251/390625000000) (49231444247683/50000000000000) (17465955460951/100000000000000) (17465955476271/100000000000000) (96949403637639/100000000000000) (96949404108509/100000000000000) (46949403637639/50000000000000) (46949404108509/50000000000000) (34394968416807/100000000000000) (17197484265251/50000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(23011/131072) = (23011/65536) by norm_num] at h9
  have h10 := trig_dbl (23011/65536) (46949403637639/50000000000000) (46949404108509/50000000000000) (34394968416807/100000000000000) (17197484265251/50000000000000) (44084930038599/50000000000000) (22042465461441/25000000000000) (19084930038599/25000000000000) (9542465461441/12500000000000) (3229646510609/5000000000000) (807411638419/1250000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(23011/65536) = (23011/32768) by norm_num] at h10
  have h11 := trig_dbl (23011/32768) (19084930038599/25000000000000) (9542465461441/12500000000000) (3229646510609/5000000000000) (807411638419/1250000000000) (29138764366257/50000000000000) (58277534132989/100000000000000) (4138764366257/25000000000000) (8277534132989/50000000000000) (19724024865401/20000000000000) (98620130211569/100000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(23011/32768) = (23011/16384) by norm_num] at h11
  have h12 := trig_dbl (23011/16384) (4138764366257/25000000000000) (8277534132989/50000000000000) (19724024865401/20000000000000) (98620130211569/100000000000000) (2740699276703/100000000000000) (171293928307/6250000000000) (-47259300723297/50000000000000) (-2953706071693/3125000000000) (6530647301767/20000000000000) (8163314940261/25000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(23011/16384) = (23011/8192) by norm_num] at h12
  have h13 := trig_dbl (23011/8192) (-47259300723297/50000000000000) (-2953706071693/3125000000000) (6530647301767/20000000000000) (8163314940261/25000000000000) (8933764667347/10000000000000) (89337660194201/100000000000000) (3933764667347/5000000000000) (39337660194201/50000000000000) (-2469072356229/4000000000000) (-61726760279407/100000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(23011/8192) = (23011/4096) by norm_num] at h13
  have h14 := trig_dbl (23011/4096) (3933764667347/5000000000000) (39337660194201/50000000000000) (-2469072356229/4000000000000) (-61726760279407/100000000000000) (6189801783227/10000000000000) (30949030191089/50000000000000) (1189801783227/5000000000000) (5949030191089/25000000000000) (-12140941168029/12500000000000) (-97127419446771/100000000000000) h13.1 h13.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(23011/4096) = (23011/2048) by norm_num] at h14
  have h15 := trig_dbl (23011/2048) (1189801783227/5000000000000) (5949030191089/25000000000000) (-12140941168029/12500000000000) (-97127419446771/100000000000000) (141562828337/2500000000000) (5662553634319/100000000000000) (-1108437171663/1250000000000) (-44337446365681/50000000000000) (-23112584178189/50000000000000) (-46224950743201/100000000000000) h14.1 h14.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(23011/2048) = (23011/1024) by norm_num] at h15
  exact h15

theorem cs35_9 : ((49667395763619/50000000000000) ≤ Real.cos (102471/4096) ∧ Real.cos (102471/4096) ≤ (9933481952783/10000000000000)) ∧ ((-2303034710149/20000000000000) ≤ Real.sin (102471/4096) ∧ Real.sin (102471/4096) ≤ (-5757464380963/50000000000000)) := by
  have h0 := trig_base (102471/134217728) (49999985427897/50000000000000) (99999970855799/100000000000000) (9543354627/12500000000000) (3817341851/5000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (102471/134217728) (49999985427897/50000000000000) (99999970855799/100000000000000) (9543354627/12500000000000) (3817341851/5000000000000) (24999985427899/25000000000000) (99999941711607/100000000000000) (12499985427899/12500000000000) (49999941711607/50000000000000) (15269362953/10000000000000) (152693629539/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(102471/134217728) = (102471/67108864) by norm_num] at h1
  have h2 := trig_dbl (102471/67108864) (12499985427899/12500000000000) (49999941711607/50000000000000) (15269362953/10000000000000) (152693629539/100000000000000) (99999766846519/100000000000000) (24999941711641/25000000000000) (49999766846519/50000000000000) (12499941711641/12500000000000) (305386903049/100000000000000) (76346725767/25000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(102471/67108864) = (102471/33554432) by norm_num] at h2
  have h3 := trig_dbl (102471/33554432) (49999766846519/50000000000000) (12499941711641/12500000000000) (305386903049/100000000000000) (76346725767/25000000000000) (399996269553/400000000000) (99999067388431/100000000000000) (199996269553/200000000000) (49999067388431/50000000000000) (610770958017/100000000000000) (76346369757/12500000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(102471/33554432) = (102471/16777216) by norm_num] at h3
  have h4 := trig_dbl (102471/16777216) (199996269553/200000000000) (49999067388431/50000000000000) (610770958017/100000000000000) (76346369757/12500000000000) (9999626958779/10000000000000) (19999253917703/20000000000000) (4999626958779/5000000000000) (9999253917703/10000000000000) (1221519131547/100000000000000) (122151913163/10000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(102471/16777216) = (102471/8388608) by norm_num] at h4
  have h5 := trig_dbl (102471/8388608) (4999626958779/5000000000000) (9999253917703/10000000000000) (1221519131547/100000000000000) (122151913163/10000000000000) (99985078907799/100000000000000) (99985078910699/100000000000000) (49985078907799/50000000000000) (49985078910699/50000000000000) (1221427996149/50000000000000) (2442855992501/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(102471/8388608) = (102471/4194304) by norm_num] at h5
  have h6 := trig_dbl (102471/4194304) (49985078907799/50000000000000) (49985078910699/50000000000000) (1221427996149/50000000000000) (2442855992501/100000000000000) (19988064907351/20000000000000) (99940324548353/100000000000000) (9988064907351/10000000000000) (49940324548353/50000000000000) (610531747677/12500000000000) (2442126991053/50000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(102471/4194304) = (102471/2097152) by norm_num] at h6
  have h7 := trig_dbl (102471/2097152) (9988064907351/10000000000000) (49940324548353/50000000000000) (610531747677/12500000000000) (2442126991053/50000000000000) (6235090037091/6250000000000) (49880720319897/50000000000000) (3110090037091/3125000000000) (24880720319897/25000000000000) (4878424579037/50000000000000) (9756849161719/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(102471/2097152) = (102471/1048576) by norm_num] at h7
  have h8 := trig_dbl (102471/1048576) (3110090037091/3125000000000) (24880720319897/25000000000000) (4878424579037/50000000000000) (9756849161719/100000000000000) (49524019398721/50000000000000) (9904803898191/10000000000000) (24524019398721/25000000000000) (4904803898191/5000000000000) (1213787174397/6250000000000) (19420594815693/100000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(102471/1048576) = (102471/524288) by norm_num] at h8
  have h9 := trig_dbl (102471/524288) (24524019398721/25000000000000) (4904803898191/5000000000000) (1213787174397/6250000000000) (19420594815693/100000000000000) (19245680879003/20000000000000) (96228405118839/100000000000000) (9245680879003/10000000000000) (46228405118839/50000000000000) (38101683469863/100000000000000) (238135522893/625000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(102471/524288) = (102471/262144) by norm_num] at h9
  have h10 := trig_dbl (102471/262144) (9245680879003/10000000000000) (46228405118839/50000000000000) (38101683469863/100000000000000) (238135522893/625000000000) (85482614916361/100000000000000) (4274130879663/5000000000000) (35482614916361/50000000000000) (1774130879663/2500000000000) (70455201263027/100000000000000) (70455202723099/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(102471/262144) = (102471/131072) by norm_num] at h10
  have h11 := trig_dbl (102471/131072) (35482614916361/50000000000000) (1774130879663/2500000000000) (70455201263027/100000000000000) (70455202723099/100000000000000) (5036063845211/10000000000000) (50360646050781/100000000000000) (36063845211/5000000000000) (360646050781/50000000000000) (99997391010827/100000000000000) (49998700313587/50000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(102471/131072) = (102471/65536) by norm_num] at h11
  have h12 := trig_dbl (102471/65536) (36063845211/5000000000000) (360646050781/50000000000000) (99997391010827/100000000000000) (49998700313587/50000000000000) (208096149/4000000000000) (2601311479/50000000000000) (-1999791903851/2000000000000) (-24997398688521/25000000000000) (1442516172367/100000000000000) (1442546704983/100000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(102471/65536) = (102471/32768) by norm_num] at h12
  have h13 := trig_dbl (102471/32768) (-1999791903851/2000000000000) (-24997398688521/25000000000000) (1442516172367/100000000000000) (1442546704983/100000000000000) (99979190590859/100000000000000) (99979191467701/100000000000000) (49979190590859/50000000000000) (49979191467701/50000000000000) (-180299576347/6250000000000) (-2884732150023/100000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(102471/32768) = (102471/16384) by norm_num] at h13
  have h14 := trig_dbl (102471/16384) (49979190590859/50000000000000) (49979191467701/50000000000000) (-180299576347/6250000000000) (-2884732150023/100000000000000) (12489597460587/12500000000000) (19983356638121/20000000000000) (6239597460587/6250000000000) (9983356638121/10000000000000) (-5767185310587/100000000000000) (-5767063117183/100000000000000) h13.1 h13.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(102471/16384) = (102471/8192) by norm_num] at h14
  have h15 := trig_dbl (102471/8192) (6239597460587/6250000000000) (9983356638121/10000000000000) (-5767185310587/100000000000000) (-5767063117183/100000000000000) (99667395763619/100000000000000) (19933481952783/20000000000000) (49667395763619/50000000000000) (9933481952783/10000000000000) (-2303034710149/20000000000000) (-5757464380963/50000000000000) h14.1 h14.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(102471/8192) = (102471/4096) by norm_num] at h15
  exact h15

theorem cs35_10 : ((-2409070628413/2500000000000) ≤ Real.cos (1241/128) ∧ Real.cos (1241/128) ≤ (-12045350674959/12500000000000)) ∧ ((-26724709106201/100000000000000) ≤ Real.sin (1241/128) ∧ Real.sin (1241/128) ≤ (-13362312299927/50000000000000)) := by
  have h0 := trig_base (1241/2097152) (19999996498261/20000000000000) (99999982491307/100000000000000) (29587743939/50000000000000) (59175487881/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (1241/2097152) (19999996498261/20000000000000) (99999982491307/100000000000000) (29587743939/50000000000000) (59175487881/100000000000000) (99999964982613/100000000000000) (49999982491309/50000000000000) (49999964982613/50000000000000) (24999982491309/25000000000000) (59175477517/50000000000000) (118350955041/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1241/2097152) = (1241/1048576) by norm_num] at h1
  have h2 := trig_dbl (1241/1048576) (49999964982613/50000000000000) (24999982491309/25000000000000) (59175477517/50000000000000) (118350955041/100000000000000) (99999859930501/100000000000000) (49999929965261/50000000000000) (49999859930501/50000000000000) (24999929965261/25000000000000) (118350872147/50000000000000) (236701744309/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1241/1048576) = (1241/524288) by norm_num] at h2
  have h3 := trig_dbl (1241/524288) (49999859930501/50000000000000) (24999929965261/25000000000000) (118350872147/50000000000000) (236701744309/100000000000000) (24999859930697/25000000000000) (99999439722873/100000000000000) (12499859930697/12500000000000) (49999439722873/50000000000000) (591752703/125000000000) (473402162431/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1241/524288) = (1241/262144) by norm_num] at h3
  have h4 := trig_dbl (1241/262144) (12499859930697/12500000000000) (49999439722873/50000000000000) (591752703/125000000000) (473402162431/100000000000000) (24999439725927/25000000000000) (99997758904049/100000000000000) (12499439725927/12500000000000) (49997758904049/50000000000000) (473396857671/50000000000000) (473396857703/50000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1241/262144) = (1241/131072) by norm_num] at h4
  have h5 := trig_dbl (1241/131072) (12499439725927/12500000000000) (49997758904049/50000000000000) (473396857671/50000000000000) (473396857703/50000000000000) (24997758953933/25000000000000) (99991035817097/100000000000000) (12497758953933/12500000000000) (49991035817097/50000000000000) (59171954889/3125000000000) (189350255659/10000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1241/131072) = (1241/65536) by norm_num] at h5
  have h6 := trig_dbl (1241/65536) (12497758953933/12500000000000) (49991035817097/50000000000000) (59171954889/3125000000000) (189350255659/10000000000000) (99964146477191/100000000000000) (24991036620663/25000000000000) (49964146477191/50000000000000) (12491036620663/12500000000000) (1893163082331/50000000000000) (3786326165051/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1241/65536) = (1241/32768) by norm_num] at h6
  have h7 := trig_dbl (1241/32768) (49964146477191/50000000000000) (12491036620663/12500000000000) (1893163082331/50000000000000) (3786326165051/100000000000000) (99856637327767/100000000000000) (99856637349597/100000000000000) (49856637327767/50000000000000) (49856637349597/50000000000000) (7567222204063/100000000000000) (7567222205669/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1241/32768) = (1241/16384) by norm_num] at h7
  have h8 := trig_dbl (1241/16384) (49856637327767/50000000000000) (49856637349597/50000000000000) (7567222204063/100000000000000) (7567222205669/100000000000000) (99427371425299/100000000000000) (9942737151237/10000000000000) (49427371425299/50000000000000) (4942737151237/5000000000000) (15091050120263/100000000000000) (603642005203/4000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1241/16384) = (1241/8192) by norm_num] at h8
  have h9 := trig_dbl (1241/8192) (49427371425299/50000000000000) (4942737151237/5000000000000) (15091050120263/100000000000000) (603642005203/4000000000000) (48861300920289/50000000000000) (48861301092437/50000000000000) (23861300920289/25000000000000) (23861301092437/25000000000000) (29836437579681/100000000000000) (29836437651641/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1241/8192) = (1241/4096) by norm_num] at h9
  have h10 := trig_dbl (1241/4096) (23861300920289/25000000000000) (23861301092437/25000000000000) (29836437579681/100000000000000) (29836437651641/100000000000000) (91097869057373/100000000000000) (9109787037183/10000000000000) (41097869057373/50000000000000) (4109787037183/5000000000000) (11390979447651/20000000000000) (56954897786523/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1241/4096) = (1241/2048) by norm_num] at h10
  have h11 := trig_dbl (1241/2048) (41097869057373/50000000000000) (4109787037183/5000000000000) (11390979447651/20000000000000) (56954897786523/100000000000000) (67561393642279/100000000000000) (6756139796399/10000000000000) (17561393642279/50000000000000) (1756139796399/5000000000000) (93628996354957/100000000000000) (46814500125427/50000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1241/2048) = (1241/1024) by norm_num] at h11
  have h12 := trig_dbl (1241/1024) (17561393642279/50000000000000) (1756139796399/5000000000000) (93628996354957/100000000000000) (46814500125427/50000000000000) (12336101866363/100000000000000) (6168053968993/50000000000000) (-37663898133637/50000000000000) (-18831946031007/25000000000000) (16442556613209/25000000000000) (65770245375031/100000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1241/1024) = (1241/512) by norm_num] at h12
  have h13 := trig_dbl (1241/512) (-37663898133637/50000000000000) (-18831946031007/25000000000000) (16442556613209/25000000000000) (65770245375031/100000000000000) (56742750610361/100000000000000) (1418569222621/2500000000000) (6742750610361/50000000000000) (168569222621/1250000000000) (-4954327644059/5000000000000) (-99086508400553/100000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1241/512) = (1241/256) by norm_num] at h13
  have h14 := trig_dbl (1241/256) (6742750610361/50000000000000) (168569222621/1250000000000) (-4954327644059/5000000000000) (-99086508400553/100000000000000) (90929371587/5000000000000) (454649325041/25000000000000) (-2409070628413/2500000000000) (-12045350674959/12500000000000) (-26724709106201/100000000000000) (-13362312299927/50000000000000) h13.1 h13.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1241/256) = (1241/128) by norm_num] at h14
  exact h14

theorem cs35_11 : ((-23560362615033/25000000000000) ≤ Real.cos (62943/4096) ∧ Real.cos (62943/4096) ≤ (-47120696988521/50000000000000)) ∧ ((2090293343649/6250000000000) ≤ Real.sin (62943/4096) ∧ Real.sin (62943/4096) ≤ (33444895012177/100000000000000)) := by
  have h0 := trig_base (62943/67108864) (3124998625467/3125000000000) (99999956014953/100000000000000) (46896182573/50000000000000) (18758473031/20000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (62943/67108864) (3124998625467/3125000000000) (99999956014953/100000000000000) (46896182573/50000000000000) (18758473031/20000000000000) (99999912029907/100000000000000) (49999956014963/50000000000000) (49999912029907/50000000000000) (24999956014963/25000000000000) (93792323891/50000000000000) (187584647801/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(62943/67108864) = (62943/33554432) by norm_num] at h1
  have h2 := trig_dbl (62943/33554432) (49999912029907/50000000000000) (24999956014963/25000000000000) (93792323891/50000000000000) (187584647801/100000000000000) (99999648119937/100000000000000) (49999824060007/50000000000000) (49999648119937/50000000000000) (24999824060007/25000000000000) (37516863549/10000000000000) (375168635529/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(62943/33554432) = (62943/16777216) by norm_num] at h2
  have h3 := trig_dbl (62943/16777216) (49999648119937/50000000000000) (24999824060007/25000000000000) (37516863549/10000000000000) (375168635529/100000000000000) (999985924847/1000000000000) (99998592485009/100000000000000) (499985924847/500000000000) (49998592485009/50000000000000) (150066398081/20000000000000) (150066398097/20000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(62943/16777216) = (62943/8388608) by norm_num] at h3
  have h4 := trig_dbl (62943/8388608) (499985924847/500000000000) (49998592485009/50000000000000) (150066398081/20000000000000) (150066398097/20000000000000) (99994370018043/100000000000000) (1249929625241/1250000000000) (49994370018043/50000000000000) (624929625241/625000000000) (1500621736659/100000000000000) (150062173683/10000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(62943/8388608) = (62943/4194304) by norm_num] at h4
  have h5 := trig_dbl (62943/4194304) (49994370018043/50000000000000) (624929625241/625000000000) (1500621736659/100000000000000) (150062173683/10000000000000) (99977481340039/100000000000000) (24994370336247/25000000000000) (49977481340039/50000000000000) (12494370336247/12500000000000) (600181106877/20000000000000) (3000905534803/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(62943/4194304) = (62943/2097152) by norm_num] at h5
  have h6 := trig_dbl (62943/2097152) (49977481340039/50000000000000) (12494370336247/12500000000000) (600181106877/20000000000000) (3000905534803/100000000000000) (99909945643757/100000000000000) (19981989132709/20000000000000) (49909945643757/50000000000000) (9981989132709/10000000000000) (5999108013917/100000000000000) (1499777003837/25000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(62943/2097152) = (62943/1048576) by norm_num] at h6
  have h7 := trig_dbl (62943/1048576) (49909945643757/50000000000000) (9981989132709/10000000000000) (5999108013917/100000000000000) (1499777003837/25000000000000) (99640106966511/100000000000000) (99640107045521/100000000000000) (49640106966511/50000000000000) (49640107045521/50000000000000) (374268943607/3125000000000) (11976606203031/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(62943/1048576) = (62943/524288) by norm_num] at h7
  have h8 := trig_dbl (62943/524288) (49640106966511/50000000000000) (49640107045521/50000000000000) (374268943607/3125000000000) (11976606203031/100000000000000) (49282804392933/50000000000000) (6160350568727/6250000000000) (24282804392933/25000000000000) (3035350568727/3125000000000) (4756160101093/20000000000000) (23780800558421/100000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(62943/524288) = (62943/262144) by norm_num] at h8
  have h9 := trig_dbl (62943/262144) (24282804392933/25000000000000) (3035350568727/3125000000000) (4756160101093/20000000000000) (23780800558421/100000000000000) (94344734269671/100000000000000) (94344735488731/100000000000000) (44344734269671/50000000000000) (44344735488731/50000000000000) (1847886486341/4000000000000) (5774645319983/12500000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(62943/262144) = (62943/131072) by norm_num] at h9
  have h10 := trig_dbl (62943/131072) (44344734269671/50000000000000) (44344735488731/50000000000000) (1847886486341/4000000000000) (5774645319983/12500000000000) (78658218297909/100000000000000) (78658222622621/100000000000000) (28658218297909/50000000000000) (28658222622621/50000000000000) (81944035197307/100000000000000) (20486009540471/25000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(62943/131072) = (62943/65536) by norm_num] at h10
  have h11 := trig_dbl (62943/65536) (28658218297909/50000000000000) (28658222622621/50000000000000) (81944035197307/100000000000000) (20486009540471/25000000000000) (4106467380053/12500000000000) (32851748955509/100000000000000) (-2143532619947/6250000000000) (-17148251044491/50000000000000) (46967400977919/50000000000000) (93934819529593/100000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(62943/65536) = (62943/32768) by norm_num] at h11
  have h12 := trig_dbl (62943/32768) (-2143532619947/6250000000000) (-17148251044491/50000000000000) (46967400977919/50000000000000) (93934819529593/100000000000000) (2352500111079/20000000000000) (11762514157509/100000000000000) (-7647499888921/10000000000000) (-38237485842491/50000000000000) (-32216375969683/50000000000000) (-6443270263013/10000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(62943/32768) = (62943/16384) by norm_num] at h12
  have h13 := trig_dbl (62943/16384) (-7647499888921/10000000000000) (-38237485842491/50000000000000) (-32216375969683/50000000000000) (-6443270263013/10000000000000) (58484212942187/100000000000000) (58484254551047/100000000000000) (8484212942187/50000000000000) (8484254551047/50000000000000) (98549782184521/100000000000000) (24637473164959/25000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(62943/16384) = (62943/8192) by norm_num] at h13
  have h14 := trig_dbl (62943/8192) (8484212942187/50000000000000) (8484254551047/50000000000000) (98549782184521/100000000000000) (24637473164959/25000000000000) (1439637384967/50000000000000) (2879303011479/100000000000000) (-23560362615033/25000000000000) (-47120696988521/50000000000000) (2090293343649/6250000000000) (33444895012177/100000000000000) h13.1 h13.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(62943/8192) = (62943/4096) by norm_num] at h14
  exact h14

theorem cs35_12 : ((857158052899/1000000000000) ≤ Real.cos (1241/64) ∧ Real.cos (1241/64) ≤ (10714485170729/12500000000000)) ∧ ((515051959939/1000000000000) ≤ Real.sin (1241/64) ∧ Real.sin (1241/64) ≤ (10301073881701/20000000000000)) := by
  have h := trig_dbl (1241/128) (-2409070628413/2500000000000) (-12045350674959/12500000000000) (-26724709106201/100000000000000) (-13362312299927/50000000000000) (1857158052899/2000000000000) (23214485170729/25000000000000) (857158052899/1000000000000) (10714485170729/12500000000000) (515051959939/1000000000000) (10301073881701/20000000000000) cs35_10.1 cs35_10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1241/128) = (1241/64) by norm_num] at h
  exact h

theorem cs35_13 : ((-43370721991973/50000000000000) ≤ Real.cos (92209/4096) ∧ Real.cos (92209/4096) ≤ (-43370678478431/50000000000000)) ∧ ((-9951764169243/20000000000000) ≤ Real.sin (92209/4096) ∧ Real.sin (92209/4096) ≤ (-19903440499/40000000000)) := by
  have h0 := trig_base (92209/134217728) (99999976400821/100000000000000) (12499997050103/12500000000000) (3435052661/5000000000000) (8587631653/12500000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (92209/134217728) (99999976400821/100000000000000) (12499997050103/12500000000000) (3435052661/5000000000000) (8587631653/12500000000000) (99999952801647/100000000000000) (49999976400827/50000000000000) (49999952801647/50000000000000) (24999976400827/25000000000000) (68701037007/50000000000000) (137402074023/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(92209/134217728) = (92209/67108864) by norm_num] at h1
  have h2 := trig_dbl (92209/67108864) (49999952801647/50000000000000) (24999976400827/25000000000000) (68701037007/50000000000000) (137402074023/100000000000000) (99999811206677/100000000000000) (49999905603353/50000000000000) (49999811206677/50000000000000) (24999905603353/25000000000000) (274803888621/100000000000000) (107345269/39062500000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(92209/67108864) = (92209/33554432) by norm_num] at h2
  have h3 := trig_dbl (92209/33554432) (49999811206677/50000000000000) (24999905603353/25000000000000) (274803888621/100000000000000) (107345269/39062500000) (99999244828133/100000000000000) (399996979313/400000000000) (49999244828133/50000000000000) (199996979313/200000000000) (137401425499/25000000000000) (109921140407/20000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(92209/33554432) = (92209/16777216) by norm_num] at h3
  have h4 := trig_dbl (92209/16777216) (49999244828133/50000000000000) (199996979313/200000000000) (137401425499/25000000000000) (109921140407/20000000000000) (99996979335343/100000000000000) (24999244833953/25000000000000) (49996979335343/50000000000000) (12499244833953/12500000000000) (1099194802121/100000000000000) (1099194802203/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(92209/16777216) = (92209/8388608) by norm_num] at h4
  have h5 := trig_dbl (92209/8388608) (49996979335343/50000000000000) (12499244833953/12500000000000) (1099194802121/100000000000000) (1099194802203/100000000000000) (24996979426587/25000000000000) (3999516708329/4000000000000) (12496979426587/12500000000000) (1999516708329/2000000000000) (1099128396143/50000000000000) (274782099059/12500000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(92209/8388608) = (92209/4194304) by norm_num] at h5
  have h6 := trig_dbl (92209/4194304) (12496979426587/12500000000000) (1999516708329/2000000000000) (1099128396143/50000000000000) (274782099059/12500000000000) (12493959583083/12500000000000) (99951676672171/100000000000000) (6243959583083/6250000000000) (49951676672171/50000000000000) (549431398151/12500000000000) (2197725592873/50000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(92209/4194304) = (92209/2097152) by norm_num] at h6
  have h7 := trig_dbl (92209/2097152) (6243959583083/6250000000000) (49951676672171/50000000000000) (549431398151/12500000000000) (2197725592873/50000000000000) (19961360012889/20000000000000) (19961360018889/20000000000000) (9961360012889/10000000000000) (9961360018889/10000000000000) (548900390997/6250000000000) (2195601564587/25000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(92209/2097152) = (92209/1048576) by norm_num] at h7
  have h8 := trig_dbl (92209/1048576) (9961360012889/10000000000000) (9961360018889/10000000000000) (548900390997/6250000000000) (2195601564587/25000000000000) (99228693306383/100000000000000) (99228693425921/100000000000000) (49228693306383/50000000000000) (49228693425921/50000000000000) (17496942098997/100000000000000) (1749694211431/10000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(92209/1048576) = (92209/524288) by norm_num] at h8
  have h9 := trig_dbl (92209/524288) (49228693306383/50000000000000) (49228693425921/50000000000000) (17496942098997/100000000000000) (1749694211431/10000000000000) (24234642446539/25000000000000) (96938570256933/100000000000000) (11734642446539/12500000000000) (46938570256933/50000000000000) (17227031927821/50000000000000) (34454063969459/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(92209/524288) = (92209/262144) by norm_num] at h9
  have h10 := trig_dbl (92209/262144) (11734642446539/12500000000000) (46938570256933/50000000000000) (17227031927821/50000000000000) (34454063969459/100000000000000) (88129173342793/100000000000000) (44064587555301/50000000000000) (38129173342793/50000000000000) (19064587555301/25000000000000) (64688979228189/100000000000000) (64688980090693/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(92209/262144) = (92209/131072) by norm_num] at h10
  have h11 := trig_dbl (92209/131072) (38129173342793/50000000000000) (19064587555301/25000000000000) (64688979228189/100000000000000) (64688980090693/100000000000000) (5815335439219/10000000000000) (58153359784599/100000000000000) (815335439219/5000000000000) (8153359784599/50000000000000) (49330746047199/50000000000000) (24665374496043/25000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(92209/131072) = (92209/65536) by norm_num] at h11
  have h12 := trig_dbl (92209/65536) (815335439219/5000000000000) (8153359784599/50000000000000) (49330746047199/50000000000000) (24665374496043/25000000000000) (531817502757/20000000000000) (531818206217/20000000000000) (-9468182497243/10000000000000) (-9468181793783/10000000000000) (6435376879263/20000000000000) (16088453799049/50000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(92209/65536) = (92209/32768) by norm_num] at h12
  have h13 := trig_dbl (92209/32768) (-9468182497243/10000000000000) (-9468181793783/10000000000000) (6435376879263/20000000000000) (16088453799049/50000000000000) (89646466480123/100000000000000) (89646479801099/100000000000000) (39646466480123/50000000000000) (39646479801099/50000000000000) (-7616420833393/12500000000000) (-60931318204369/100000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(92209/32768) = (92209/16384) by norm_num] at h13
  have h14 := trig_dbl (92209/16384) (39646466480123/50000000000000) (39646479801099/50000000000000) (-7616420833393/12500000000000) (-60931318204369/100000000000000) (3143684608719/5000000000000) (62873734424759/100000000000000) (643684608719/2500000000000) (12873734424759/50000000000000) (-24157141978223/25000000000000) (-1509819665487/1562500000000) h13.1 h13.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(92209/16384) = (92209/8192) by norm_num] at h14
  have h15 := trig_dbl (92209/8192) (643684608719/2500000000000) (12873734424759/50000000000000) (-24157141978223/25000000000000) (-1509819665487/1562500000000) (6629278008027/100000000000000) (6629321521569/100000000000000) (-43370721991973/50000000000000) (-43370678478431/50000000000000) (-9951764169243/20000000000000) (-19903440499/40000000000) h14.1 h14.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(92209/8192) = (92209/4096) by norm_num] at h15
  exact h15

theorem cs35_14 : ((4987584446327/5000000000000) ≤ Real.cos (102655/4096) ∧ Real.cos (102655/4096) ≤ (49875853012683/50000000000000)) ∧ ((-3521383407431/50000000000000) ≤ Real.sin (102655/4096) ∧ Real.sin (102655/4096) ≤ (-7042523156219/100000000000000)) := by
  have h0 := trig_base (102655/134217728) (24999992687759/25000000000000) (99999970751041/100000000000000) (76483927659/100000000000000) (76483927663/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (102655/134217728) (24999992687759/25000000000000) (99999970751041/100000000000000) (76483927659/100000000000000) (76483927663/100000000000000) (156249908597/156250000000) (99999941502091/100000000000000) (78124908597/78125000000) (49999941502091/50000000000000) (9560488161/6250000000000) (30593562117/20000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(102655/134217728) = (102655/67108864) by norm_num] at h1
  have h2 := trig_dbl (102655/67108864) (78124908597/78125000000) (49999941502091/50000000000000) (9560488161/6250000000000) (30593562117/20000000000000) (12499970751057/12500000000000) (99999766008501/100000000000000) (6249970751057/6250000000000) (49999766008501/50000000000000) (15296763161/5000000000000) (305935263239/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(102655/67108864) = (102655/33554432) by norm_num] at h2
  have h3 := trig_dbl (102655/33554432) (6249970751057/6250000000000) (49999766008501/50000000000000) (15296763161/5000000000000) (305935263239/100000000000000) (49999532018007/50000000000000) (19999812807239/20000000000000) (24999532018007/25000000000000) (9999812807239/10000000000000) (611867662989/100000000000000) (152966915757/25000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(102655/33554432) = (102655/16777216) by norm_num] at h3
  have h4 := trig_dbl (102655/16777216) (24999532018007/25000000000000) (9999812807239/10000000000000) (611867662989/100000000000000) (152966915757/25000000000000) (99996256179097/100000000000000) (49998128089911/50000000000000) (49996256179097/50000000000000) (24998128089911/25000000000000) (611856209267/50000000000000) (1223712418617/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(102655/16777216) = (102655/8388608) by norm_num] at h4
  have h5 := trig_dbl (102655/8388608) (49996256179097/50000000000000) (24998128089911/25000000000000) (611856209267/50000000000000) (1223712418617/100000000000000) (19997005055407/20000000000000) (1562266019999/1562500000000) (9997005055407/10000000000000) (781016019999/781250000000) (1223620791331/50000000000000) (489448316573/20000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(102655/8388608) = (102655/4194304) by norm_num] at h5
  have h6 := trig_dbl (102655/4194304) (9997005055407/10000000000000) (781016019999/781250000000) (1223620791331/50000000000000) (489448316573/20000000000000) (99940110077833/100000000000000) (49970055044717/50000000000000) (49940110077833/50000000000000) (24970055044717/25000000000000) (2446508647367/50000000000000) (195720691817/4000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(102655/4194304) = (102655/2097152) by norm_num] at h6
  have h7 := trig_dbl (102655/2097152) (49940110077833/50000000000000) (24970055044717/25000000000000) (2446508647367/50000000000000) (195720691817/4000000000000) (99760583783443/100000000000000) (3117518244681/3125000000000) (49760583783443/50000000000000) (1555018244681/1562500000000) (977431289247/10000000000000) (4887156448061/50000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(102655/2097152) = (102655/1048576) by norm_num] at h7
  have h8 := trig_dbl (102655/1048576) (49760583783443/50000000000000) (1555018244681/1562500000000) (977431289247/10000000000000) (4887156448061/50000000000000) (49522313969381/50000000000000) (99044628123271/100000000000000) (24522313969381/25000000000000) (49044628123271/50000000000000) (19455020624453/100000000000000) (4863755162461/25000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(102655/1048576) = (102655/524288) by norm_num] at h8
  have h9 := trig_dbl (102655/524288) (24522313969381/25000000000000) (49044628123271/50000000000000) (19455020624453/100000000000000) (4863755162461/25000000000000) (96215021186063/100000000000000) (48107510954999/50000000000000) (46215021186063/50000000000000) (23107510954999/25000000000000) (38166569922689/100000000000000) (38166570116087/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(102655/524288) = (102655/262144) by norm_num] at h9
  have h10 := trig_dbl (102655/262144) (46215021186063/50000000000000) (23107510954999/25000000000000) (38166569922689/100000000000000) (38166570116087/100000000000000) (8543312732913/10000000000000) (2669785312677/3125000000000) (3543312732913/5000000000000) (1107285312677/1562500000000) (70554753503057/100000000000000) (35277377482889/50000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(102655/262144) = (102655/131072) by norm_num] at h10
  have h11 := trig_dbl (102655/131072) (3543312732913/5000000000000) (1107285312677/1562500000000) (70554753503057/100000000000000) (35277377482889/50000000000000) (50220260492893/100000000000000) (12555067019983/25000000000000) (220260492893/50000000000000) (55067019983/12500000000000) (99999022581967/100000000000000) (12499879026101/12500000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(102655/131072) = (102655/65536) by norm_num] at h11
  have h12 := trig_dbl (102655/65536) (220260492893/50000000000000) (55067019983/12500000000000) (99999022581967/100000000000000) (12499879026101/12500000000000) (1940587389/100000000000000) (970360541/50000000000000) (-49998059412611/50000000000000) (-24999029639459/25000000000000) (220258340027/25000000000000) (220265948197/25000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(102655/65536) = (102655/32768) by norm_num] at h12
  have h13 := trig_dbl (102655/32768) (-49998059412611/50000000000000) (-24999029639459/25000000000000) (220258340027/25000000000000) (220265948197/25000000000000) (99992237266327/100000000000000) (2499805945027/2500000000000) (49992237266327/50000000000000) (1249805945027/1250000000000) (-70482367773/4000000000000) (-352399665323/20000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(102655/32768) = (102655/16384) by norm_num] at h13
  have h14 := trig_dbl (102655/16384) (49992237266327/50000000000000) (1249805945027/1250000000000) (-70482367773/4000000000000) (-352399665323/20000000000000) (99968951475709/100000000000000) (9996895361439/10000000000000) (49968951475709/50000000000000) (4996895361439/5000000000000) (-3523571290491/100000000000000) (-88086238407/2500000000000) h13.1 h13.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(102655/16384) = (102655/8192) by norm_num] at h14
  have h15 := trig_dbl (102655/8192) (49968951475709/50000000000000) (4996895361439/5000000000000) (-3523571290491/100000000000000) (-88086238407/2500000000000) (9987584446327/10000000000000) (99875853012683/100000000000000) (4987584446327/5000000000000) (49875853012683/50000000000000) (-3521383407431/50000000000000) (-7042523156219/100000000000000) h14.1 h14.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(102655/8192) = (102655/4096) by norm_num] at h15
  exact h15

theorem cs35_15 : ((-48293832517797/50000000000000) ≤ Real.cos (39677/4096) ∧ Real.cos (39677/4096) ≤ (-9658764589433/10000000000000)) ∧ ((-3237540984913/12500000000000) ≤ Real.sin (39677/4096) ∧ Real.sin (39677/4096) ≤ (-12950121802959/50000000000000)) := by
  have h0 := trig_base (39677/67108864) (49999991261077/50000000000000) (24999995630539/25000000000000) (59123333823/100000000000000) (2364933353/4000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (39677/67108864) (49999991261077/50000000000000) (24999995630539/25000000000000) (59123333823/100000000000000) (2364933353/4000000000000) (99999965044311/100000000000000) (24999991261079/25000000000000) (49999965044311/50000000000000) (12499991261079/12500000000000) (118246646979/100000000000000) (14780830873/12500000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(39677/67108864) = (39677/33554432) by norm_num] at h1
  have h2 := trig_dbl (39677/33554432) (49999965044311/50000000000000) (12499991261079/12500000000000) (118246646979/100000000000000) (14780830873/12500000000000) (24999965044323/25000000000000) (99999860177313/100000000000000) (12499965044323/12500000000000) (49999860177313/50000000000000) (118246564311/50000000000000) (236493128633/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(39677/33554432) = (39677/16777216) by norm_num] at h2
  have h3 := trig_dbl (39677/16777216) (12499965044323/12500000000000) (49999860177313/50000000000000) (118246564311/50000000000000) (236493128633/100000000000000) (1999988814199/2000000000000) (19999888142007/20000000000000) (999988814199/1000000000000) (9999888142007/10000000000000) (472984934559/100000000000000) (236492467291/50000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(39677/16777216) = (39677/8388608) by norm_num] at h3
  have h4 := trig_dbl (39677/8388608) (999988814199/1000000000000) (9999888142007/10000000000000) (472984934559/100000000000000) (236492467291/50000000000000) (12499720356539/12500000000000) (99997762852653/100000000000000) (6249720356539/6250000000000) (49997762852653/50000000000000) (945959287687/100000000000000) (189191857547/20000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(39677/8388608) = (39677/4194304) by norm_num] at h4
  have h5 := trig_dbl (39677/4194304) (6249720356539/6250000000000) (49997762852653/50000000000000) (945959287687/100000000000000) (189191857547/20000000000000) (99991051609441/100000000000000) (49995525805403/50000000000000) (49991051609441/50000000000000) (24995525805403/25000000000000) (472958481337/25000000000000) (945916962729/50000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(39677/4194304) = (39677/2097152) by norm_num] at h5
  have h6 := trig_dbl (39677/2097152) (49991051609441/50000000000000) (24995525805403/25000000000000) (472958481337/25000000000000) (945916962729/50000000000000) (99964209640711/100000000000000) (99964209646171/100000000000000) (49964209640711/50000000000000) (49964209646171/50000000000000) (1891495347971/50000000000000) (1891495348133/50000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(39677/2097152) = (39677/1048576) by norm_num] at h6
  have h7 := trig_dbl (39677/1048576) (49964209640711/50000000000000) (49964209646171/50000000000000) (1891495347971/50000000000000) (1891495348133/50000000000000) (24964222450209/25000000000000) (49928444911331/50000000000000) (12464222450209/12500000000000) (24928444911331/25000000000000) (1890141402009/25000000000000) (756056560951/10000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(39677/1048576) = (39677/524288) by norm_num] at h7
  have h8 := trig_dbl (39677/524288) (12464222450209/12500000000000) (24928444911331/25000000000000) (1890141402009/25000000000000) (756056560951/10000000000000) (24857094606127/25000000000000) (99428378511563/100000000000000) (12357094606127/12500000000000) (49428378511563/50000000000000) (15077851454073/100000000000000) (7538925731807/50000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(39677/524288) = (39677/262144) by norm_num] at h8
  have h9 := trig_dbl (39677/262144) (12357094606127/12500000000000) (49428378511563/50000000000000) (15077851454073/100000000000000) (7538925731807/50000000000000) (48863291873527/50000000000000) (48863292045647/50000000000000) (23863291873527/25000000000000) (23863292045647/25000000000000) (29810949900017/100000000000000) (14905474985693/50000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(39677/262144) = (39677/131072) by norm_num] at h9
  have h10 := trig_dbl (39677/131072) (23863291873527/25000000000000) (23863292045647/25000000000000) (29810949900017/100000000000000) (14905474985693/50000000000000) (45556535923291/50000000000000) (18222614632187/20000000000000) (20556535923291/25000000000000) (8222614632187/10000000000000) (11382198375859/20000000000000) (56910992426029/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(39677/131072) = (39677/65536) by norm_num] at h10
  have h11 := trig_dbl (39677/65536) (20556535923291/25000000000000) (8222614632187/10000000000000) (11382198375859/20000000000000) (56910992426029/100000000000000) (8451423383311/12500000000000) (4225711961841/6250000000000) (2201423383311/6250000000000) (1100711961841/3125000000000) (23397856979937/25000000000000) (9359143181091/10000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(39677/65536) = (39677/32768) by norm_num] at h11
  have h12 := trig_dbl (39677/32768) (2201423383311/6250000000000) (1100711961841/3125000000000) (23397856979937/25000000000000) (9359143181091/10000000000000) (6203219088113/50000000000000) (2481288853381/20000000000000) (-18796780911887/25000000000000) (-7518711146619/10000000000000) (65930994527999/100000000000000) (65931013452861/100000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(39677/32768) = (39677/16384) by norm_num] at h12
  have h13 := trig_dbl (39677/16384) (-18796780911887/25000000000000) (-7518711146619/10000000000000) (65930994527999/100000000000000) (65931013452861/100000000000000) (14132754326573/25000000000000) (56531035623917/100000000000000) (1632754326573/12500000000000) (6531035623917/50000000000000) (-99143265213769/100000000000000) (-24785805173267/25000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(39677/16384) = (39677/8192) by norm_num] at h13
  have h14 := trig_dbl (39677/8192) (1632754326573/12500000000000) (6531035623917/50000000000000) (-99143265213769/100000000000000) (-24785805173267/25000000000000) (1706167482203/100000000000000) (341235410567/20000000000000) (-48293832517797/50000000000000) (-9658764589433/10000000000000) (-3237540984913/12500000000000) (-12950121802959/50000000000000) h13.1 h13.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(39677/8192) = (39677/4096) by norm_num] at h14
  exact h14

theorem cs35_16 : ((-23441730731953/25000000000000) ≤ Real.cos (31443/2048) ∧ Real.cos (31443/2048) ≤ (-5860429011357/6250000000000)) ∧ ((1390115129689/4000000000000) ≤ Real.sin (31443/2048) ∧ Real.sin (31443/2048) ≤ (17376540509039/50000000000000)) := by
  have h0 := trig_base (31443/33554432) (24999989023643/25000000000000) (99999956094581/100000000000000) (18741485713/20000000000000) (46853714287/50000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (31443/33554432) (24999989023643/25000000000000) (99999956094581/100000000000000) (18741485713/20000000000000) (46853714287/50000000000000) (99999912189163/100000000000000) (49999956094591/50000000000000) (49999912189163/50000000000000) (24999956094591/25000000000000) (46853693711/25000000000000) (187414774863/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(31443/33554432) = (31443/16777216) by norm_num] at h1
  have h2 := trig_dbl (31443/16777216) (49999912189163/50000000000000) (24999956094591/25000000000000) (46853693711/25000000000000) (187414774863/100000000000000) (624997804731/625000000000) (99999648757037/100000000000000) (312497804731/312500000000) (49999648757037/50000000000000) (187414445703/50000000000000) (74965778289/20000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(31443/16777216) = (31443/8388608) by norm_num] at h2
  have h3 := trig_dbl (31443/8388608) (312497804731/312500000000) (49999648757037/50000000000000) (187414445703/50000000000000) (74965778289/20000000000000) (49999297516387/50000000000000) (99998595033083/100000000000000) (24999297516387/25000000000000) (49998595033083/50000000000000) (74965251657/10000000000000) (14993050333/2000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(31443/8388608) = (31443/4194304) by norm_num] at h3
  have h4 := trig_dbl (31443/4194304) (24999297516387/25000000000000) (49998595033083/50000000000000) (74965251657/10000000000000) (14993050333/2000000000000) (99994380210053/100000000000000) (9999438021129/10000000000000) (49994380210053/50000000000000) (4999438021129/5000000000000) (1499262903651/100000000000000) (1499262903821/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(31443/4194304) = (31443/2097152) by norm_num] at h4
  have h5 := trig_dbl (31443/2097152) (49994380210053/50000000000000) (4999438021129/5000000000000) (1499262903651/100000000000000) (1499262903821/100000000000000) (99977522103493/100000000000000) (49988761054221/50000000000000) (49977522103493/50000000000000) (24988761054221/25000000000000) (1499094392799/50000000000000) (2998188786013/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(31443/2097152) = (31443/1048576) by norm_num] at h5
  have h6 := trig_dbl (31443/1048576) (49977522103493/50000000000000) (24988761054221/25000000000000) (1499094392799/50000000000000) (2998188786013/100000000000000) (19982021724841/20000000000000) (99910108643993/100000000000000) (9982021724841/10000000000000) (49910108643993/50000000000000) (2996840926053/50000000000000) (599368185353/10000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(31443/1048576) = (31443/524288) by norm_num] at h6
  have h7 := trig_dbl (31443/524288) (9982021724841/10000000000000) (49910108643993/50000000000000) (2996840926053/50000000000000) (599368185353/10000000000000) (99640757715197/100000000000000) (3113773681069/3125000000000) (49640757715197/50000000000000) (1551273681069/1562500000000) (11965812491901/100000000000000) (11965812499489/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(31443/524288) = (31443/262144) by norm_num] at h7
  have h8 := trig_dbl (31443/262144) (49640757715197/50000000000000) (1551273681069/1562500000000) (11965812491901/100000000000000) (11965812499489/100000000000000) (19713638612311/20000000000000) (98568193375329/100000000000000) (9713638612311/10000000000000) (48568193375329/50000000000000) (23759679951037/100000000000000) (11879840001961/50000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(31443/262144) = (31443/131072) by norm_num] at h8
  have h9 := trig_dbl (31443/131072) (9713638612311/10000000000000) (48568193375329/50000000000000) (23759679951037/100000000000000) (11879840001961/50000000000000) (94354775090579/100000000000000) (18870955261947/20000000000000) (44354775090579/50000000000000) (8870955261947/10000000000000) (11539647229427/25000000000000) (46158589318657/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(31443/131072) = (31443/65536) by norm_num] at h9
  have h10 := trig_dbl (31443/65536) (44354775090579/50000000000000) (8870955261947/10000000000000) (11539647229427/25000000000000) (46158589318657/100000000000000) (78693842933433/100000000000000) (39346923629733/50000000000000) (28693842933433/50000000000000) (14346923629733/25000000000000) (81894153197737/100000000000000) (81894156160079/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(31443/65536) = (31443/32768) by norm_num] at h10
  have h11 := trig_dbl (31443/32768) (28693842933433/50000000000000) (14346923629733/25000000000000) (81894153197737/100000000000000) (81894156160079/100000000000000) (1646673244577/5000000000000) (32933474821983/100000000000000) (-853326755423/2500000000000) (-17066525178017/50000000000000) (46997159380447/50000000000000) (93994336332007/100000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(31443/32768) = (31443/16384) by norm_num] at h11
  have h12 := trig_dbl (31443/16384) (-853326755423/2500000000000) (-17066525178017/50000000000000) (46997159380447/50000000000000) (93994336332007/100000000000000) (466026050643/4000000000000) (2912666206083/25000000000000) (-1533973949357/2000000000000) (-9587333793917/12500000000000) (-8020788205033/12500000000000) (-32083128154467/50000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(31443/16384) = (31443/8192) by norm_num] at h12
  have h13 := trig_dbl (31443/8192) (-1533973949357/2000000000000) (-9587333793917/12500000000000) (-8020788205033/12500000000000) (-32083128154467/50000000000000) (58826860336629/100000000000000) (7353362741581/12500000000000) (8826860336629/50000000000000) (1103362741581/6250000000000) (19685866161273/20000000000000) (19685888255729/20000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(31443/8192) = (31443/4096) by norm_num] at h13
  have h14 := trig_dbl (31443/4096) (8826860336629/50000000000000) (1103362741581/6250000000000) (19685866161273/20000000000000) (19685888255729/20000000000000) (1558269268047/50000000000000) (389570988643/12500000000000) (-23441730731953/25000000000000) (-5860429011357/6250000000000) (1390115129689/4000000000000) (17376540509039/50000000000000) h13.1 h13.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(31443/4096) = (31443/2048) by norm_num] at h14
  exact h14

theorem cs35_17 : ((10822933348521/12500000000000) ≤ Real.cos (39677/2048) ∧ Real.cos (39677/2048) ≤ (21645885185141/25000000000000)) ∧ ((10006574231941/20000000000000) ≤ Real.sin (39677/2048) ∧ Real.sin (39677/2048) ≤ (25016521935183/50000000000000)) := by
  have h := trig_dbl (39677/4096) (-48293832517797/50000000000000) (-9658764589433/10000000000000) (-3237540984913/12500000000000) (-12950121802959/50000000000000) (23322933348521/25000000000000) (46645885185141/50000000000000) (10822933348521/12500000000000) (21645885185141/25000000000000) (10006574231941/20000000000000) (25016521935183/50000000000000) cs35_15.1 cs35_15.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(39677/4096) = (39677/2048) by norm_num] at h
  exact h

theorem cs35_18 : ((-10965017108427/12500000000000) ≤ Real.cos (92127/4096) ∧ Real.cos (92127/4096) ≤ (-10965006608131/12500000000000)) ∧ ((-48012449646781/100000000000000) ≤ Real.sin (92127/4096) ∧ Real.sin (92127/4096) ≤ (-48012231142967/100000000000000)) := by
  have h0 := trig_base (92127/134217728) (3999999057711/4000000000000) (49999988221389/50000000000000) (34319979237/50000000000000) (68639958477/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (92127/134217728) (3999999057711/4000000000000) (49999988221389/50000000000000) (34319979237/50000000000000) (68639958477/100000000000000) (19999990577111/20000000000000) (49999976442781/50000000000000) (9999990577111/10000000000000) (24999976442781/25000000000000) (2144998197/1562500000000) (27455976923/20000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(92127/134217728) = (92127/67108864) by norm_num] at h1
  have h2 := trig_dbl (92127/67108864) (9999990577111/10000000000000) (24999976442781/25000000000000) (2144998197/1562500000000) (27455976923/20000000000000) (24999952885577/25000000000000) (99999811542337/100000000000000) (12499952885577/12500000000000) (49999811542337/50000000000000) (274559510501/100000000000000) (68639877629/25000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(92127/67108864) = (92127/33554432) by norm_num] at h2
  have h3 := trig_dbl (92127/33554432) (12499952885577/12500000000000) (49999811542337/50000000000000) (274559510501/100000000000000) (68639877629/25000000000000) (24999811542663/25000000000000) (99999246170769/100000000000000) (12499811542663/12500000000000) (49999246170769/50000000000000) (549116951287/100000000000000) (549116951319/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(92127/33554432) = (92127/16777216) by norm_num] at h3
  have h4 := trig_dbl (92127/16777216) (12499811542663/12500000000000) (49999246170769/50000000000000) (549116951287/100000000000000) (549116951319/100000000000000) (49998492352669/50000000000000) (99996984705807/100000000000000) (24998492352669/25000000000000) (49996984705807/50000000000000) (219643468991/20000000000000) (549108672511/50000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(92127/16777216) = (92127/8388608) by norm_num] at h4
  have h5 := trig_dbl (92127/8388608) (24998492352669/25000000000000) (49996984705807/50000000000000) (219643468991/20000000000000) (549108672511/50000000000000) (12498492398129/12500000000000) (24996984796727/25000000000000) (6248492398129/6250000000000) (12496984796727/12500000000000) (1098151115977/50000000000000) (2196302232109/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(92127/8388608) = (92127/4194304) by norm_num] at h5
  have h6 := trig_dbl (92127/4194304) (6248492398129/6250000000000) (12496984796727/12500000000000) (1098151115977/50000000000000) (2196302232109/100000000000000) (49975881279329/50000000000000) (99951762566161/100000000000000) (24975881279329/25000000000000) (49951762566161/50000000000000) (2195772448057/50000000000000) (439154489659/10000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(92127/4194304) = (92127/2097152) by norm_num] at h6
  have h7 := trig_dbl (92127/2097152) (24975881279329/25000000000000) (49951762566161/50000000000000) (2195772448057/50000000000000) (439154489659/10000000000000) (99807143308661/100000000000000) (19961428667729/20000000000000) (49807143308661/50000000000000) (9961428667729/10000000000000) (4387308158327/50000000000000) (2193654079731/25000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(92127/2097152) = (92127/1048576) by norm_num] at h7
  have h8 := trig_dbl (92127/1048576) (49807143308661/50000000000000) (9961428667729/10000000000000) (4387308158327/50000000000000) (2193654079731/25000000000000) (99230060982779/100000000000000) (49615030551127/50000000000000) (49230060982779/50000000000000) (24615030551127/25000000000000) (4370385723621/25000000000000) (17481542909531/100000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(92127/1048576) = (92127/524288) by norm_num] at h8
  have h9 := trig_dbl (92127/524288) (49230060982779/50000000000000) (24615030551127/25000000000000) (4370385723621/25000000000000) (17481542909531/100000000000000) (3877758246989/4000000000000) (96943956645267/100000000000000) (1877758246989/2000000000000) (46943956645267/50000000000000) (1721234845537/5000000000000) (8606174255979/25000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(92127/524288) = (92127/262144) by norm_num] at h9
  have h10 := trig_dbl (92127/262144) (1877758246989/2000000000000) (46943956645267/50000000000000) (1721234845537/5000000000000) (8606174255979/25000000000000) (4407470042669/5000000000000) (88149402620509/100000000000000) (1907470042669/2500000000000) (38149402620509/50000000000000) (32320629262119/50000000000000) (64641259384687/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(92127/262144) = (92127/131072) by norm_num] at h10
  have h11 := trig_dbl (92127/131072) (1907470042669/2500000000000) (38149402620509/50000000000000) (32320629262119/50000000000000) (64641259384687/100000000000000) (29107535709437/50000000000000) (14553769203017/25000000000000) (4107535709437/25000000000000) (2053769203017/12500000000000) (24660252831081/25000000000000) (385316473463/390625000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(92127/131072) = (92127/65536) by norm_num] at h11
  have h12 := trig_dbl (92127/65536) (4107535709437/25000000000000) (2053769203017/12500000000000) (24660252831081/25000000000000) (385316473463/390625000000) (168718496043/6250000000000) (337437435141/12500000000000) (-2956281503957/3125000000000) (-5912562564859/6250000000000) (32413718114371/100000000000000) (16206870663443/50000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(92127/65536) = (92127/32768) by norm_num] at h12
  have h13 := trig_dbl (92127/32768) (-2956281503957/3125000000000) (-5912562564859/6250000000000) (32413718114371/100000000000000) (16206870663443/50000000000000) (11186686746679/12500000000000) (11186688423217/12500000000000) (4936686746679/6250000000000) (4936688423217/6250000000000) (-61327452133581/100000000000000) (-12265480723899/20000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(92127/32768) = (92127/16384) by norm_num] at h13
  have h14 := trig_dbl (92127/16384) (4936686746679/6250000000000) (4936688423217/6250000000000) (-61327452133581/100000000000000) (-12265480723899/20000000000000) (3119472132459/5000000000000) (974835703517/1562500000000) (619472132459/2500000000000) (193585703517/781250000000) (-96881447351439/100000000000000) (-9688133781011/10000000000000) h13.1 h13.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(92127/16384) = (92127/8192) by norm_num] at h14
  have h15 := trig_dbl (92127/8192) (619472132459/2500000000000) (193585703517/781250000000) (-96881447351439/100000000000000) (-9688133781011/10000000000000) (1534982891573/25000000000000) (1534993391869/25000000000000) (-10965017108427/12500000000000) (-10965006608131/12500000000000) (-48012449646781/100000000000000) (-48012231142967/100000000000000) h14.1 h14.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(92127/8192) = (92127/4096) by norm_num] at h15
  exact h15

theorem cs35_19 : ((24892089130667/25000000000000) ≤ Real.cos (102563/4096) ∧ Real.cos (102563/4096) ≤ (1244604688739/1250000000000)) ∧ ((-580080788137/6250000000000) ≤ Real.sin (102563/4096) ∧ Real.sin (102563/4096) ≤ (-145017053879/1562500000000)) := by
  have h0 := trig_base (102563/134217728) (99999970803439/100000000000000) (99999970803443/100000000000000) (76415382337/100000000000000) (38207691171/50000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (102563/134217728) (99999970803439/100000000000000) (99999970803443/100000000000000) (76415382337/100000000000000) (38207691171/50000000000000) (49999970803443/50000000000000) (19999988321379/20000000000000) (24999970803443/25000000000000) (9999988321379/10000000000000) (38207680013/25000000000000) (152830720063/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(102563/134217728) = (102563/67108864) by norm_num] at h1
  have h2 := trig_dbl (102563/67108864) (24999970803443/25000000000000) (9999988321379/10000000000000) (38207680013/25000000000000) (152830720063/100000000000000) (624998540173/625000000000) (99999766427717/100000000000000) (312498540173/312500000000) (49999766427717/50000000000000) (305661083133/100000000000000) (76415270789/25000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(102563/67108864) = (102563/33554432) by norm_num] at h2
  have h3 := trig_dbl (102563/33554432) (312498540173/312500000000) (49999766427717/50000000000000) (305661083133/100000000000000) (76415270789/25000000000000) (49999532856451/50000000000000) (99999065713051/100000000000000) (24999532856451/25000000000000) (49999065713051/50000000000000) (611319310507/100000000000000) (305659655277/50000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(102563/33554432) = (102563/16777216) by norm_num] at h3
  have h4 := trig_dbl (102563/16777216) (24999532856451/25000000000000) (49999065713051/50000000000000) (611319310507/100000000000000) (305659655277/50000000000000) (99996262886523/100000000000000) (1249953286089/1250000000000) (49996262886523/50000000000000) (624953286089/625000000000) (9551685743/781250000000) (611307887601/50000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(102563/16777216) = (102563/8388608) by norm_num] at h4
  have h5 := trig_dbl (102563/8388608) (49996262886523/50000000000000) (624953286089/625000000000) (9551685743/781250000000) (611307887601/50000000000000) (24996263026183/25000000000000) (99985052107121/100000000000000) (12496263026183/12500000000000) (49985052107121/50000000000000) (611262197013/25000000000000) (1222524394139/50000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(102563/8388608) = (102563/4194304) by norm_num] at h5
  have h6 := trig_dbl (102563/4194304) (12496263026183/12500000000000) (49985052107121/50000000000000) (611262197013/25000000000000) (1222524394139/50000000000000) (9994021735651/10000000000000) (19988043473213/20000000000000) (4994021735651/5000000000000) (9988043473213/10000000000000) (195545425711/4000000000000) (2444317821731/50000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(102563/4194304) = (102563/2097152) by norm_num] at h6
  have h7 := trig_dbl (102563/2097152) (4994021735651/5000000000000) (9988043473213/10000000000000) (195545425711/4000000000000) (2444317821731/50000000000000) (49880506192309/50000000000000) (99761012422793/100000000000000) (24880506192309/25000000000000) (49761012422793/50000000000000) (4882790531539/50000000000000) (122069763329/1250000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(102563/2097152) = (102563/1048576) by norm_num] at h7
  have h8 := trig_dbl (102563/1048576) (24880506192309/25000000000000) (49761012422793/50000000000000) (4882790531539/50000000000000) (122069763329/1250000000000) (24761583535421/25000000000000) (19809266858731/20000000000000) (12261583535421/12500000000000) (9809266858731/10000000000000) (1214863000557/6250000000000) (9718904015139/50000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(102563/1048576) = (102563/524288) by norm_num] at h8
  have h9 := trig_dbl (102563/524288) (12261583535421/12500000000000) (9809266858731/10000000000000) (1214863000557/6250000000000) (9718904015139/50000000000000) (24055428927377/25000000000000) (96221716305799/100000000000000) (11555428927377/12500000000000) (46221716305799/50000000000000) (38134129063479/100000000000000) (38134129223557/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(102563/524288) = (102563/262144) by norm_num] at h9
  have h10 := trig_dbl (102563/262144) (11555428927377/12500000000000) (46221716305799/50000000000000) (38134129063479/100000000000000) (38134129223557/100000000000000) (85457880125223/100000000000000) (85457882330151/100000000000000) (35457880125223/50000000000000) (35457882330151/50000000000000) (8813124362009/12500000000000) (35252498050799/50000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(102563/262144) = (102563/131072) by norm_num] at h10
  have h11 := trig_dbl (102563/131072) (35457880125223/50000000000000) (35457882330151/50000000000000) (8813124362009/12500000000000) (35252498050799/50000000000000) (50290450518987/100000000000000) (25145228386777/50000000000000) (290450518987/50000000000000) (145228386777/25000000000000) (3999932251607/4000000000000) (99998314218329/100000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(102563/131072) = (102563/65536) by norm_num] at h11
  have h12 := trig_dbl (102563/65536) (290450518987/50000000000000) (145228386777/25000000000000) (3999932251607/4000000000000) (99998314218329/100000000000000) (3374460159/100000000000000) (3374605493/100000000000000) (-49996625539841/50000000000000) (-49996625394507/50000000000000) (145222799799/12500000000000) (290451877087/25000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(102563/65536) = (102563/32768) by norm_num] at h12
  have h13 := trig_dbl (102563/32768) (-49996625539841/50000000000000) (-49996625394507/50000000000000) (145222799799/12500000000000) (290451877087/25000000000000) (49993251016773/50000000000000) (24996625653711/25000000000000) (24993251016773/25000000000000) (12496625653711/12500000000000) (-2323458197771/100000000000000) (-2323407974493/100000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(102563/32768) = (102563/16384) by norm_num] at h13
  have h14 := trig_dbl (102563/16384) (24993251016773/25000000000000) (12496625653711/12500000000000) (-2323458197771/100000000000000) (-2323407974493/100000000000000) (99946015421987/100000000000000) (99946017746553/100000000000000) (49946015421987/50000000000000) (49946017746553/50000000000000) (-929132394227/20000000000000) (-464556149767/10000000000000) h13.1 h13.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(102563/16384) = (102563/8192) by norm_num] at h14
  have h15 := trig_dbl (102563/8192) (49946015421987/50000000000000) (49946017746553/50000000000000) (-929132394227/20000000000000) (-464556149767/10000000000000) (49892089130667/50000000000000) (2494604688739/2500000000000) (24892089130667/25000000000000) (1244604688739/1250000000000) (-580080788137/6250000000000) (-145017053879/1562500000000) h14.1 h14.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(102563/8192) = (102563/4096) by norm_num] at h15
  exact h15

theorem cs35_20 : ((-12127761310061/12500000000000) ≤ Real.cos (19803/2048) ∧ Real.cos (19803/2048) ≤ (-48511032910701/50000000000000)) ∧ ((-24222285936159/100000000000000) ≤ Real.sin (19803/2048) ∧ Real.sin (19803/2048) ≤ (-24222170674661/100000000000000)) := by
  have h0 := trig_base (19803/33554432) (99999982584649/100000000000000) (24999995646163/25000000000000) (59017535597/100000000000000) (59017535599/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (19803/33554432) (99999982584649/100000000000000) (24999995646163/25000000000000) (59017535597/100000000000000) (59017535599/100000000000000) (99999965169301/100000000000000) (24999991292327/25000000000000) (49999965169301/50000000000000) (12499991292327/12500000000000) (118035050637/100000000000000) (59017525321/50000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(19803/33554432) = (19803/16777216) by norm_num] at h1
  have h2 := trig_dbl (19803/16777216) (49999965169301/50000000000000) (12499991292327/12500000000000) (118035050637/100000000000000) (59017525321/50000000000000) (24999965169313/25000000000000) (99999860677281/100000000000000) (12499965169313/12500000000000) (49999860677281/50000000000000) (29508742103/12500000000000) (47213987367/20000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(19803/16777216) = (19803/8388608) by norm_num] at h2
  have h3 := trig_dbl (19803/8388608) (12499965169313/12500000000000) (49999860677281/50000000000000) (29508742103/12500000000000) (47213987367/20000000000000) (12499930338723/12500000000000) (99999442709901/100000000000000) (6249930338723/6250000000000) (49999442709901/50000000000000) (472138558051/100000000000000) (236069279037/50000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(19803/8388608) = (19803/4194304) by norm_num] at h3
  have h4 := trig_dbl (19803/4194304) (6249930338723/6250000000000) (49999442709901/50000000000000) (472138558051/100000000000000) (236069279037/50000000000000) (49998885425779/50000000000000) (99997770852027/100000000000000) (24998885425779/25000000000000) (49997770852027/50000000000000) (472133295687/50000000000000) (944266591423/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(19803/4194304) = (19803/2097152) by norm_num] at h4
  have h5 := trig_dbl (19803/2097152) (24998885425779/25000000000000) (49997770852027/50000000000000) (472133295687/50000000000000) (944266591423/100000000000000) (24997770901249/25000000000000) (99991083606873/100000000000000) (12497770901249/12500000000000) (49991083606873/50000000000000) (1888448986331/100000000000000) (118028061653/6250000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(19803/2097152) = (19803/1048576) by norm_num] at h5
  have h6 := trig_dbl (19803/1048576) (12497770901249/12500000000000) (49991083606873/50000000000000) (1888448986331/100000000000000) (118028061653/6250000000000) (99964337600067/100000000000000) (3998573504303/4000000000000) (49964337600067/50000000000000) (1998573504303/2000000000000) (3776224446377/100000000000000) (1888112223377/50000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(19803/1048576) = (19803/524288) by norm_num] at h6
  have h7 := trig_dbl (19803/524288) (49964337600067/50000000000000) (1998573504303/2000000000000) (3776224446377/100000000000000) (1888112223377/50000000000000) (49928700636269/50000000000000) (1997148026051/2000000000000) (24928700636269/25000000000000) (997148026051/1000000000000) (471691382731/6250000000000) (471691382849/6250000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(19803/524288) = (19803/262144) by norm_num] at h7
  have h8 := trig_dbl (19803/262144) (24928700636269/25000000000000) (997148026051/1000000000000) (471691382731/6250000000000) (471691382849/6250000000000) (49715209233017/50000000000000) (99430418585741/100000000000000) (24715209233017/25000000000000) (49430418585741/50000000000000) (3010215237839/20000000000000) (15051076202021/100000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(19803/262144) = (19803/131072) by norm_num] at h8
  have h9 := trig_dbl (19803/131072) (24715209233017/25000000000000) (49430418585741/50000000000000) (3010215237839/20000000000000) (15051076202021/100000000000000) (97734650789089/100000000000000) (97734651262463/100000000000000) (47734650789089/50000000000000) (47734651262463/50000000000000) (14879619887921/50000000000000) (3719904984159/12500000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(19803/131072) = (19803/65536) by norm_num] at h9
  have h10 := trig_dbl (19803/65536) (47734650789089/50000000000000) (47734651262463/50000000000000) (14879619887921/50000000000000) (3719904984159/12500000000000) (91143875438251/100000000000000) (91143877245959/100000000000000) (41143875438251/50000000000000) (41143877245959/50000000000000) (56821876737943/100000000000000) (11364375497493/20000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(19803/65536) = (19803/32768) by norm_num] at h10
  have h11 := trig_dbl (19803/32768) (41143875438251/50000000000000) (41143877245959/50000000000000) (56821876737943/100000000000000) (11364375497493/20000000000000) (16928184860783/25000000000000) (33856372696611/50000000000000) (4428184860783/12500000000000) (8856372696611/25000000000000) (93514888746943/100000000000000) (5844680880573/6250000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(19803/32768) = (19803/16384) by norm_num] at h11
  have h12 := trig_dbl (19803/16384) (4428184860783/12500000000000) (8856372696611/25000000000000) (93514888746943/100000000000000) (5844680880573/6250000000000) (12549645543211/100000000000000) (2509930794921/20000000000000) (-37450354456789/50000000000000) (-7490069205079/10000000000000) (66256194337123/100000000000000) (66256220379023/100000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(19803/16384) = (19803/8192) by norm_num] at h12
  have h13 := trig_dbl (19803/8192) (-37450354456789/50000000000000) (-7490069205079/10000000000000) (66256194337123/100000000000000) (66256220379023/100000000000000) (7012642087109/12500000000000) (28050580978783/50000000000000) (762642087109/6250000000000) (3050580978783/25000000000000) (-49626378763231/50000000000000) (-49626348085021/50000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(19803/8192) = (19803/4096) by norm_num] at h13
  have h14 := trig_dbl (19803/4096) (762642087109/6250000000000) (3050580978783/25000000000000) (-49626378763231/50000000000000) (-49626348085021/50000000000000) (372238689939/25000000000000) (1488967089299/100000000000000) (-12127761310061/12500000000000) (-48511032910701/50000000000000) (-24222285936159/100000000000000) (-24222170674661/100000000000000) h13.1 h13.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(19803/4096) = (19803/2048) by norm_num] at h14
  exact h14

theorem cs35_21 : ((-11597714210393/12500000000000) ≤ Real.cos (31387/2048) ∧ Real.cos (31387/2048) ≤ (-4639082526313/5000000000000)) ∧ ((37303508243269/100000000000000) ≤ Real.sin (31387/2048) ∧ Real.sin (31387/2048) ≤ (18651856699799/50000000000000)) := by
  have h0 := trig_base (31387/33554432) (12499994531353/12500000000000) (99999956250833/100000000000000) (93540535633/100000000000000) (46770267821/50000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (31387/33554432) (12499994531353/12500000000000) (99999956250833/100000000000000) (93540535633/100000000000000) (46770267821/50000000000000) (99999912501667/100000000000000) (49999956250843/50000000000000) (49999912501667/50000000000000) (24999956250843/25000000000000) (187080989419/100000000000000) (93540494719/50000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(31387/33554432) = (31387/16777216) by norm_num] at h1
  have h2 := trig_dbl (31387/16777216) (49999912501667/50000000000000) (24999956250843/25000000000000) (187080989419/100000000000000) (93540494719/50000000000000) (49999825003487/50000000000000) (99999650007051/100000000000000) (24999825003487/25000000000000) (49999650007051/50000000000000) (374161324067/100000000000000) (187080662053/50000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(31387/16777216) = (31387/8388608) by norm_num] at h2
  have h3 := trig_dbl (31387/8388608) (24999825003487/25000000000000) (49999650007051/50000000000000) (374161324067/100000000000000) (187080662053/50000000000000) (19999720006559/20000000000000) (6249912502069/6250000000000) (9999720006559/10000000000000) (3124912502069/3125000000000) (748317409979/100000000000000) (748317410059/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(31387/8388608) = (31387/4194304) by norm_num] at h3
  have h4 := trig_dbl (31387/4194304) (9999720006559/10000000000000) (3124912502069/3125000000000) (748317409979/100000000000000) (748317410059/100000000000000) (12499300026197/12500000000000) (99994400210813/100000000000000) (6249300026197/6250000000000) (49994400210813/50000000000000) (374148228791/25000000000000) (748296457667/50000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(31387/4194304) = (31387/2097152) by norm_num] at h4
  have h5 := trig_dbl (31387/2097152) (6249300026197/6250000000000) (49994400210813/50000000000000) (374148228791/25000000000000) (748296457667/50000000000000) (9997760209261/10000000000000) (49988801048779/50000000000000) (4997760209261/5000000000000) (24988801048779/25000000000000) (2992850606061/100000000000000) (748212651619/25000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(31387/2097152) = (31387/1048576) by norm_num] at h5
  have h6 := trig_dbl (31387/1048576) (4997760209261/5000000000000) (24988801048779/25000000000000) (2992850606061/100000000000000) (748212651619/25000000000000) (9991042843709/10000000000000) (49955214228437/50000000000000) (4991042843709/5000000000000) (24955214228437/25000000000000) (5983019868493/100000000000000) (1495754967479/25000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(31387/1048576) = (31387/524288) by norm_num] at h6
  have h7 := trig_dbl (31387/524288) (4991042843709/5000000000000) (24955214228437/25000000000000) (5983019868493/100000000000000) (1495754967479/25000000000000) (19928406934191/20000000000000) (1992840694999/2000000000000) (9928406934191/10000000000000) (992840694999/1000000000000) (2986150849841/25000000000000) (597230170347/5000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(31387/524288) = (31387/262144) by norm_num] at h7
  have h8 := trig_dbl (31387/262144) (9928406934191/10000000000000) (992840694999/1000000000000) (2986150849841/25000000000000) (597230170347/5000000000000) (98573264250891/100000000000000) (9857326456461/10000000000000) (48573264250891/50000000000000) (4857326456461/5000000000000) (23718176643281/100000000000000) (5929544174017/25000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(31387/262144) = (31387/131072) by norm_num] at h8
  have h9 := trig_dbl (31387/131072) (48573264250891/50000000000000) (4857326456461/5000000000000) (23718176643281/100000000000000) (5929544174017/25000000000000) (3774979199979/4000000000000) (5898405076159/6250000000000) (1774979199979/2000000000000) (2773405076159/3125000000000) (9216554093147/20000000000000) (11520692716483/25000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(31387/131072) = (31387/65536) by norm_num] at h9
  have h10 := trig_dbl (31387/65536) (1774979199979/2000000000000) (2773405076159/3125000000000) (9216554093147/20000000000000) (11520692716483/25000000000000) (9845472376119/12500000000000) (78763783336597/100000000000000) (3595472376119/6250000000000) (28763783336597/50000000000000) (40897979527043/50000000000000) (81795962011551/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(31387/65536) = (31387/32768) by norm_num] at h10
  have h11 := trig_dbl (31387/32768) (3595472376119/6250000000000) (28763783336597/50000000000000) (40897979527043/50000000000000) (81795962011551/100000000000000) (33094199315033/100000000000000) (8273552318347/25000000000000) (-16905800684967/50000000000000) (-4226447681653/12500000000000) (2352760890057/2500000000000) (94110453164351/100000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(31387/32768) = (31387/16384) by norm_num] at h11
  have h12 := trig_dbl (31387/16384) (-16905800684967/50000000000000) (-4226447681653/12500000000000) (2352760890057/2500000000000) (94110453164351/100000000000000) (71451440023/625000000000) (5716121935997/50000000000000) (-241048559977/312500000000) (-19283878064003/25000000000000) (-31820251271369/50000000000000) (-63640453179297/100000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(31387/16384) = (31387/8192) by norm_num] at h12
  have h13 := trig_dbl (31387/8192) (-241048559977/312500000000) (-19283878064003/25000000000000) (-31820251271369/50000000000000) (-63640453179297/100000000000000) (59498872509973/100000000000000) (29749457032697/50000000000000) (9498872509973/50000000000000) (4749457032697/25000000000000) (24544694780949/25000000000000) (49089444781247/50000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(31387/8192) = (31387/4096) by norm_num] at h13
  have h14 := trig_dbl (31387/4096) (9498872509973/50000000000000) (4749457032697/25000000000000) (24544694780949/25000000000000) (49089444781247/50000000000000) (902285789607/25000000000000) (360917473687/10000000000000) (-11597714210393/12500000000000) (-4639082526313/5000000000000) (37303508243269/100000000000000) (18651856699799/50000000000000) h13.1 h13.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(31387/4096) = (31387/2048) by norm_num] at h14
  exact h14

theorem cs35_22 : ((11033203140631/12500000000000) ≤ Real.cos (19803/1024) ∧ Real.cos (19803/1024) ≤ (44132860412041/50000000000000)) ∧ ((47001700750683/100000000000000) ≤ Real.sin (19803/1024) ∧ Real.sin (19803/1024) ≤ (23500968177423/50000000000000)) := by
  have h := trig_dbl (19803/2048) (-12127761310061/12500000000000) (-48511032910701/50000000000000) (-24222285936159/100000000000000) (-24222170674661/100000000000000) (23533203140631/25000000000000) (94132860412041/100000000000000) (11033203140631/12500000000000) (44132860412041/50000000000000) (47001700750683/100000000000000) (23500968177423/50000000000000) cs35_20.1 cs35_20.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(19803/2048) = (19803/1024) by norm_num] at h
  exact h

theorem cs35_23 : ((-44791273440851/50000000000000) ≤ Real.cos (45981/2048) ∧ Real.cos (45981/2048) ≤ (-22395617237137/25000000000000)) ∧ ((-44440790093289/100000000000000) ≤ Real.sin (45981/2048) ∧ Real.sin (45981/2048) ≤ (-4444057358097/10000000000000)) := by
  have h0 := trig_base (45981/67108864) (49999988263541/50000000000000) (19999995305417/20000000000000) (68517023923/100000000000000) (34258511963/50000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (45981/67108864) (49999988263541/50000000000000) (19999995305417/20000000000000) (68517023923/100000000000000) (34258511963/50000000000000) (99999953054169/100000000000000) (3124998532943/3125000000000) (49999953054169/50000000000000) (1562498532943/1562500000000) (428231299/312500000000) (137034015687/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(45981/67108864) = (45981/33554432) by norm_num] at h1
  have h2 := trig_dbl (45981/33554432) (49999953054169/50000000000000) (1562498532943/1562500000000) (428231299/312500000000) (137034015687/100000000000000) (24999953054191/25000000000000) (99999812216793/100000000000000) (12499953054191/12500000000000) (49999812216793/50000000000000) (17129235877/6250000000000) (8564617939/3125000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(45981/33554432) = (45981/16777216) by norm_num] at h2
  have h3 := trig_dbl (45981/16777216) (12499953054191/12500000000000) (49999812216793/50000000000000) (17129235877/6250000000000) (8564617939/3125000000000) (49999624434233/50000000000000) (99999248868583/100000000000000) (24999624434233/25000000000000) (49999248868583/50000000000000) (10962669789/2000000000000) (548133489483/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(45981/16777216) = (45981/8388608) by norm_num] at h3
  have h4 := trig_dbl (45981/8388608) (24999624434233/25000000000000) (49999248868583/50000000000000) (10962669789/2000000000000) (548133489483/100000000000000) (99996995496431/100000000000000) (999969954969/1000000000000) (49996995496431/50000000000000) (499969954969/500000000000) (548125255043/50000000000000) (219250102031/20000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(45981/8388608) = (45981/4194304) by norm_num] at h4
  have h5 := trig_dbl (45981/4194304) (49996995496431/50000000000000) (499969954969/500000000000) (548125255043/50000000000000) (219250102031/20000000000000) (19997596469361/20000000000000) (49993991174341/50000000000000) (9997596469361/10000000000000) (24993991174341/25000000000000) (2192369272629/100000000000000) (548092318197/25000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(45981/4194304) = (45981/2097152) by norm_num] at h5
  have h6 := trig_dbl (45981/2097152) (9997596469361/10000000000000) (24993991174341/25000000000000) (2192369272629/100000000000000) (548092318197/25000000000000) (99951935164179/100000000000000) (49975967585843/50000000000000) (49951935164179/50000000000000) (24975967585843/25000000000000) (2191842329957/50000000000000) (4383684660397/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(45981/2097152) = (45981/1048576) by norm_num] at h6
  have h7 := trig_dbl (45981/1048576) (49951935164179/50000000000000) (24975967585843/25000000000000) (2191842329957/50000000000000) (4383684660397/100000000000000) (99807833065853/100000000000000) (99807833095853/100000000000000) (49807833065853/50000000000000) (49807833095853/50000000000000) (8758941276489/100000000000000) (8758941278771/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(45981/1048576) = (45981/524288) by norm_num] at h7
  have h8 := trig_dbl (45981/524288) (49807833065853/50000000000000) (49807833095853/50000000000000) (8758941276489/100000000000000) (8758941278771/100000000000000) (19846561877727/20000000000000) (49616404754087/50000000000000) (9846561877727/10000000000000) (24616404754087/25000000000000) (8725277698659/50000000000000) (17450555412377/100000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(45981/524288) = (45981/262144) by norm_num] at h8
  have h9 := trig_dbl (45981/262144) (9846561877727/10000000000000) (24616404754087/25000000000000) (8725277698659/50000000000000) (17450555412377/100000000000000) (48477390405953/50000000000000) (48477390641363/50000000000000) (23477390405953/25000000000000) (23477390641363/25000000000000) (17182797352039/50000000000000) (4295699352147/12500000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(45981/262144) = (45981/131072) by norm_num] at h9
  have h10 := trig_dbl (45981/131072) (23477390405953/25000000000000) (23477390641363/25000000000000) (17182797352039/50000000000000) (4295699352147/12500000000000) (17638011528753/20000000000000) (44095029706173/50000000000000) (7638011528753/10000000000000) (19095029706173/25000000000000) (64545158672031/100000000000000) (16136289882913/25000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(45981/131072) = (45981/65536) by norm_num] at h10
  have h11 := trig_dbl (45981/65536) (7638011528753/10000000000000) (19095029706173/25000000000000) (64545158672031/100000000000000) (16136289882913/25000000000000) (58339220113363/100000000000000) (58339225516741/100000000000000) (8339220113363/50000000000000) (8339225516741/50000000000000) (6162458325777/6250000000000) (49299669545863/50000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(45981/65536) = (45981/32768) by norm_num] at h11
  have h12 := trig_dbl (45981/32768) (8339220113363/50000000000000) (8339225516741/50000000000000) (6162458325777/6250000000000) (49299669545863/50000000000000) (695425920991/25000000000000) (2781707288763/100000000000000) (-11804574079009/12500000000000) (-47218292711237/50000000000000) (32889661707571/100000000000000) (32889684979501/100000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(45981/32768) = (45981/16384) by norm_num] at h12
  have h13 := trig_dbl (45981/16384) (-11804574079009/12500000000000) (-47218292711237/50000000000000) (32889661707571/100000000000000) (32889684979501/100000000000000) (44591343331281/50000000000000) (2229567506989/2500000000000) (19591343331281/25000000000000) (979567506989/1250000000000) (-62119795644127/100000000000000) (-31059873473633/50000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(45981/16384) = (45981/8192) by norm_num] at h13
  have h14 := trig_dbl (45981/8192) (19591343331281/25000000000000) (979567506989/1250000000000) (-62119795644127/100000000000000) (-31059873473633/50000000000000) (3070565868193/5000000000000) (30705680023957/50000000000000) (570565868193/2500000000000) (5705680023957/25000000000000) (-48680426683027/50000000000000) (-48680371603847/50000000000000) h13.1 h13.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(45981/8192) = (45981/4096) by norm_num] at h14
  have h15 := trig_dbl (45981/4096) (570565868193/2500000000000) (5705680023957/25000000000000) (-48680426683027/50000000000000) (-48680371603847/50000000000000) (5208726559149/100000000000000) (2604382762863/50000000000000) (-44791273440851/50000000000000) (-22395617237137/25000000000000) (-44440790093289/100000000000000) (-4444057358097/10000000000000) h14.1 h14.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(45981/4096) = (45981/2048) by norm_num] at h15
  exact h15

theorem cs35_24 : ((49527235032197/50000000000000) ≤ Real.cos (25595/1024) ∧ Real.cos (25595/1024) ≤ (49527248784471/50000000000000)) ∧ ((-3429759464653/25000000000000) ≤ Real.sin (25595/1024) ∧ Real.sin (25595/1024) ≤ (-13718835680151/100000000000000)) := by
  have h0 := trig_base (25595/33554432) (19999994181507/20000000000000) (99999970907539/100000000000000) (4767439797/6250000000000) (19069759189/25000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (25595/33554432) (19999994181507/20000000000000) (99999970907539/100000000000000) (4767439797/6250000000000) (19069759189/25000000000000) (49999970907539/50000000000000) (99999941815087/100000000000000) (24999970907539/25000000000000) (49999941815087/50000000000000) (152558029121/100000000000000) (15255802913/10000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(25595/33554432) = (25595/16777216) by norm_num] at h1
  have h2 := trig_dbl (25595/16777216) (24999970907539/25000000000000) (49999941815087/50000000000000) (152558029121/100000000000000) (15255802913/10000000000000) (99999767260447/100000000000000) (24999941815121/25000000000000) (49999767260447/50000000000000) (12499941815121/12500000000000) (152557851589/50000000000000) (305115703197/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(25595/16777216) = (25595/8388608) by norm_num] at h2
  have h3 := trig_dbl (25595/8388608) (49999767260447/50000000000000) (12499941815121/12500000000000) (152557851589/50000000000000) (305115703197/100000000000000) (49999534521977/50000000000000) (99999069044103/100000000000000) (24999534521977/25000000000000) (49999069044103/50000000000000) (19069642683/3125000000000) (122045713179/20000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(25595/8388608) = (25595/4194304) by norm_num] at h3
  have h4 := trig_dbl (25595/4194304) (24999534521977/25000000000000) (49999069044103/50000000000000) (19069642683/3125000000000) (122045713179/20000000000000) (99996276210483/100000000000000) (2499906905277/2500000000000) (49996276210483/50000000000000) (1249906905277/1250000000000) (1220434407873/100000000000000) (244086881591/20000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(25595/4194304) = (25595/2097152) by norm_num] at h4
  have h5 := trig_dbl (25595/2097152) (49996276210483/50000000000000) (1249906905277/1250000000000) (1220434407873/100000000000000) (244086881591/20000000000000) (24996276349149/25000000000000) (19997021079797/20000000000000) (12496276349149/12500000000000) (9997021079797/10000000000000) (2440687030111/100000000000000) (488137406061/20000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(25595/2097152) = (25595/1048576) by norm_num] at h5
  have h6 := trig_dbl (25595/1048576) (12496276349149/12500000000000) (9997021079797/10000000000000) (2440687030111/100000000000000) (488137406061/20000000000000) (1561569225943/1562500000000) (49970215234953/50000000000000) (780319225943/781250000000) (24970215234953/25000000000000) (609989992201/12500000000000) (487991993823/10000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(25595/1048576) = (25595/524288) by norm_num] at h6
  have h7 := trig_dbl (25595/524288) (780319225943/781250000000) (24970215234953/25000000000000) (609989992201/12500000000000) (487991993823/10000000000000) (9976186378261/10000000000000) (99761863820781/100000000000000) (4976186378261/5000000000000) (49761863820781/50000000000000) (9748212091847/100000000000000) (2437053023739/25000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(25595/524288) = (25595/262144) by norm_num] at h7
  have h8 := trig_dbl (25595/262144) (4976186378261/5000000000000) (49761863820781/50000000000000) (9748212091847/100000000000000) (2437053023739/25000000000000) (99049723484761/100000000000000) (99049723636719/100000000000000) (49049723484761/50000000000000) (49049723636719/50000000000000) (19403568089539/100000000000000) (4850892027653/25000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(25595/262144) = (25595/131072) by norm_num] at h8
  have h9 := trig_dbl (25595/131072) (49049723484761/50000000000000) (49049723636719/50000000000000) (19403568089539/100000000000000) (4850892027653/25000000000000) (4811750747863/5000000000000) (96235015553541/100000000000000) (2311750747863/2500000000000) (46235015553541/50000000000000) (594837280881/1562500000000) (38069586135671/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(25595/131072) = (25595/65536) by norm_num] at h9
  have h10 := trig_dbl (25595/65536) (2311750747863/2500000000000) (46235015553541/50000000000000) (594837280881/1562500000000) (38069586135671/100000000000000) (42753532161961/50000000000000) (10688383316181/12500000000000) (17753532161961/25000000000000) (4438383316181/6250000000000) (4400369692587/6250000000000) (14081183256797/20000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(25595/65536) = (25595/32768) by norm_num] at h10
  have h11 := trig_dbl (25595/32768) (17753532161961/25000000000000) (4438383316181/6250000000000) (4400369692587/6250000000000) (14081183256797/20000000000000) (403440517409/800000000000) (25215035470533/50000000000000) (3440517409/400000000000) (215035470533/25000000000000) (99996294223183/100000000000000) (99996302142489/100000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(25595/32768) = (25595/16384) by norm_num] at h11
  have h12 := trig_dbl (25595/16384) (3440517409/400000000000) (215035470533/25000000000000) (99996294223183/100000000000000) (99996302142489/100000000000000) (3699112513/50000000000000) (3699220287/50000000000000) (-24996300887487/25000000000000) (-24996300779713/25000000000000) (1720194955551/100000000000000) (860110075311/50000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(25595/16384) = (25595/8192) by norm_num] at h12
  have h13 := trig_dbl (25595/8192) (-24996300887487/25000000000000) (-24996300779713/25000000000000) (1720194955551/100000000000000) (860110075311/50000000000000) (4998520421359/5000000000000) (49985204644623/50000000000000) (2498520421359/2500000000000) (24985204644623/25000000000000) (-1719965619107/50000000000000) (-687976168139/20000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(25595/8192) = (25595/4096) by norm_num] at h13
  have h14 := trig_dbl (25595/4096) (2498520421359/2500000000000) (24985204644623/25000000000000) (-1719965619107/50000000000000) (-687976168139/20000000000000) (99881668735167/100000000000000) (99881672181391/100000000000000) (49881668735167/50000000000000) (49881672181391/50000000000000) (-6875790876017/100000000000000) (-3437845011007/50000000000000) h13.1 h13.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(25595/4096) = (25595/2048) by norm_num] at h14
  have h15 := trig_dbl (25595/2048) (49881668735167/50000000000000) (49881672181391/50000000000000) (-6875790876017/100000000000000) (-3437845011007/50000000000000) (99527235032197/100000000000000) (99527248784471/100000000000000) (49527235032197/50000000000000) (49527248784471/50000000000000) (-3429759464653/25000000000000) (-13718835680151/100000000000000) h14.1 h14.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(25595/2048) = (25595/1024) by norm_num] at h15
  exact h15

theorem rcband_35_b0 (s : ℂ) (h1 : (1/2) ≤ s.re) (h2 : s.re ≤ (33/64)) (h3 : (139/10) ≤ s.im) (h4 : s.im ≤ (279/20)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hq := box_quad s.re s.im (1/2) (33/64) (139/10) (279/20) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 32 33 (139897967/200000000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (139/10) (279/20) (39535/4096) (3470760641/200000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (39535/4096) _ _ _ _ (3470760641/200000000000) cs35_0.1 cs35_0.2 hx2.1 hx2.2
  have t2 := tproj_lb (19157/20000) (286919/1000000) 2 (s.re - 1) s.im s.re s.im (139897967/200000000) (707106783/1000000000) _ _ _ _ (35092491/10000000) (566169833/160000000) (860997849/64000000) (13505467/1000000) (-3508934422299/1000000000000) (-3278089705101/1000000000000) (-479915079687/100000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 32 33 (567524157/1000000000) (577350271/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (139/10) (279/20) (62661/4096) (1101829137/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (62661/4096) _ _ _ _ (1101829137/40000000000) cs35_1.1 cs35_1.2 hx3.1 hx3.2
  have t3 := tproj_lb (19157/20000) (286919/1000000) 3 (s.re - 1) s.im s.re s.im (567524157/1000000000) (577350271/1000000000) _ _ _ _ (35092491/10000000) (566169833/160000000) (860997849/64000000) (13505467/1000000) (-835737357783/250000000000) (2495148582371/500000000000) (467454816901/500000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ4 := rpowN_encl 4 (by norm_num) s.re 32 33 (48928603/100000000) (500000001/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx4 := phase_boundN 4 (6931471803/5000000000) (108304247/78125000) log4_encl s.im (139/10) (279/20) (39535/2048) (3470760641/100000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc4 := trig_shift (s.im * Real.log ((4:ℕ):ℝ)) (39535/2048) _ _ _ _ (3470760641/100000000000) cs35_2.1 cs35_2.2 hx4.1 hx4.2
  have t4 := tproj_lb (19157/20000) (286919/1000000) 4 (s.re - 1) s.im s.re s.im (48928603/100000000) (500000001/1000000000) _ _ _ _ (35092491/10000000) (566169833/160000000) (860997849/64000000) (13505467/1000000) (3030972638979/1000000000000) (217635246099/40000000000) (103628992709/25000000000) hρ4 (by norm_num) hc4.1 hc4.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ5 := rpowN_encl 5 (by norm_num) s.re 32 33 (87221507/200000000) (447213597/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx5 := phase_boundN 5 (8047189559/5000000000) (16094379131/10000000000) log5n_encl s.im (139/10) (279/20) (91797/4096) (2014096731/50000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc5 := trig_shift (s.im * Real.log ((5:ℕ):ℝ)) (91797/4096) _ _ _ _ (2014096731/50000000000) cs35_3.1 cs35_3.2 hx5.1 hx5.2
  have t5 := tproj_lb (19157/20000) (286919/1000000) 5 (s.re - 1) s.im s.re s.im (87221507/200000000) (447213597/1000000000) _ _ _ _ (35092491/10000000) (566169833/160000000) (860997849/64000000) (13505467/1000000) (-134929311441/40000000000) (-1210772338963/200000000000) (-1053981208009/250000000000) hρ5 (by norm_num) hc5.1 hc5.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ6 := rpowN_encl 6 (by norm_num) s.re 32 33 (396977379/1000000000) (102062073/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx6 := phase_boundN 6 (8958797343/5000000000) (8958797349/5000000000) log6_encl s.im (139/10) (279/20) (25549/1024) (4484929121/100000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc6 := trig_shift (s.im * Real.log ((6:ℕ):ℝ)) (25549/1024) _ _ _ _ (4484929121/100000000000) cs35_4.1 cs35_4.2 hx6.1 hx6.2
  have t6 := tproj_lb (19157/20000) (286919/1000000) 6 ((s.re - 1)/2 + 6 + (s.re^2 - s.re - s.im^2)/(12*6)) (s.im/2 + (2*s.re*s.im - s.im)/(12*6)) s.re s.im (396977379/1000000000) (102062073/250000000) _ _ _ _ (4909509728819/1000000000000) (988886288963/200000000000) (5775966135471/1000000000000) (2906751744319/500000000000) (230387411989/50000000000) (-1316082332939/1000000000000) (1306716904241/1000000000000) hρ6 (by norm_num) hc6.1 hc6.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN4 5 s (by linarith) hs1 (19157/20000) (286919/1000000) (880959717497/1000000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3, t4, t5, t6]
  · exact K_box4 6 (by norm_num) s.re s.im (1/2) (33/64) (279/20) (102062073/250000000) (880959717497/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ6.2 (by norm_num)

theorem rcband_35_b1 (s : ℂ) (h1 : (1/2) ≤ s.re) (h2 : s.re ≤ (33/64)) (h3 : (279/20) ≤ s.im) (h4 : s.im ≤ (559/40)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hq := box_quad s.re s.im (1/2) (33/64) (279/20) (559/40) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 32 33 (139897967/200000000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (279/20) (559/40) (39641/4096) (1750667211/200000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (39641/4096) _ _ _ _ (1750667211/200000000000) cs35_5.1 cs35_5.2 hx2.1 hx2.2
  have t2 := tproj_lb (192397/200000) (68183/250000) 2 (s.re - 1) s.im s.re s.im (139897967/200000000) (707106783/1000000000) _ _ _ _ (33236189/10000000) (1070549829/320000000) (8673149/640000) (108640851/8000000) (-817021091979/250000000000) (-880186187687/250000000000) (-1200106779609/250000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 32 33 (567524157/1000000000) (577350271/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (279/20) (559/40) (31415/2048) (550050801/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (31415/2048) _ _ _ _ (550050801/40000000000) cs35_6.1 cs35_6.2 hx3.1 hx3.2
  have t3 := tproj_lb (192397/200000) (68183/250000) 3 (s.re - 1) s.im s.re s.im (567524157/1000000000) (577350271/1000000000) _ _ _ _ (33236189/10000000) (1070549829/320000000) (8673149/640000) (108640851/8000000) (-6333517459/2000000000) (4696569407689/1000000000000) (217051128877/250000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ4 := rpowN_encl 4 (by norm_num) s.re 32 33 (48928603/100000000) (500000001/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx4 := phase_boundN 4 (6931471803/5000000000) (108304247/78125000) log4_encl s.im (279/20) (559/40) (39641/2048) (1750667211/100000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc4 := trig_shift (s.im * Real.log ((4:ℕ):ℝ)) (39641/2048) _ _ _ _ (1750667211/100000000000) cs35_7.1 cs35_7.2 hx4.1 hx4.2
  have t4 := tproj_lb (192397/200000) (68183/250000) 4 (s.re - 1) s.im s.re s.im (48928603/100000000) (500000001/1000000000) _ _ _ _ (33236189/10000000) (1070549829/320000000) (8673149/640000) (108640851/8000000) (2848303818687/1000000000000) (791976557293/125000000000) (2246829896123/500000000000) hρ4 (by norm_num) hc4.1 hc4.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ5 := rpowN_encl 5 (by norm_num) s.re 32 33 (87221507/200000000) (447213597/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx5 := phase_boundN 5 (8047189559/5000000000) (16094379131/10000000000) log5n_encl s.im (279/20) (559/40) (23011/1024) (20215148073/1000000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc5 := trig_shift (s.im * Real.log ((5:ℕ):ℝ)) (23011/1024) _ _ _ _ (20215148073/1000000000000) cs35_8.1 cs35_8.2 hx5.1 hx5.2
  have t5 := tproj_lb (192397/200000) (68183/250000) 5 (s.re - 1) s.im s.re s.im (87221507/200000000) (447213597/1000000000) _ _ _ _ (33236189/10000000) (1070549829/320000000) (8673149/640000) (108640851/8000000) (-1517111098403/500000000000) (-6551950896037/1000000000000) (-857413390063/200000000000) hρ5 (by norm_num) hc5.1 hc5.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ6 := rpowN_encl 6 (by norm_num) s.re 32 33 (396977379/1000000000) (102062073/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx6 := phase_boundN 6 (8958797343/5000000000) (8958797349/5000000000) log6_encl s.im (279/20) (559/40) (102471/4096) (35163447/1562500000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc6 := trig_shift (s.im * Real.log ((6:ℕ):ℝ)) (102471/4096) _ _ _ _ (35163447/1562500000) cs35_9.1 cs35_9.2 hx6.1 hx6.2
  have t6 := tproj_lb (192397/200000) (68183/250000) 6 ((s.re - 1)/2 + 6 + (s.re^2 - s.re - s.im^2)/(12*6)) (s.im/2 + (2*s.re*s.im - s.im)/(12*6)) s.re s.im (396977379/1000000000) (102062073/250000000) _ _ _ _ (4820986561241/1000000000000) (605362040951/125000000000) (5877595176319/1000000000000) (5900231047837/1000000000000) (4680422546687/1000000000000) (-406102110283/500000000000) (1535595172503/1000000000000) hρ6 (by norm_num) hc6.1 hc6.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN4 5 s (by linarith) hs1 (192397/200000) (68183/250000) (566792155753/500000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3, t4, t5, t6]
  · exact K_box4 6 (by norm_num) s.re s.im (1/2) (33/64) (559/40) (102062073/250000000) (566792155753/500000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ6.2 (by norm_num)

theorem rcband_35_b2 (s : ℂ) (h1 : (1/2) ≤ s.re) (h2 : s.re ≤ (33/64)) (h3 : (559/40) ≤ s.im) (h4 : s.im ≤ (14)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hq := box_quad s.re s.im (1/2) (33/64) (559/40) (14) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 32 33 (139897967/200000000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (559/40) (14) (1241/128) (10935039/1250000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (1241/128) _ _ _ _ (10935039/1250000000) cs35_10.1 cs35_10.2 hx2.1 hx2.2
  have t2 := tproj_lb (964607/1000000) (65827/250000) 2 (s.re - 1) s.im s.re s.im (139897967/200000000) (707106783/1000000000) _ _ _ _ (15987129/5000000) (206021151/64000000) (1088633811/80000000) (1704519/125000) (-125206300587/40000000000) (-470438929803/125000000000) (-4874560076493/1000000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 32 33 (567524157/1000000000) (577350271/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (559/40) (14) (62943/4096) (13836630383/1000000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (62943/4096) _ _ _ _ (13836630383/1000000000000) cs35_11.1 cs35_11.2 hx3.1 hx3.2
  have t3 := tproj_lb (964607/1000000) (65827/250000) 3 (s.re - 1) s.im s.re s.im (567524157/1000000000) (577350271/1000000000) _ _ _ _ (15987129/5000000) (206021151/64000000) (1088633811/80000000) (1704519/125000) (-307824936679/100000000000) (4362840221793/1000000000000) (29161453683/40000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ4 := rpowN_encl 4 (by norm_num) s.re 32 33 (48928603/100000000) (500000001/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx4 := phase_boundN 4 (6931471803/5000000000) (108304247/78125000) log4_encl s.im (559/40) (14) (1241/64) (10935039/625000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc4 := trig_shift (s.im * Real.log ((4:ℕ):ℝ)) (1241/64) _ _ _ _ (10935039/625000000) cs35_12.1 cs35_12.2 hx4.1 hx4.2
  have t4 := tproj_lb (964607/1000000) (65827/250000) 4 (s.re - 1) s.im s.re s.im (48928603/100000000) (500000001/1000000000) _ _ _ _ (15987129/5000000) (206021151/64000000) (1088633811/80000000) (1704519/125000) (26847569117/10000000000) (3385351080771/500000000000) (2313212015887/500000000000) hρ4 (by norm_num) hc4.1 hc4.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ5 := rpowN_encl 5 (by norm_num) s.re 32 33 (87221507/200000000) (447213597/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx5 := phase_boundN 5 (8047189559/5000000000) (16094379131/10000000000) log5n_encl s.im (559/40) (14) (92209/4096) (806715711/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc5 := trig_shift (s.im * Real.log ((5:ℕ):ℝ)) (92209/4096) _ _ _ _ (806715711/40000000000) cs35_13.1 cs35_13.2 hx5.1 hx5.2
  have t5 := tproj_lb (964607/1000000) (65827/250000) 5 (s.re - 1) s.im s.re s.im (87221507/200000000) (447213597/1000000000) _ _ _ _ (15987129/5000000) (206021151/64000000) (1088633811/80000000) (1704519/125000) (-714299741299/250000000000) (-3530100447699/500000000000) (-138599877017/31250000000) hρ5 (by norm_num) hc5.1 hc5.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ6 := rpowN_encl 6 (by norm_num) s.re 32 33 (396977379/1000000000) (102062073/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx6 := phase_boundN 6 (8958797343/5000000000) (8958797349/5000000000) log6_encl s.im (559/40) (14) (102655/4096) (2241728569/100000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc6 := trig_shift (s.im * Real.log ((6:ℕ):ℝ)) (102655/4096) _ _ _ _ (2241728569/100000000000) cs35_14.1 cs35_14.2 hx6.1 hx6.2
  have t6 := tproj_lb (964607/1000000) (65827/250000) 6 ((s.re - 1)/2 + 6 + (s.re^2 - s.re - s.im^2)/(12*6)) (s.im/2 + (2*s.re*s.im - s.im)/(12*6)) s.re s.im (396977379/1000000000) (102062073/250000000) _ _ _ _ (4757130959027/1000000000000) (2389465642069/500000000000) (2969625962731/500000000000) (1192357296007/200000000000) (4638676512303/1000000000000) (-110704358107/200000000000) (101357125891/62500000000) hρ6 (by norm_num) hc6.1 hc6.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN4 5 s (by linarith) hs1 (964607/1000000) (65827/250000) (216211011767/250000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3, t4, t5, t6]
  · exact K_box4 6 (by norm_num) s.re s.im (1/2) (33/64) (14) (102062073/250000000) (216211011767/250000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ6.2 (by norm_num)

theorem rcband_35_b3 (s : ℂ) (h1 : (33/64) ≤ s.re) (h2 : s.re ≤ (17/32)) (h3 : (139/10) ≤ s.im) (h4 : s.im ≤ (279/20)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hq := box_quad s.re s.im (33/64) (17/32) (139/10) (279/20) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 33 34 (691954939/1000000000) (349744919/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (139/10) (279/20) (39535/4096) (3470760641/200000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (39535/4096) _ _ _ _ (3470760641/200000000000) cs35_0.1 cs35_0.2 hx2.1 hx2.2
  have t2 := tproj_lb (116973/125000) (352289/1000000) 2 (s.re - 1) s.im s.re s.im (691954939/1000000000) (349744919/500000000) _ _ _ _ (177741869/40000000) (11189457/2500000) (2107605291/160000000) (4231944571/320000000) (-2219154383473/500000000000) (-320997182353/100000000000) (-5349894551211/1000000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 33 34 (557865279/1000000000) (1773513/3125000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (139/10) (279/20) (62661/4096) (1101829137/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (62661/4096) _ _ _ _ (1101829137/40000000000) cs35_1.1 cs35_1.2 hx3.1 hx3.2
  have t3 := tproj_lb (116973/125000) (352289/1000000) 3 (s.re - 1) s.im s.re s.im (557865279/1000000000) (1773513/3125000) _ _ _ _ (177741869/40000000) (11189457/2500000) (2107605291/160000000) (4231944571/320000000) (-4228361086877/1000000000000) (2443113352789/500000000000) (367000386921/1000000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ4 := rpowN_encl 4 (by norm_num) s.re 33 34 (478801639/1000000000) (489286033/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx4 := phase_boundN 4 (6931471803/5000000000) (108304247/78125000) log4_encl s.im (139/10) (279/20) (39535/2048) (3470760641/100000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc4 := trig_shift (s.im * Real.log ((4:ℕ):ℝ)) (39535/2048) _ _ _ _ (3470760641/100000000000) cs35_2.1 cs35_2.2 hx4.1 hx4.2
  have t4 := tproj_lb (116973/125000) (352289/1000000) 4 (s.re - 1) s.im s.re s.im (478801639/1000000000) (489286033/1000000000) _ _ _ _ (177741869/40000000) (11189457/2500000) (2107605291/160000000) (4231944571/320000000) (1918967300369/500000000000) (166481686307/31250000000) (27427399461/6250000000) hρ4 (by norm_num) hc4.1 hc4.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ5 := rpowN_encl 5 (by norm_num) s.re 33 34 (212638641/500000000) (218053769/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx5 := phase_boundN 5 (8047189559/5000000000) (16094379131/10000000000) log5n_encl s.im (139/10) (279/20) (91797/4096) (2014096731/50000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc5 := trig_shift (s.im * Real.log ((5:ℕ):ℝ)) (91797/4096) _ _ _ _ (2014096731/50000000000) cs35_3.1 cs35_3.2 hx5.1 hx5.2
  have t5 := tproj_lb (116973/125000) (352289/1000000) 5 (s.re - 1) s.im s.re s.im (212638641/500000000) (218053769/500000000) _ _ _ _ (177741869/40000000) (11189457/2500000) (2107605291/160000000) (4231944571/320000000) (-2133332636829/500000000000) (-5928063967761/1000000000000) (-1111499567513/250000000000) hρ5 (by norm_num) hc5.1 hc5.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ6 := rpowN_encl 6 (by norm_num) s.re 33 34 (96504409/250000000) (198488691/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx6 := phase_boundN 6 (8958797343/5000000000) (8958797349/5000000000) log6_encl s.im (139/10) (279/20) (25549/1024) (4484929121/100000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc6 := trig_shift (s.im * Real.log ((6:ℕ):ℝ)) (25549/1024) _ _ _ _ (4484929121/100000000000) cs35_4.1 cs35_4.2 hx6.1 hx6.2
  have t6 := tproj_lb (116973/125000) (352289/1000000) 6 ((s.re - 1)/2 + 6 + (s.re^2 - s.re - s.im^2)/(12*6)) (s.im/2 + (2*s.re*s.im - s.im)/(12*6)) s.re s.im (96504409/250000000) (198488691/500000000) _ _ _ _ (5306107947739/1000000000000) (5342474471993/1000000000000) (5424754299413/1000000000000) (2731702147757/500000000000) (4979969672483/1000000000000) (-1236825588061/1000000000000) (57796785227/40000000000) hρ6 (by norm_num) hc6.1 hc6.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN4 5 s (by linarith) hs1 (116973/125000) (352289/1000000) (847957835093/1000000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3, t4, t5, t6]
  · exact K_box4 6 (by norm_num) s.re s.im (33/64) (17/32) (279/20) (198488691/500000000) (847957835093/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ6.2 (by norm_num)

theorem rcband_35_b4 (s : ℂ) (h1 : (33/64) ≤ s.re) (h2 : s.re ≤ (17/32)) (h3 : (279/20) ≤ s.im) (h4 : s.im ≤ (559/40)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hq := box_quad s.re s.im (33/64) (17/32) (279/20) (559/40) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 33 34 (691954939/1000000000) (349744919/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (279/20) (559/40) (39641/4096) (1750667211/200000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (39641/4096) _ _ _ _ (1750667211/200000000000) cs35_5.1 cs35_5.2 hx2.1 hx2.2
  have t2 := tproj_lb (187147/200000) (352419/1000000) 2 (s.re - 1) s.im s.re s.im (691954939/1000000000) (349744919/500000000) _ _ _ _ (1428159491/320000000) (717828759/160000000) (422998389/32000000) (847846373/64000000) (-4382654375499/1000000000000) (-3434539861967/1000000000000) (-273402396539/50000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 33 34 (557865279/1000000000) (1773513/3125000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (279/20) (559/40) (31415/2048) (550050801/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (31415/2048) _ _ _ _ (550050801/40000000000) cs35_6.1 cs35_6.2 hx3.1 hx3.2
  have t3 := tproj_lb (187147/200000) (352419/1000000) 3 (s.re - 1) s.im s.re s.im (557865279/1000000000) (1773513/3125000) _ _ _ _ (1428159491/320000000) (717828759/160000000) (422998389/32000000) (847846373/64000000) (-4246771943297/1000000000000) (4581130321361/1000000000000) (23315866233/125000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ4 := rpowN_encl 4 (by norm_num) s.re 33 34 (478801639/1000000000) (489286033/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx4 := phase_boundN 4 (6931471803/5000000000) (108304247/78125000) log4_encl s.im (279/20) (559/40) (39641/2048) (1750667211/100000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc4 := trig_shift (s.im * Real.log ((4:ℕ):ℝ)) (39641/2048) _ _ _ _ (1750667211/100000000000) cs35_7.1 cs35_7.2 hx4.1 hx4.2
  have t4 := tproj_lb (187147/200000) (352419/1000000) 4 (s.re - 1) s.im s.re s.im (478801639/1000000000) (489286033/1000000000) _ _ _ _ (1428159491/320000000) (717828759/160000000) (422998389/32000000) (847846373/64000000) (956184793947/250000000000) (3090040840859/500000000000) (191612984979/40000000000) hρ4 (by norm_num) hc4.1 hc4.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ5 := rpowN_encl 5 (by norm_num) s.re 33 34 (212638641/500000000) (218053769/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx5 := phase_boundN 5 (8047189559/5000000000) (16094379131/10000000000) log5n_encl s.im (279/20) (559/40) (23011/1024) (20215148073/1000000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc5 := trig_shift (s.im * Real.log ((5:ℕ):ℝ)) (23011/1024) _ _ _ _ (20215148073/1000000000000) cs35_8.1 cs35_8.2 hx5.1 hx5.2
  have t5 := tproj_lb (187147/200000) (352419/1000000) 5 (s.re - 1) s.im s.re s.im (212638641/500000000) (218053769/500000000) _ _ _ _ (1428159491/320000000) (717828759/160000000) (422998389/32000000) (847846373/64000000) (-4069034238411/1000000000000) (-6391527395251/1000000000000) (-2280964890077/500000000000) hρ5 (by norm_num) hc5.1 hc5.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ6 := rpowN_encl 6 (by norm_num) s.re 33 34 (96504409/250000000) (198488691/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx6 := phase_boundN 6 (8958797343/5000000000) (8958797349/5000000000) log6_encl s.im (279/20) (559/40) (102471/4096) (35163447/1562500000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc6 := trig_shift (s.im * Real.log ((6:ℕ):ℝ)) (102471/4096) _ _ _ _ (35163447/1562500000) cs35_9.1 cs35_9.2 hx6.1 hx6.2
  have t6 := tproj_lb (187147/200000) (352419/1000000) 6 ((s.re - 1)/2 + 6 + (s.re^2 - s.re - s.im^2)/(12*6)) (s.im/2 + (2*s.re*s.im - s.im)/(12*6)) s.re s.im (96504409/250000000) (198488691/500000000) _ _ _ _ (530660777447/100000000000) (1065909490171/200000000000) (1090848557333/200000000000) (5477799340607/1000000000000) (80498197693/15625000000) (-754053817179/1000000000000) (1697640262521/1000000000000) hρ6 (by norm_num) hc6.1 hc6.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN4 5 s (by linarith) hs1 (187147/200000) (352419/1000000) (1107512515301/1000000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3, t4, t5, t6]
  · exact K_box4 6 (by norm_num) s.re s.im (33/64) (17/32) (559/40) (198488691/500000000) (1107512515301/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ6.2 (by norm_num)

theorem rcband_35_b5 (s : ℂ) (h1 : (33/64) ≤ s.re) (h2 : s.re ≤ (17/32)) (h3 : (559/40) ≤ s.im) (h4 : s.im ≤ (14)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hq := box_quad s.re s.im (33/64) (17/32) (559/40) (14) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 33 34 (691954939/1000000000) (349744919/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (559/40) (14) (1241/128) (10935039/1250000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (1241/128) _ _ _ _ (10935039/1250000000) cs35_10.1 cs35_10.2 hx2.1 hx2.2
  have t2 := tproj_lb (14598/15625) (178139/500000) 2 (s.re - 1) s.im s.re s.im (691954939/1000000000) (349744919/500000000) _ _ _ _ (90528941/20000000) (71093/15625) (1057876521/80000000) (84815233/6400000) (-4424265411611/1000000000000) (-3657592281487/1000000000000) (-1130635465697/200000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 33 34 (557865279/1000000000) (1773513/3125000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (559/40) (14) (62943/4096) (13836630383/1000000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (62943/4096) _ _ _ _ (13836630383/1000000000000) cs35_11.1 cs35_11.2 hx3.1 hx3.2
  have t3 := tproj_lb (14598/15625) (178139/500000) 3 (s.re - 1) s.im s.re s.im (557865279/1000000000) (1773513/3125000) _ _ _ _ (90528941/20000000) (71093/15625) (1057876521/80000000) (84815233/6400000) (-34807174113/8000000000) (1059894105087/250000000000) (-63176984593/1000000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ4 := rpowN_encl 4 (by norm_num) s.re 33 34 (478801639/1000000000) (489286033/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx4 := phase_boundN 4 (6931471803/5000000000) (108304247/78125000) log4_encl s.im (559/40) (14) (1241/64) (10935039/625000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc4 := trig_shift (s.im * Real.log ((4:ℕ):ℝ)) (1241/64) _ _ _ _ (10935039/625000000) cs35_12.1 cs35_12.2 hx4.1 hx4.2
  have t4 := tproj_lb (14598/15625) (178139/500000) 4 (s.re - 1) s.im s.re s.im (478801639/1000000000) (489286033/1000000000) _ _ _ _ (90528941/20000000) (71093/15625) (1057876521/80000000) (84815233/6400000) (3800685539891/1000000000000) (1644852193411/250000000000) (994001234059/200000000000) hρ4 (by norm_num) hc4.1 hc4.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ5 := rpowN_encl 5 (by norm_num) s.re 33 34 (212638641/500000000) (218053769/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx5 := phase_boundN 5 (8047189559/5000000000) (16094379131/10000000000) log5n_encl s.im (559/40) (14) (92209/4096) (806715711/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc5 := trig_shift (s.im * Real.log ((5:ℕ):ℝ)) (92209/4096) _ _ _ _ (806715711/40000000000) cs35_13.1 cs35_13.2 hx5.1 hx5.2
  have t5 := tproj_lb (14598/15625) (178139/500000) 5 (s.re - 1) s.im s.re s.im (212638641/500000000) (218053769/500000000) _ _ _ _ (90528941/20000000) (71093/15625) (1057876521/80000000) (84815233/6400000) (-1009614252361/250000000000) (-6861500681813/1000000000000) (-4753553713039/1000000000000) hρ5 (by norm_num) hc5.1 hc5.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ6 := rpowN_encl 6 (by norm_num) s.re 33 34 (96504409/250000000) (198488691/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx6 := phase_boundN 6 (8958797343/5000000000) (8958797349/5000000000) log6_encl s.im (559/40) (14) (102655/4096) (2241728569/100000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc6 := trig_shift (s.im * Real.log ((6:ℕ):ℝ)) (102655/4096) _ _ _ _ (2241728569/100000000000) cs35_14.1 cs35_14.2 hx6.1 hx6.2
  have t6 := tproj_lb (14598/15625) (178139/500000) 6 ((s.re - 1)/2 + 6 + (s.re^2 - s.re - s.im^2)/(12*6)) (s.im/2 + (2*s.re*s.im - s.im)/(12*6)) s.re s.im (96504409/250000000) (198488691/500000000) _ _ _ _ (1064895942157/200000000000) (5347485529237/1000000000000) (10894733061/2000000000) (5470979835321/1000000000000) (5191898055231/1000000000000) (-507952870263/1000000000000) (904042723727/500000000000) hρ6 (by norm_num) hc6.1 hc6.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN4 5 s (by linarith) hs1 (14598/15625) (178139/500000) (26082207551/31250000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3, t4, t5, t6]
  · exact K_box4 6 (by norm_num) s.re s.im (33/64) (17/32) (14) (198488691/500000000) (26082207551/31250000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ6.2 (by norm_num)

theorem rcband_35_b6 (s : ℂ) (h1 : (17/32) ≤ s.re) (h2 : s.re ≤ (35/64)) (h3 : (139/10) ≤ s.im) (h4 : s.im ≤ (279/20)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hq := box_quad s.re s.im (17/32) (35/64) (139/10) (279/20) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 34 35 (68450121/100000000) (345977471/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (139/10) (279/20) (39535/4096) (3470760641/200000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (39535/4096) _ _ _ _ (3470760641/200000000000) cs35_0.1 cs35_0.2 hx2.1 hx2.2
  have t2 := tproj_lb (90957/100000) (415309/1000000) 2 (s.re - 1) s.im s.re s.im (68450121/100000000) (345977471/500000000) _ _ _ _ (427714733/80000000) (861025863/160000000) (821197433/64000000) (412261683/32000000) (-2668177561811/500000000000) (-3127045650407/1000000000000) (-1464072997929/250000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 34 35 (548370789/1000000000) (278932641/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (139/10) (279/20) (62661/4096) (1101829137/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (62661/4096) _ _ _ _ (1101829137/40000000000) cs35_1.1 cs35_1.2 hx3.1 hx3.2
  have t3 := tproj_lb (90957/100000) (415309/1000000) 3 (s.re - 1) s.im s.re s.im (548370789/1000000000) (278932641/500000000) _ _ _ _ (427714733/80000000) (861025863/160000000) (821197433/64000000) (412261683/32000000) (-5083926679127/1000000000000) (1189904024253/250000000000) (-45230403587/250000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ4 := rpowN_encl 4 (by norm_num) s.re 34 35 (468541907/1000000000) (239400821/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx4 := phase_boundN 4 (6931471803/5000000000) (108304247/78125000) log4_encl s.im (139/10) (279/20) (39535/2048) (3470760641/100000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc4 := trig_shift (s.im * Real.log ((4:ℕ):ℝ)) (39535/2048) _ _ _ _ (3470760641/100000000000) cs35_2.1 cs35_2.2 hx4.1 hx4.2
  have t4 := tproj_lb (90957/100000) (415309/1000000) 4 (s.re - 1) s.im s.re s.im (468541907/1000000000) (239400821/500000000) _ _ _ _ (427714733/80000000) (861025863/160000000) (821197433/64000000) (412261683/32000000) (2308883638759/500000000000) (2594685713129/500000000000) (57438193381/12500000000) hρ4 (by norm_num) hc4.1 hc4.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ5 := rpowN_encl 5 (by norm_num) s.re 34 35 (414715987/1000000000) (85055457/200000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx5 := phase_boundN 5 (8047189559/5000000000) (16094379131/10000000000) log5n_encl s.im (139/10) (279/20) (91797/4096) (2014096731/50000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc5 := trig_shift (s.im * Real.log ((5:ℕ):ℝ)) (91797/4096) _ _ _ _ (2014096731/50000000000) cs35_3.1 cs35_3.2 hx5.1 hx5.2
  have t5 := tproj_lb (90957/100000) (415309/1000000) 5 (s.re - 1) s.im s.re s.im (414715987/1000000000) (85055457/200000000) _ _ _ _ (427714733/80000000) (861025863/160000000) (821197433/64000000) (412261683/32000000) (-1282495331523/250000000000) (-5774918804533/1000000000000) (-4637606320749/1000000000000) hρ5 (by norm_num) hc5.1 hc5.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ6 := rpowN_encl 6 (by norm_num) s.re 34 35 (375360469/1000000000) (386017639/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx6 := phase_boundN 6 (8958797343/5000000000) (8958797349/5000000000) log6_encl s.im (139/10) (279/20) (25549/1024) (4484929121/100000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc6 := trig_shift (s.im * Real.log ((6:ℕ):ℝ)) (25549/1024) _ _ _ _ (4484929121/100000000000) cs35_4.1 cs35_4.2 hx6.1 hx6.2
  have t6 := tproj_lb (90957/100000) (415309/1000000) 6 ((s.re - 1)/2 + 6 + (s.re^2 - s.re - s.im^2)/(12*6)) (s.im/2 + (2*s.re*s.im - s.im)/(12*6)) s.re s.im (375360469/1000000000) (386017639/1000000000) _ _ _ _ (1418526282537/250000000000) (5711733220049/1000000000000) (5050625327719/1000000000000) (1272548762979/250000000000) (5325348022491/1000000000000) (-576168552417/500000000000) (1566383335193/1000000000000) hρ6 (by norm_num) hc6.1 hc6.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN4 5 s (by linarith) hs1 (90957/100000) (415309/1000000) (10413163017/12500000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3, t4, t5, t6]
  · exact K_box4 6 (by norm_num) s.re s.im (17/32) (35/64) (279/20) (386017639/1000000000) (10413163017/12500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ6.2 (by norm_num)

theorem rcband_35_b7 (s : ℂ) (h1 : (17/32) ≤ s.re) (h2 : s.re ≤ (35/64)) (h3 : (279/20) ≤ s.im) (h4 : s.im ≤ (559/40)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hq := box_quad s.re s.im (17/32) (35/64) (279/20) (559/40) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 34 35 (68450121/100000000) (345977471/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (279/20) (559/40) (39641/4096) (1750667211/200000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (39641/4096) _ _ _ _ (1750667211/200000000000) cs35_5.1 cs35_5.2 hx2.1 hx2.2
  have t2 := tproj_lb (180691/200000) (13389/31250) 2 (s.re - 1) s.im s.re s.im (68450121/100000000) (345977471/500000000) _ _ _ _ (888536811/160000000) (1785018481/320000000) (51189351/4000000) (102612949/8000000) (-5449154103967/1000000000000) (-3325397382523/1000000000000) (-6071594264911/1000000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 34 35 (548370789/1000000000) (278932641/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (279/20) (559/40) (31415/2048) (550050801/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (31415/2048) _ _ _ _ (550050801/40000000000) cs35_6.1 cs35_6.2 hx3.1 hx3.2
  have t3 := tproj_lb (180691/200000) (13389/31250) 3 (s.re - 1) s.im s.re s.im (548370789/1000000000) (278932641/500000000) _ _ _ _ (888536811/160000000) (1785018481/320000000) (51189351/4000000) (102612949/8000000) (-1056041055521/200000000000) (4435101297691/1000000000000) (-18858166803/40000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ4 := rpowN_encl 4 (by norm_num) s.re 34 35 (468541907/1000000000) (239400821/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx4 := phase_boundN 4 (6931471803/5000000000) (108304247/78125000) log4_encl s.im (279/20) (559/40) (39641/2048) (1750667211/100000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc4 := trig_shift (s.im * Real.log ((4:ℕ):ℝ)) (39641/2048) _ _ _ _ (1750667211/100000000000) cs35_7.1 cs35_7.2 hx4.1 hx4.2
  have t4 := tproj_lb (180691/200000) (13389/31250) 4 (s.re - 1) s.im s.re s.im (468541907/1000000000) (239400821/500000000) _ _ _ _ (888536811/160000000) (1785018481/320000000) (51189351/4000000) (102612949/8000000) (4759162504717/1000000000000) (5983084165631/1000000000000) (5033192740389/1000000000000) hρ4 (by norm_num) hc4.1 hc4.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ5 := rpowN_encl 5 (by norm_num) s.re 34 35 (414715987/1000000000) (85055457/200000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx5 := phase_boundN 5 (8047189559/5000000000) (16094379131/10000000000) log5n_encl s.im (279/20) (559/40) (23011/1024) (20215148073/1000000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc5 := trig_shift (s.im * Real.log ((5:ℕ):ℝ)) (23011/1024) _ _ _ _ (20215148073/1000000000000) cs35_8.1 cs35_8.2 hx5.1 hx5.2
  have t5 := tproj_lb (180691/200000) (13389/31250) 5 (s.re - 1) s.im s.re s.im (414715987/1000000000) (85055457/200000000) _ _ _ _ (888536811/160000000) (1785018481/320000000) (51189351/4000000) (102612949/8000000) (-632401985181/125000000000) (-3094209024309/500000000000) (-4783363220453/1000000000000) hρ5 (by norm_num) hc5.1 hc5.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ6 := rpowN_encl 6 (by norm_num) s.re 34 35 (375360469/1000000000) (386017639/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx6 := phase_boundN 6 (8958797343/5000000000) (8958797349/5000000000) log6_encl s.im (279/20) (559/40) (102471/4096) (35163447/1562500000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc6 := trig_shift (s.im * Real.log ((6:ℕ):ℝ)) (102471/4096) _ _ _ _ (35163447/1562500000) cs35_9.1 cs35_9.2 hx6.1 hx6.2
  have t6 := tproj_lb (180691/200000) (13389/31250) 6 ((s.re - 1)/2 + 6 + (s.re^2 - s.re - s.im^2)/(12*6)) (s.im/2 + (2*s.re*s.im - s.im)/(12*6)) s.re s.im (375360469/1000000000) (386017639/1000000000) _ _ _ _ (359302593703/62500000000) (5772638787231/1000000000000) (4998410351861/1000000000000) (1255677977391/250000000000) (10900828721/1953125000) (-691408146319/1000000000000) (1835443686703/1000000000000) hρ6 (by norm_num) hc6.1 hc6.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN4 5 s (by linarith) hs1 (180691/200000) (13389/31250) (1095579840403/1000000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3, t4, t5, t6]
  · exact K_box4 6 (by norm_num) s.re s.im (17/32) (35/64) (559/40) (386017639/1000000000) (1095579840403/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ6.2 (by norm_num)

theorem rcband_35_b8 (s : ℂ) (h1 : (17/32) ≤ s.re) (h2 : s.re ≤ (35/64)) (h3 : (559/40) ≤ s.im) (h4 : s.im ≤ (14)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hq := box_quad s.re s.im (17/32) (35/64) (559/40) (14) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 34 35 (68450121/100000000) (345977471/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (559/40) (14) (1241/128) (10935039/1250000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (1241/128) _ _ _ _ (10935039/1250000000) cs35_10.1 cs35_10.2 hx2.1 hx2.2
  have t2 := tproj_lb (27997/31250) (222011/500000) 2 (s.re - 1) s.im s.re s.im (68450121/100000000) (345977471/500000000) _ _ _ _ (115705049/20000000) (11620703/2000000) (2035432939/160000000) (204012661/16000000) (-176557749749/31250000000) (-3519156207231/1000000000000) (-1268907553771/200000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 34 35 (548370789/1000000000) (278932641/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (559/40) (14) (62943/4096) (13836630383/1000000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (62943/4096) _ _ _ _ (13836630383/1000000000000) cs35_11.1 cs35_11.2 hx3.1 hx3.2
  have t3 := tproj_lb (27997/31250) (222011/500000) 3 (s.re - 1) s.im s.re s.im (548370789/1000000000) (278932641/500000000) _ _ _ _ (115705049/20000000) (11620703/2000000) (2035432939/160000000) (204012661/16000000) (-5556155216533/1000000000000) (2039314920523/500000000000) (-824260110259/1000000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ4 := rpowN_encl 4 (by norm_num) s.re 34 35 (468541907/1000000000) (239400821/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx4 := phase_boundN 4 (6931471803/5000000000) (108304247/78125000) log4_encl s.im (559/40) (14) (1241/64) (10935039/625000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc4 := trig_shift (s.im * Real.log ((4:ℕ):ℝ)) (1241/64) _ _ _ _ (10935039/625000000) cs35_12.1 cs35_12.2 hx4.1 hx4.2
  have t4 := tproj_lb (27997/31250) (222011/500000) 4 (s.re - 1) s.im s.re s.im (468541907/1000000000) (239400821/500000000) _ _ _ _ (115705049/20000000) (11620703/2000000) (2035432939/160000000) (204012661/16000000) (2428828293853/500000000000) (3164817696389/500000000000) (5241715118701/1000000000000) hρ4 (by norm_num) hc4.1 hc4.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ5 := rpowN_encl 5 (by norm_num) s.re 34 35 (414715987/1000000000) (85055457/200000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx5 := phase_boundN 5 (8047189559/5000000000) (16094379131/10000000000) log5n_encl s.im (559/40) (14) (92209/4096) (806715711/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc5 := trig_shift (s.im * Real.log ((5:ℕ):ℝ)) (92209/4096) _ _ _ _ (806715711/40000000000) cs35_13.1 cs35_13.2 hx5.1 hx5.2
  have t5 := tproj_lb (27997/31250) (222011/500000) 5 (s.re - 1) s.im s.re s.im (414715987/1000000000) (85055457/200000000) _ _ _ _ (115705049/20000000) (11620703/2000000) (2035432939/160000000) (204012661/16000000) (-64464566721/12500000000) (-6601799997649/1000000000000) (-2500410426109/500000000000) hρ5 (by norm_num) hc5.1 hc5.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ6 := rpowN_encl 6 (by norm_num) s.re 34 35 (375360469/1000000000) (386017639/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx6 := phase_boundN 6 (8958797343/5000000000) (8958797349/5000000000) log6_encl s.im (559/40) (14) (102655/4096) (2241728569/100000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc6 := trig_shift (s.im * Real.log ((6:ℕ):ℝ)) (102655/4096) _ _ _ _ (2241728569/100000000000) cs35_14.1 cs35_14.2 hx6.1 hx6.2
  have t6 := tproj_lb (27997/31250) (222011/500000) 6 ((s.re - 1)/2 + 6 + (s.re^2 - s.re - s.im^2)/(12*6)) (s.im/2 + (2*s.re*s.im - s.im)/(12*6)) s.re s.im (375360469/1000000000) (386017639/1000000000) _ _ _ _ (145787207143/25000000000) (292773154357/50000000000) (4913405936173/1000000000000) (4937857515761/1000000000000) (284314095783/50000000000) (-458455153113/1000000000000) (12264496909/6250000000) hρ6 (by norm_num) hc6.1 hc6.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN4 5 s (by linarith) hs1 (27997/31250) (222011/500000) (819668342809/1000000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3, t4, t5, t6]
  · exact K_box4 6 (by norm_num) s.re s.im (17/32) (35/64) (14) (386017639/1000000000) (819668342809/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ6.2 (by norm_num)

theorem rcband_35_b9 (s : ℂ) (h1 : (35/64) ≤ s.re) (h2 : s.re ≤ (9/16)) (h3 : (139/10) ≤ s.im) (h4 : s.im ≤ (279/20)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hq := box_quad s.re s.im (35/64) (9/16) (139/10) (279/20) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 35 36 (169281943/250000000) (684501213/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (139/10) (279/20) (39535/4096) (3470760641/200000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (39535/4096) _ _ _ _ (3470760641/200000000000) cs35_0.1 cs35_0.2 hx2.1 hx2.2
  have t2 := tproj_lb (175959/200000) (475141/1000000) 2 (s.re - 1) s.im s.re s.im (169281943/250000000) (684501213/1000000000) _ _ _ _ (1985856893/320000000) (499464531/80000000) (39798479/3200000) (159852013/12800000) (-6191033797249/1000000000000) (-3031233331721/1000000000000) (-631265303639/100000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 35 36 (539037889/1000000000) (68546349/125000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (139/10) (279/20) (62661/4096) (1101829137/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (62661/4096) _ _ _ _ (1101829137/40000000000) cs35_1.1 cs35_1.2 hx3.1 hx3.2
  have t3 := tproj_lb (175959/200000) (475141/1000000) 3 (s.re - 1) s.im s.re s.im (539037889/1000000000) (68546349/125000000) _ _ _ _ (1985856893/320000000) (499464531/80000000) (39798479/3200000) (159852013/12800000) (-737272004113/125000000000) (2306698409821/500000000000) (-352267697361/500000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ4 := rpowN_encl 4 (by norm_num) s.re 35 36 (22925101/50000000) (46854191/100000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx4 := phase_boundN 4 (6931471803/5000000000) (108304247/78125000) log4_encl s.im (139/10) (279/20) (39535/2048) (3470760641/100000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc4 := trig_shift (s.im * Real.log ((4:ℕ):ℝ)) (39535/2048) _ _ _ _ (3470760641/100000000000) cs35_2.1 cs35_2.2 hx4.1 hx4.2
  have t4 := tproj_lb (175959/200000) (475141/1000000) 4 (s.re - 1) s.im s.re s.im (22925101/50000000) (46854191/100000000) _ _ _ _ (1985856893/320000000) (499464531/80000000) (39798479/3200000) (159852013/12800000) (5360012334629/1000000000000) (1005989943133/200000000000) (4763818587783/1000000000000) hρ4 (by norm_num) hc4.1 hc4.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ5 := rpowN_encl 5 (by norm_num) s.re 35 36 (40441697/100000000) (41471599/100000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx5 := phase_boundN 5 (8047189559/5000000000) (16094379131/10000000000) log5n_encl s.im (139/10) (279/20) (91797/4096) (2014096731/50000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc5 := trig_shift (s.im * Real.log ((5:ℕ):ℝ)) (91797/4096) _ _ _ _ (2014096731/50000000000) cs35_3.1 cs35_3.2 hx5.1 hx5.2
  have t5 := tproj_lb (175959/200000) (475141/1000000) 5 (s.re - 1) s.im s.re s.im (40441697/100000000) (41471599/100000000) _ _ _ _ (1985856893/320000000) (499464531/80000000) (39798479/3200000) (159852013/12800000) (-595160686149/100000000000) (-5597975957277/1000000000000) (-1197449168193/250000000000) hρ5 (by norm_num) hc5.1 hc5.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ6 := rpowN_encl 6 (by norm_num) s.re 35 36 (14599901/40000000) (46920059/125000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx6 := phase_boundN 6 (8958797343/5000000000) (8958797349/5000000000) log6_encl s.im (139/10) (279/20) (25549/1024) (4484929121/100000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc6 := trig_shift (s.im * Real.log ((6:ℕ):ℝ)) (25549/1024) _ _ _ _ (4484929121/100000000000) cs35_4.1 cs35_4.2 hx6.1 hx6.2
  have t6 := tproj_lb (175959/200000) (475141/1000000) 6 ((s.re - 1)/2 + 6 + (s.re^2 - s.re - s.im^2)/(12*6)) (s.im/2 + (2*s.re*s.im - s.im)/(12*6)) s.re s.im (14599901/40000000) (46920059/125000000) _ _ _ _ (6009322034499/1000000000000) (3024009042139/500000000000) (186409656361/40000000000) (2350266561009/500000000000) (140999023101/25000000000) (-532062000941/500000000000) (1670169151391/1000000000000) hρ6 (by norm_num) hc6.1 hc6.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN4 5 s (by linarith) hs1 (175959/200000) (475141/1000000) (166561085183/200000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3, t4, t5, t6]
  · exact K_box4 6 (by norm_num) s.re s.im (35/64) (9/16) (279/20) (46920059/125000000) (166561085183/200000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ6.2 (by norm_num)

theorem rcband_35_b10 (s : ℂ) (h1 : (35/64) ≤ s.re) (h2 : s.re ≤ (9/16)) (h3 : (279/20) ≤ s.im) (h4 : s.im ≤ (559/40)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hq := box_quad s.re s.im (35/64) (9/16) (279/20) (559/40) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 35 36 (169281943/250000000) (684501213/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (279/20) (559/40) (39641/4096) (1750667211/200000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (39641/4096) _ _ _ _ (1750667211/200000000000) cs35_5.1 cs35_5.2 hx2.1 hx2.2
  have t2 := tproj_lb (866247/1000000) (99883/200000) 2 (s.re - 1) s.im s.re s.im (169281943/250000000) (684501213/1000000000) _ _ _ _ (420756549/64000000) (21121093/3200000) (984211177/80000000) (3946271759/320000000) (-6447669412181/1000000000000) (-639437902623/200000000000) (-6601917633579/1000000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 35 36 (539037889/1000000000) (68546349/125000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (279/20) (559/40) (31415/2048) (550050801/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (31415/2048) _ _ _ _ (550050801/40000000000) cs35_6.1 cs35_6.2 hx3.1 hx3.2
  have t3 := tproj_lb (866247/1000000) (99883/200000) 3 (s.re - 1) s.im s.re s.im (539037889/1000000000) (68546349/125000000) _ _ _ _ (420756549/64000000) (21121093/3200000) (984211177/80000000) (3946271759/320000000) (-1561940505301/250000000000) (4263656583881/1000000000000) (-1088025470077/1000000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ4 := rpowN_encl 4 (by norm_num) s.re 35 36 (22925101/50000000) (46854191/100000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx4 := phase_boundN 4 (6931471803/5000000000) (108304247/78125000) log4_encl s.im (279/20) (559/40) (39641/2048) (1750667211/100000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc4 := trig_shift (s.im * Real.log ((4:ℕ):ℝ)) (39641/2048) _ _ _ _ (1750667211/100000000000) cs35_7.1 cs35_7.2 hx4.1 hx4.2
  have t4 := tproj_lb (866247/1000000) (99883/200000) 4 (s.re - 1) s.im s.re s.im (22925101/50000000) (46854191/100000000) _ _ _ _ (420756549/64000000) (21121093/3200000) (984211177/80000000) (3946271759/320000000) (1408529707791/250000000000) (1437950031039/250000000000) (522046684057/100000000000) hρ4 (by norm_num) hc4.1 hc4.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ5 := rpowN_encl 5 (by norm_num) s.re 35 36 (40441697/100000000) (41471599/100000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx5 := phase_boundN 5 (8047189559/5000000000) (16094379131/10000000000) log5n_encl s.im (279/20) (559/40) (23011/1024) (20215148073/1000000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc5 := trig_shift (s.im * Real.log ((5:ℕ):ℝ)) (23011/1024) _ _ _ _ (20215148073/1000000000000) cs35_8.1 cs35_8.2 hx5.1 hx5.2
  have t5 := tproj_lb (866247/1000000) (99883/200000) 5 (s.re - 1) s.im s.re s.im (40441697/100000000) (41471599/100000000) _ _ _ _ (420756549/64000000) (21121093/3200000) (984211177/80000000) (3946271759/320000000) (-5986278028857/1000000000000) (-5949828851071/1000000000000) (-309380898841/62500000000) hρ5 (by norm_num) hc5.1 hc5.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ6 := rpowN_encl 6 (by norm_num) s.re 35 36 (14599901/40000000) (46920059/125000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx6 := phase_boundN 6 (8958797343/5000000000) (8958797349/5000000000) log6_encl s.im (279/20) (559/40) (102471/4096) (35163447/1562500000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc6 := trig_shift (s.im * Real.log ((6:ℕ):ℝ)) (102471/4096) _ _ _ _ (35163447/1562500000) cs35_9.1 cs35_9.2 hx6.1 hx6.2
  have t6 := tproj_lb (866247/1000000) (99883/200000) 6 ((s.re - 1)/2 + 6 + (s.re^2 - s.re - s.im^2)/(12*6)) (s.im/2 + (2*s.re*s.im - s.im)/(12*6)) s.re s.im (14599901/40000000) (46920059/125000000) _ _ _ _ (6141030071007/1000000000000) (6165505639417/1000000000000) (4522096510449/1000000000000) (113674075053/25000000000) (2980988977993/500000000000) (-312959146103/500000000000) (486912142633/250000000000) hρ6 (by norm_num) hc6.1 hc6.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN4 5 s (by linarith) hs1 (866247/1000000) (99883/200000) (220479800823/200000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3, t4, t5, t6]
  · exact K_box4 6 (by norm_num) s.re s.im (35/64) (9/16) (559/40) (46920059/125000000) (220479800823/200000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ6.2 (by norm_num)

theorem rcband_35_b11 (s : ℂ) (h1 : (35/64) ≤ s.re) (h2 : s.re ≤ (9/16)) (h3 : (559/40) ≤ s.im) (h4 : s.im ≤ (14)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hq := box_quad s.re s.im (35/64) (9/16) (559/40) (14) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 35 36 (169281943/250000000) (684501213/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (559/40) (14) (1241/128) (10935039/1250000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (1241/128) _ _ _ _ (10935039/1250000000) cs35_10.1 cs35_10.2 hx2.1 hx2.2
  have t2 := tproj_lb (851309/1000000) (524473/1000000) 2 (s.re - 1) s.im s.re s.im (169281943/250000000) (684501213/1000000000) _ _ _ _ (2222003451/320000000) (111522789/16000000) (970120017/80000000) (777982581/64000000) (-6777632186821/1000000000000) (-419373823361/125000000000) (-1733948144869/250000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 35 36 (539037889/1000000000) (68546349/125000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (559/40) (14) (62943/4096) (13836630383/1000000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (62943/4096) _ _ _ _ (13836630383/1000000000000) cs35_11.1 cs35_11.2 hx3.1 hx3.2
  have t3 := tproj_lb (851309/1000000) (524473/1000000) 3 (s.re - 1) s.im s.re s.im (539037889/1000000000) (68546349/125000000) _ _ _ _ (2222003451/320000000) (111522789/16000000) (970120017/80000000) (777982581/64000000) (-6665237097367/1000000000000) (3887880926871/1000000000000) (-1523021002881/1000000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ4 := rpowN_encl 4 (by norm_num) s.re 35 36 (22925101/50000000) (46854191/100000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx4 := phase_boundN 4 (6931471803/5000000000) (108304247/78125000) log4_encl s.im (559/40) (14) (1241/64) (10935039/625000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc4 := trig_shift (s.im * Real.log ((4:ℕ):ℝ)) (1241/64) _ _ _ _ (10935039/625000000) cs35_12.1 cs35_12.2 hx4.1 hx4.2
  have t4 := tproj_lb (851309/1000000) (524473/1000000) 4 (s.re - 1) s.im s.re s.im (22925101/50000000) (46854191/100000000) _ _ _ _ (2222003451/320000000) (111522789/16000000) (970120017/80000000) (777982581/64000000) (5830412001757/1000000000000) (6033611697237/1000000000000) (1359919707829/250000000000) hρ4 (by norm_num) hc4.1 hc4.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ5 := rpowN_encl 5 (by norm_num) s.re 35 36 (40441697/100000000) (41471599/100000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx5 := phase_boundN 5 (8047189559/5000000000) (16094379131/10000000000) log5n_encl s.im (559/40) (14) (92209/4096) (806715711/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc5 := trig_shift (s.im * Real.log ((5:ℕ):ℝ)) (92209/4096) _ _ _ _ (806715711/40000000000) cs35_13.1 cs35_13.2 hx5.1 hx5.2
  have t5 := tproj_lb (851309/1000000) (524473/1000000) 5 (s.re - 1) s.im s.re s.im (40441697/100000000) (41471599/100000000) _ _ _ _ (2222003451/320000000) (111522789/16000000) (970120017/80000000) (777982581/64000000) (-6186603575019/1000000000000) (-786728960877/125000000000) (-2587918032663/500000000000) hρ5 (by norm_num) hc5.1 hc5.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ6 := rpowN_encl 6 (by norm_num) s.re 35 36 (14599901/40000000) (46920059/125000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx6 := phase_boundN 6 (8958797343/5000000000) (8958797349/5000000000) log6_encl s.im (559/40) (14) (102655/4096) (2241728569/100000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc6 := trig_shift (s.im * Real.log ((6:ℕ):ℝ)) (102655/4096) _ _ _ _ (2241728569/100000000000) cs35_14.1 cs35_14.2 hx6.1 hx6.2
  have t6 := tproj_lb (851309/1000000) (524473/1000000) 6 ((s.re - 1)/2 + 6 + (s.re^2 - s.re - s.im^2)/(12*6)) (s.im/2 + (2*s.re*s.im - s.im)/(12*6)) s.re s.im (14599901/40000000) (46920059/125000000) _ _ _ _ (6268895793311/1000000000000) (1573398990999/250000000000) (871266649111/200000000000) (4381379588973/1000000000000) (6112797802913/1000000000000) (-50848623211/125000000000) (416535819183/200000000000) hρ6 (by norm_num) hc6.1 hc6.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN4 5 s (by linarith) hs1 (851309/1000000) (524473/1000000) (831469063923/1000000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3, t4, t5, t6]
  · exact K_box4 6 (by norm_num) s.re s.im (35/64) (9/16) (14) (46920059/125000000) (831469063923/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ6.2 (by norm_num)

theorem rcband_35_b12 (s : ℂ) (h1 : (9/16) ≤ s.re) (h2 : s.re ≤ (37/64)) (h3 : (139/10) ≤ s.im) (h4 : s.im ≤ (279/20)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hq := box_quad s.re s.im (9/16) (37/64) (139/10) (279/20) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 36 37 (669833761/1000000000) (27085111/40000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (139/10) (279/20) (39535/4096) (3470760641/200000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (39535/4096) _ _ _ _ (3470760641/200000000000) cs35_0.1 cs35_0.2 hx2.1 hx2.2
  have t2 := tproj_lb (84717/100000) (531133/1000000) 2 (s.re - 1) s.im s.re s.im (669833761/1000000000) (27085111/40000000) _ _ _ _ (280484473/40000000) (1128304881/160000000) (767983023/64000000) (7712251/640000) (-1748215643533/250000000000) (-365613667527/125000000000) (-167889970733/25000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 36 37 (529863829/1000000000) (134759473/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (139/10) (279/20) (62661/4096) (1101829137/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (62661/4096) _ _ _ _ (1101829137/40000000000) cs35_1.1 cs35_1.2 hx3.1 hx3.2
  have t3 := tproj_lb (84717/100000) (531133/1000000) 3 (s.re - 1) s.im s.re s.im (529863829/1000000000) (134759473/250000000) _ _ _ _ (280484473/40000000) (1128304881/160000000) (767983023/64000000) (7712251/640000) (-666207547671/100000000000) (2225594121227/500000000000) (-297937998551/250000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ4 := rpowN_encl 4 (by norm_num) s.re 36 37 (448677267/1000000000) (458502023/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx4 := phase_boundN 4 (6931471803/5000000000) (108304247/78125000) log4_encl s.im (139/10) (279/20) (39535/2048) (3470760641/100000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc4 := trig_shift (s.im * Real.log ((4:ℕ):ℝ)) (39535/2048) _ _ _ _ (3470760641/100000000000) cs35_2.1 cs35_2.2 hx4.1 hx4.2
  have t4 := tproj_lb (84717/100000) (531133/1000000) 4 (s.re - 1) s.im s.re s.im (448677267/1000000000) (458502023/1000000000) _ _ _ _ (280484473/40000000) (1128304881/160000000) (767983023/64000000) (7712251/640000) (6056429303647/1000000000000) (4853094999151/1000000000000) (4894855548449/1000000000000) hρ4 (by norm_num) hc4.1 hc4.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ5 := rpowN_encl 5 (by norm_num) s.re 36 37 (197186859/500000000) (404416973/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx5 := phase_boundN 5 (8047189559/5000000000) (16094379131/10000000000) log5n_encl s.im (139/10) (279/20) (91797/4096) (2014096731/50000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc5 := trig_shift (s.im * Real.log ((5:ℕ):ℝ)) (91797/4096) _ _ _ _ (2014096731/50000000000) cs35_3.1 cs35_3.2 hx5.1 hx5.2
  have t5 := tproj_lb (84717/100000) (531133/1000000) 5 (s.re - 1) s.im s.re s.im (197186859/500000000) (404416973/1000000000) _ _ _ _ (280484473/40000000) (1128304881/160000000) (767983023/64000000) (7712251/640000) (-6722426373467/1000000000000) (-5401620519409/1000000000000) (-4903170344927/1000000000000) hρ5 (by norm_num) hc5.1 hc5.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ6 := rpowN_encl 6 (by norm_num) s.re 36 37 (354920681/1000000000) (45624691/125000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx6 := phase_boundN 6 (8958797343/5000000000) (8958797349/5000000000) log6_encl s.im (139/10) (279/20) (25549/1024) (4484929121/100000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc6 := trig_shift (s.im * Real.log ((6:ℕ):ℝ)) (25549/1024) _ _ _ _ (4484929121/100000000000) cs35_4.1 cs35_4.2 hx6.1 hx6.2
  have t6 := tproj_lb (84717/100000) (531133/1000000) 6 ((s.re - 1)/2 + 6 + (s.re^2 - s.re - s.im^2)/(12*6)) (s.im/2 + (2*s.re*s.im - s.im)/(12*6)) s.re s.im (354920681/1000000000) (45624691/125000000) _ _ _ _ (6309255918337/1000000000000) (396801566581/62500000000) (4260593065471/1000000000000) (1075353287339/250000000000) (2960729732481/500000000000) (-973769752371/1000000000000) (1756037402169/1000000000000) hρ6 (by norm_num) hc6.1 hc6.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN4 5 s (by linarith) hs1 (84717/100000) (531133/1000000) (852483607167/1000000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3, t4, t5, t6]
  · exact K_box4 6 (by norm_num) s.re s.im (9/16) (37/64) (279/20) (45624691/125000000) (852483607167/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ6.2 (by norm_num)

theorem rcband_35_b13 (s : ℂ) (h1 : (9/16) ≤ s.re) (h2 : s.re ≤ (37/64)) (h3 : (279/20) ≤ s.im) (h4 : s.im ≤ (559/40)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hq := box_quad s.re s.im (9/16) (37/64) (279/20) (559/40) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 36 37 (669833761/1000000000) (27085111/40000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (279/20) (559/40) (39641/4096) (1750667211/200000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (39641/4096) _ _ _ _ (1750667211/200000000000) cs35_5.1 cs35_5.2 hx2.1 hx2.2
  have t2 := tproj_lb (41271/50000) (564341/1000000) 2 (s.re - 1) s.im s.re s.im (669833761/1000000000) (27085111/40000000) _ _ _ _ (75114357/10000000) (603075313/80000000) (752172183/64000000) (188514299/16000000) (-7364070124347/1000000000000) (-3054609396631/1000000000000) (-3527388641239/500000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 36 37 (529863829/1000000000) (134759473/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (279/20) (559/40) (31415/2048) (550050801/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (31415/2048) _ _ _ _ (550050801/40000000000) cs35_6.1 cs35_6.2 hx3.1 hx3.2
  have t3 := tproj_lb (41271/50000) (564341/1000000) 3 (s.re - 1) s.im s.re s.im (529863829/1000000000) (134759473/250000000) _ _ _ _ (75114357/10000000) (603075313/80000000) (752172183/64000000) (188514299/16000000) (-445984381169/62500000000) (4073063732667/1000000000000) (-825452001303/500000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ4 := rpowN_encl 4 (by norm_num) s.re 36 37 (448677267/1000000000) (458502023/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx4 := phase_boundN 4 (6931471803/5000000000) (108304247/78125000) log4_encl s.im (279/20) (559/40) (39641/2048) (1750667211/100000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc4 := trig_shift (s.im * Real.log ((4:ℕ):ℝ)) (39641/2048) _ _ _ _ (1750667211/100000000000) cs35_7.1 cs35_7.2 hx4.1 hx4.2
  have t4 := tproj_lb (41271/50000) (564341/1000000) 4 (s.re - 1) s.im s.re s.im (448677267/1000000000) (458502023/1000000000) _ _ _ _ (75114357/10000000) (603075313/80000000) (752172183/64000000) (188514299/16000000) (201162983331/31250000000) (1373671168301/250000000000) (133839308621/25000000000) hρ4 (by norm_num) hc4.1 hc4.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ5 := rpowN_encl 5 (by norm_num) s.re 36 37 (197186859/500000000) (404416973/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx5 := phase_boundN 5 (8047189559/5000000000) (16094379131/10000000000) log5n_encl s.im (279/20) (559/40) (23011/1024) (20215148073/1000000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc5 := trig_shift (s.im * Real.log ((5:ℕ):ℝ)) (23011/1024) _ _ _ _ (20215148073/1000000000000) cs35_8.1 cs35_8.2 hx5.1 hx5.2
  have t5 := tproj_lb (41271/50000) (564341/1000000) 5 (s.re - 1) s.im s.re s.im (197186859/500000000) (404416973/1000000000) _ _ _ _ (75114357/10000000) (603075313/80000000) (752172183/64000000) (188514299/16000000) (-6837101651809/1000000000000) (-2842246767399/500000000000) (-5063945622499/1000000000000) hρ5 (by norm_num) hc5.1 hc5.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ6 := rpowN_encl 6 (by norm_num) s.re 36 37 (354920681/1000000000) (45624691/125000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx6 := phase_boundN 6 (8958797343/5000000000) (8958797349/5000000000) log6_encl s.im (279/20) (559/40) (102471/4096) (35163447/1562500000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc6 := trig_shift (s.im * Real.log ((6:ℕ):ℝ)) (102471/4096) _ _ _ _ (35163447/1562500000) cs35_9.1 cs35_9.2 hx6.1 hx6.2
  have t6 := tproj_lb (41271/50000) (564341/1000000) 6 ((s.re - 1)/2 + 6 + (s.re^2 - s.re - s.im^2)/(12*6)) (s.im/2 + (2*s.re*s.im - s.im)/(12*6)) s.re s.im (354920681/1000000000) (45624691/125000000) _ _ _ _ (6480125308723/1000000000000) (1301020860401/200000000000) (1009377351739/250000000000) (4062767687629/1000000000000) (6291186298701/1000000000000) (-559265736599/1000000000000) (2034377149339/1000000000000) hρ6 (by norm_num) hc6.1 hc6.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN4 5 s (by linarith) hs1 (41271/50000) (564341/1000000) (282439571649/250000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3, t4, t5, t6]
  · exact K_box4 6 (by norm_num) s.re s.im (9/16) (37/64) (559/40) (45624691/125000000) (282439571649/250000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ6.2 (by norm_num)

theorem rcband_35_b14 (s : ℂ) (h1 : (9/16) ≤ s.re) (h2 : s.re ≤ (37/64)) (h3 : (559/40) ≤ s.im) (h4 : s.im ≤ (14)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hq := box_quad s.re s.im (9/16) (37/64) (559/40) (14) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 36 37 (669833761/1000000000) (27085111/40000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (559/40) (14) (1241/128) (10935039/1250000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (1241/128) _ _ _ _ (10935039/1250000000) cs35_10.1 cs35_10.2 hx2.1 hx2.2
  have t2 := tproj_lb (80259/100000) (298181/500000) 2 (s.re - 1) s.im s.re s.im (669833761/1000000000) (27085111/40000000) _ _ _ _ (319321033/40000000) (256335211/32000000) (73393827/6400000) (91977347/8000000) (-486824764771/62500000000) (-1586581195663/500000000000) (-7422917506301/1000000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 36 37 (529863829/1000000000) (134759473/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (559/40) (14) (62943/4096) (13836630383/1000000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (62943/4096) _ _ _ _ (13836630383/1000000000000) cs35_11.1 cs35_11.2 hx3.1 hx3.2
  have t3 := tproj_lb (80259/100000) (298181/500000) 3 (s.re - 1) s.im s.re s.im (529863829/1000000000) (134759473/250000000) _ _ _ _ (319321033/40000000) (256335211/32000000) (73393827/6400000) (91977347/8000000) (-306401045569/40000000000) (3676690192233/1000000000000) (-429433802399/200000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ4 := rpowN_encl 4 (by norm_num) s.re 36 37 (448677267/1000000000) (458502023/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx4 := phase_boundN 4 (6931471803/5000000000) (108304247/78125000) log4_encl s.im (559/40) (14) (1241/64) (10935039/625000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc4 := trig_shift (s.im * Real.log ((4:ℕ):ℝ)) (1241/64) _ _ _ _ (10935039/625000000) cs35_12.1 cs35_12.2 hx4.1 hx4.2
  have t4 := tproj_lb (80259/100000) (298181/500000) 4 (s.re - 1) s.im s.re s.im (448677267/1000000000) (458502023/1000000000) _ _ _ _ (319321033/40000000) (256335211/32000000) (73393827/6400000) (91977347/8000000) (837880419303/125000000000) (713233036461/125000000000) (695949346139/125000000000) hρ4 (by norm_num) hc4.1 hc4.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ5 := rpowN_encl 5 (by norm_num) s.re 36 37 (197186859/500000000) (404416973/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx5 := phase_boundN 5 (8047189559/5000000000) (16094379131/10000000000) log5n_encl s.im (559/40) (14) (92209/4096) (806715711/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc5 := trig_shift (s.im * Real.log ((5:ℕ):ℝ)) (92209/4096) _ _ _ _ (806715711/40000000000) cs35_13.1 cs35_13.2 hx5.1 hx5.2
  have t5 := tproj_lb (80259/100000) (298181/500000) 5 (s.re - 1) s.im s.re s.im (197186859/500000000) (404416973/1000000000) _ _ _ _ (319321033/40000000) (256335211/32000000) (73393827/6400000) (91977347/8000000) (-7109956390957/1000000000000) (-1488182268277/250000000000) (-5282771714629/1000000000000) hρ5 (by norm_num) hc5.1 hc5.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ6 := rpowN_encl 6 (by norm_num) s.re 36 37 (354920681/1000000000) (45624691/125000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx6 := phase_boundN 6 (8958797343/5000000000) (8958797349/5000000000) log6_encl s.im (559/40) (14) (102655/4096) (2241728569/100000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc6 := trig_shift (s.im * Real.log ((6:ℕ):ℝ)) (102655/4096) _ _ _ _ (2241728569/100000000000) cs35_14.1 cs35_14.2 hx6.1 hx6.2
  have t6 := tproj_lb (80259/100000) (298181/500000) 6 ((s.re - 1)/2 + 6 + (s.re^2 - s.re - s.im^2)/(12*6)) (s.im/2 + (2*s.re*s.im - s.im)/(12*6)) s.re s.im (354920681/1000000000) (45624691/125000000) _ _ _ _ (3316975188791/500000000000) (1331829046533/200000000000) (1897425272241/500000000000) (3820264667861/1000000000000) (6468762383319/1000000000000) (-354692296739/1000000000000) (217000991881/100000000000) hρ6 (by norm_num) hc6.1 hc6.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN4 5 s (by linarith) hs1 (80259/100000) (298181/500000) (867772279997/1000000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3, t4, t5, t6]
  · exact K_box4 6 (by norm_num) s.re s.im (9/16) (37/64) (14) (45624691/125000000) (867772279997/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ6.2 (by norm_num)

theorem rcband_35_b15 (s : ℂ) (h1 : (37/64) ≤ s.re) (h2 : s.re ≤ (19/32)) (h3 : (139/10) ≤ s.im) (h4 : s.im ≤ (279/20)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hq := box_quad s.re s.im (37/64) (19/32) (139/10) (279/20) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 37 38 (8282729/12500000) (167458441/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (139/10) (279/20) (39535/4096) (3470760641/200000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (39535/4096) _ _ _ _ (3470760641/200000000000) cs35_0.1 cs35_0.2 hx2.1 hx2.2
  have t2 := tproj_lb (40623/50000) (116569/200000) 2 (s.re - 1) s.im s.re s.im (8282729/12500000) (167458441/250000000) _ _ _ _ (124140623/16000000) (62405007/8000000) (368959193/32000000) (741101103/64000000) (-7735314191001/1000000000000) (-2810662591517/1000000000000) (-7064051323291/1000000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 37 38 (104169181/200000000) (66232979/125000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (139/10) (279/20) (62661/4096) (1101829137/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (62661/4096) _ _ _ _ (1101829137/40000000000) cs35_1.1 cs35_1.2 hx3.1 hx3.2
  have t3 := tproj_lb (40623/50000) (116569/200000) 3 (s.re - 1) s.im s.re s.im (104169181/200000000) (66232979/125000000) _ _ _ _ (124140623/16000000) (62405007/8000000) (368959193/32000000) (741101103/64000000) (-7369406509881/1000000000000) (4276935225499/1000000000000) (-1638588685093/1000000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ4 := rpowN_encl 4 (by norm_num) s.re 37 38 (439063039/1000000000) (44867727/100000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx4 := phase_boundN 4 (6931471803/5000000000) (108304247/78125000) log4_encl s.im (139/10) (279/20) (39535/2048) (3470760641/100000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc4 := trig_shift (s.im * Real.log ((4:ℕ):ℝ)) (39535/2048) _ _ _ _ (3470760641/100000000000) cs35_2.1 cs35_2.2 hx4.1 hx4.2
  have t4 := tproj_lb (40623/50000) (116569/200000) 4 (s.re - 1) s.im s.re s.im (439063039/1000000000) (44867727/100000000) _ _ _ _ (124140623/16000000) (62405007/8000000) (368959193/32000000) (741101103/64000000) (209416925023/31250000000) (466310832613/100000000000) (4989709921453/1000000000000) hρ4 (by norm_num) hc4.1 hc4.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ5 := rpowN_encl 5 (by norm_num) s.re 37 38 (384579879/1000000000) (394373721/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx5 := phase_boundN 5 (8047189559/5000000000) (16094379131/10000000000) log5n_encl s.im (139/10) (279/20) (91797/4096) (2014096731/50000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc5 := trig_shift (s.im * Real.log ((5:ℕ):ℝ)) (91797/4096) _ _ _ _ (2014096731/50000000000) cs35_3.1 cs35_3.2 hx5.1 hx5.2
  have t5 := tproj_lb (40623/50000) (116569/200000) 5 (s.re - 1) s.im s.re s.im (384579879/1000000000) (394373721/1000000000) _ _ _ _ (124140623/16000000) (62405007/8000000) (368959193/32000000) (741101103/64000000) (-7436165028753/1000000000000) (-2595316804991/500000000000) (-1244919390869/250000000000) hρ5 (by norm_num) hc5.1 hc5.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ6 := rpowN_encl 6 (by norm_num) s.re 37 38 (345122039/1000000000) (88730171/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx6 := phase_boundN 6 (8958797343/5000000000) (8958797349/5000000000) log6_encl s.im (139/10) (279/20) (25549/1024) (4484929121/100000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc6 := trig_shift (s.im * Real.log ((6:ℕ):ℝ)) (25549/1024) _ _ _ _ (4484929121/100000000000) cs35_4.1 cs35_4.2 hx6.1 hx6.2
  have t6 := tproj_lb (40623/50000) (116569/200000) 6 ((s.re - 1)/2 + 6 + (s.re^2 - s.re - s.im^2)/(12*6)) (s.im/2 + (2*s.re*s.im - s.im)/(12*6)) s.re s.im (345122039/1000000000) (88730171/250000000) _ _ _ _ (657305673537/100000000000) (6613310897429/1000000000000) (771685235351/200000000000) (1949796313083/500000000000) (1542261461699/250000000000) (-176560828457/200000000000) (1824398515707/1000000000000) hρ6 (by norm_num) hc6.1 hc6.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN4 5 s (by linarith) hs1 (40623/50000) (116569/200000) (2226449507/2500000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3, t4, t5, t6]
  · exact K_box4 6 (by norm_num) s.re s.im (37/64) (19/32) (279/20) (88730171/250000000) (2226449507/2500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ6.2 (by norm_num)

theorem rcband_35_b16 (s : ℂ) (h1 : (37/64) ≤ s.re) (h2 : s.re ≤ (19/32)) (h3 : (279/20) ≤ s.im) (h4 : s.im ≤ (559/40)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hq := box_quad s.re s.im (37/64) (19/32) (279/20) (559/40) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 37 38 (8282729/12500000) (167458441/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (279/20) (559/40) (39641/4096) (1750667211/200000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (39641/4096) _ _ _ _ (1750667211/200000000000) cs35_5.1 cs35_5.2 hx2.1 hx2.2
  have t2 := tproj_lb (195583/250000) (6227/10000) 2 (s.re - 1) s.im s.re s.im (8282729/12500000) (167458441/250000000) _ _ _ _ (133705899/16000000) (67075281/8000000) (446660131/40000000) (895663301/80000000) (-1023808847433/125000000000) (-1451296559447/500000000000) (-743050874533/100000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 37 38 (104169181/200000000) (66232979/125000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (279/20) (559/40) (31415/2048) (550050801/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (31415/2048) _ _ _ _ (550050801/40000000000) cs35_6.1 cs35_6.2 hx3.1 hx3.2
  have t3 := tproj_lb (195583/250000) (6227/10000) 3 (s.re - 1) s.im s.re s.im (104169181/200000000) (66232979/125000000) _ _ _ _ (133705899/16000000) (67075281/8000000) (446660131/40000000) (895663301/80000000) (-7936528534643/1000000000000) (1934956087473/500000000000) (-2154752927623/1000000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ4 := rpowN_encl 4 (by norm_num) s.re 37 38 (439063039/1000000000) (44867727/100000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx4 := phase_boundN 4 (6931471803/5000000000) (108304247/78125000) log4_encl s.im (279/20) (559/40) (39641/2048) (1750667211/100000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc4 := trig_shift (s.im * Real.log ((4:ℕ):ℝ)) (39641/2048) _ _ _ _ (1750667211/100000000000) cs35_7.1 cs35_7.2 hx4.1 hx4.2
  have t4 := tproj_lb (195583/250000) (6227/10000) 4 (s.re - 1) s.im s.re s.im (439063039/1000000000) (44867727/100000000) _ _ _ _ (133705899/16000000) (67075281/8000000) (446660131/40000000) (895663301/80000000) (7161527730789/1000000000000) (5220627151933/1000000000000) (339784159511/62500000000) hρ4 (by norm_num) hc4.1 hc4.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ5 := rpowN_encl 5 (by norm_num) s.re 37 38 (384579879/1000000000) (394373721/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx5 := phase_boundN 5 (8047189559/5000000000) (16094379131/10000000000) log5n_encl s.im (279/20) (559/40) (23011/1024) (20215148073/1000000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc5 := trig_shift (s.im * Real.log ((5:ℕ):ℝ)) (23011/1024) _ _ _ _ (20215148073/1000000000000) cs35_8.1 cs35_8.2 hx5.1 hx5.2
  have t5 := tproj_lb (195583/250000) (6227/10000) 5 (s.re - 1) s.im s.re s.im (384579879/1000000000) (394373721/1000000000) _ _ _ _ (133705899/16000000) (67075281/8000000) (446660131/40000000) (895663301/80000000) (-1901091392049/250000000000) (-2700798969043/500000000000) (-5129210223163/1000000000000) hρ5 (by norm_num) hc5.1 hc5.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ6 := rpowN_encl 6 (by norm_num) s.re 37 38 (345122039/1000000000) (88730171/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx6 := phase_boundN 6 (8958797343/5000000000) (8958797349/5000000000) log6_encl s.im (279/20) (559/40) (102471/4096) (35163447/1562500000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc6 := trig_shift (s.im * Real.log ((6:ℕ):ℝ)) (102471/4096) _ _ _ _ (35163447/1562500000) cs35_9.1 cs35_9.2 hx6.1 hx6.2
  have t6 := tproj_lb (195583/250000) (6227/10000) 6 ((s.re - 1)/2 + 6 + (s.re^2 - s.re - s.im^2)/(12*6)) (s.im/2 + (2*s.re*s.im - s.im)/(12*6)) s.re s.im (345122039/1000000000) (88730171/250000000) _ _ _ _ (3383210080377/500000000000) (6791741486509/1000000000000) (14223451999/4000000000) (1790677870119/500000000000) (1642283435063/250000000000) (-3943970633/8000000000) (524252233143/250000000000) hρ6 (by norm_num) hc6.1 hc6.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN4 5 s (by linarith) hs1 (195583/250000) (6227/10000) (293925569033/250000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3, t4, t5, t6]
  · exact K_box4 6 (by norm_num) s.re s.im (37/64) (19/32) (559/40) (88730171/250000000) (293925569033/250000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ6.2 (by norm_num)

theorem rcband_35_b17 (s : ℂ) (h1 : (37/64) ≤ s.re) (h2 : s.re ≤ (19/32)) (h3 : (559/40) ≤ s.im) (h4 : s.im ≤ (14)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hq := box_quad s.re s.im (37/64) (19/32) (559/40) (14) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 37 38 (8282729/12500000) (167458441/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (559/40) (14) (1241/128) (10935039/1250000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (1241/128) _ _ _ _ (10935039/1250000000) cs35_10.1 cs35_10.2 hx2.1 hx2.2
  have t2 := tproj_lb (375907/500000) (659223/1000000) 2 (s.re - 1) s.im s.re s.im (8282729/12500000) (167458441/250000000) _ _ _ _ (1423275183/160000000) (142779161/16000000) (1723905599/160000000) (138284873/12800000) (-54232449141/6250000000) (-2981714877393/1000000000000) (-1952382346437/250000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 37 38 (104169181/200000000) (66232979/125000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (559/40) (14) (62943/4096) (13836630383/1000000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (62943/4096) _ _ _ _ (13836630383/1000000000000) cs35_11.1 cs35_11.2 hx3.1 hx3.2
  have t3 := tproj_lb (375907/500000) (659223/1000000) 3 (s.re - 1) s.im s.re s.im (104169181/200000000) (66232979/125000000) _ _ _ _ (1423275183/160000000) (142779161/16000000) (1723905599/160000000) (138284873/12800000) (-4266647961199/500000000000) (345438686999/100000000000) (-2691130212889/1000000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ4 := rpowN_encl 4 (by norm_num) s.re 37 38 (439063039/1000000000) (44867727/100000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx4 := phase_boundN 4 (6931471803/5000000000) (108304247/78125000) log4_encl s.im (559/40) (14) (1241/64) (10935039/625000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc4 := trig_shift (s.im * Real.log ((4:ℕ):ℝ)) (1241/64) _ _ _ _ (10935039/625000000) cs35_12.1 cs35_12.2 hx4.1 hx4.2
  have t4 := tproj_lb (375907/500000) (659223/1000000) 4 (s.re - 1) s.im s.re s.im (439063039/1000000000) (44867727/100000000) _ _ _ _ (1423275183/160000000) (142779161/16000000) (1723905599/160000000) (138284873/12800000) (746918795741/100000000000) (5360871234893/1000000000000) (2816602389761/500000000000) hρ4 (by norm_num) hc4.1 hc4.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ5 := rpowN_encl 5 (by norm_num) s.re 37 38 (384579879/1000000000) (394373721/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx5 := phase_boundN 5 (8047189559/5000000000) (16094379131/10000000000) log5n_encl s.im (559/40) (14) (92209/4096) (806715711/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc5 := trig_shift (s.im * Real.log ((5:ℕ):ℝ)) (92209/4096) _ _ _ _ (806715711/40000000000) cs35_13.1 cs35_13.2 hx5.1 hx5.2
  have t5 := tproj_lb (375907/500000) (659223/1000000) 5 (s.re - 1) s.im s.re s.im (384579879/1000000000) (394373721/1000000000) _ _ _ _ (1423275183/160000000) (142779161/16000000) (1723905599/160000000) (138284873/12800000) (-792051629807/100000000000) (-174799406017/31250000000) (-666200604307/125000000000) hρ5 (by norm_num) hc5.1 hc5.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ6 := rpowN_encl 6 (by norm_num) s.re 37 38 (345122039/1000000000) (88730171/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx6 := phase_boundN 6 (8958797343/5000000000) (8958797349/5000000000) log6_encl s.im (559/40) (14) (102655/4096) (2241728569/100000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc6 := trig_shift (s.im * Real.log ((6:ℕ):ℝ)) (102655/4096) _ _ _ _ (2241728569/100000000000) cs35_14.1 cs35_14.2 hx6.1 hx6.2
  have t6 := tproj_lb (375907/500000) (659223/1000000) 6 ((s.re - 1)/2 + 6 + (s.re^2 - s.re - s.im^2)/(12*6)) (s.im/2 + (2*s.re*s.im - s.im)/(12*6)) s.re s.im (345122039/1000000000) (88730171/250000000) _ _ _ _ (6929460147307/1000000000000) (3477473130427/500000000000) (3245024386649/1000000000000) (204413082669/62500000000) (675691384263/100000000000) (-303659571591/1000000000000) (1113580136103/500000000000) hρ6 (by norm_num) hc6.1 hc6.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN4 5 s (by linarith) hs1 (375907/500000) (659223/1000000) (185114102477/200000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3, t4, t5, t6]
  · exact K_box4 6 (by norm_num) s.re s.im (37/64) (19/32) (14) (88730171/250000000) (185114102477/200000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ6.2 (by norm_num)

theorem rcband_35_b18 (s : ℂ) (h1 : (19/32) ≤ s.re) (h2 : s.re ≤ (39/64)) (h3 : (139/10) ≤ s.im) (h4 : s.im ≤ (279/20)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hq := box_quad s.re s.im (19/32) (39/64) (139/10) (279/20) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 38 39 (163870151/250000000) (662618323/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (139/10) (279/20) (39535/4096) (3470760641/200000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (39535/4096) _ _ _ _ (3470760641/200000000000) cs35_0.1 cs35_0.2 hx2.1 hx2.2
  have t2 := tproj_lb (194107/250000) (630047/1000000) 2 (s.re - 1) s.im s.re s.im (163870151/250000000) (662618323/1000000000) _ _ _ _ (337689177/40000000) (678869077/80000000) (3532307619/320000000) (1773940351/160000000) (-8414814543887/1000000000000) (-1345551305741/500000000000) (-1839746050217/250000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 38 39 (25599073/50000000) (130211477/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (139/10) (279/20) (62661/4096) (1101829137/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (62661/4096) _ _ _ _ (1101829137/40000000000) cs35_1.1 cs35_1.2 hx3.1 hx3.2
  have t3 := tproj_lb (194107/250000) (630047/1000000) 3 (s.re - 1) s.im s.re s.im (25599073/50000000) (130211477/250000000) _ _ _ _ (337689177/40000000) (678869077/80000000) (3532307619/320000000) (1773940351/160000000) (-801676409619/100000000000) (4094612946261/1000000000000) (-2042836376999/1000000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ4 := rpowN_encl 4 (by norm_num) s.re 38 39 (429654823/1000000000) (219531521/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx4 := phase_boundN 4 (6931471803/5000000000) (108304247/78125000) log4_encl s.im (139/10) (279/20) (39535/2048) (3470760641/100000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc4 := trig_shift (s.im * Real.log ((4:ℕ):ℝ)) (39535/2048) _ _ _ _ (3470760641/100000000000) cs35_2.1 cs35_2.2 hx4.1 hx4.2
  have t4 := tproj_lb (194107/250000) (630047/1000000) 4 (s.re - 1) s.im s.re s.im (429654823/1000000000) (219531521/500000000) _ _ _ _ (337689177/40000000) (678869077/80000000) (3532307619/320000000) (1773940351/160000000) (3645817904343/500000000000) (2232161900437/500000000000) (126275118631/25000000000) hρ4 (by norm_num) hc4.1 hc4.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ5 := rpowN_encl 5 (by norm_num) s.re 38 39 (375029259/1000000000) (192289941/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx5 := phase_boundN 5 (8047189559/5000000000) (16094379131/10000000000) log5n_encl s.im (139/10) (279/20) (91797/4096) (2014096731/50000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc5 := trig_shift (s.im * Real.log ((5:ℕ):ℝ)) (91797/4096) _ _ _ _ (2014096731/50000000000) cs35_3.1 cs35_3.2 hx5.1 hx5.2
  have t5 := tproj_lb (194107/250000) (630047/1000000) 5 (s.re - 1) s.im s.re s.im (375029259/1000000000) (192289941/500000000) _ _ _ _ (337689177/40000000) (678869077/80000000) (3532307619/320000000) (1773940351/160000000) (-8089386945329/1000000000000) (-4969834410301/1000000000000) (-5022313807961/1000000000000) hρ5 (by norm_num) hc5.1 hc5.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ6 := rpowN_encl 6 (by norm_num) s.re 38 39 (335593917/1000000000) (172561021/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx6 := phase_boundN 6 (8958797343/5000000000) (8958797349/5000000000) log6_encl s.im (139/10) (279/20) (25549/1024) (4484929121/100000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc6 := trig_shift (s.im * Real.log ((6:ℕ):ℝ)) (25549/1024) _ _ _ _ (4484929121/100000000000) cs35_4.1 cs35_4.2 hx6.1 hx6.2
  have t6 := tproj_lb (194107/250000) (630047/1000000) 6 ((s.re - 1)/2 + 6 + (s.re^2 - s.re - s.im^2)/(12*6)) (s.im/2 + (2*s.re*s.im - s.im)/(12*6)) s.re s.im (335593917/1000000000) (172561021/500000000) _ _ _ _ (1360269729161/200000000000) (213816031203/31250000000) (691970066803/200000000000) (3501198459567/1000000000000) (398956616621/62500000000) (-24769193857/31250000000) (1876202113761/1000000000000) hρ6 (by norm_num) hc6.1 hc6.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN4 5 s (by linarith) hs1 (194107/250000) (630047/1000000) (945301898173/1000000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3, t4, t5, t6]
  · exact K_box4 6 (by norm_num) s.re s.im (19/32) (39/64) (279/20) (172561021/500000000) (945301898173/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ6.2 (by norm_num)

theorem rcband_35_b19 (s : ℂ) (h1 : (19/32) ≤ s.re) (h2 : s.re ≤ (39/64)) (h3 : (279/20) ≤ s.im) (h4 : s.im ≤ (559/40)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hq := box_quad s.re s.im (19/32) (39/64) (279/20) (559/40) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 38 39 (163870151/250000000) (662618323/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (279/20) (559/40) (39641/4096) (1750667211/200000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (39641/4096) _ _ _ _ (1750667211/200000000000) cs35_5.1 cs35_5.2 hx2.1 hx2.2
  have t2 := tproj_lb (369123/500000) (337191/500000) 2 (s.re - 1) s.im s.re s.im (163870151/250000000) (662618323/1000000000) _ _ _ _ (728617317/80000000) (1461777777/160000000) (1689913947/160000000) (847276443/80000000) (-8924784205219/1000000000000) (-343223113321/125000000000) (-1933283233327/250000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 38 39 (25599073/50000000) (130211477/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (279/20) (559/40) (31415/2048) (550050801/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (31415/2048) _ _ _ _ (550050801/40000000000) cs35_6.1 cs35_6.2 hx3.1 hx3.2
  have t3 := tproj_lb (369123/500000) (337191/500000) 3 (s.re - 1) s.im s.re s.im (25599073/50000000) (130211477/250000000) _ _ _ _ (728617317/80000000) (1461777777/160000000) (1689913947/160000000) (847276443/80000000) (-1729614973729/200000000000) (457549970899/125000000000) (-1298905083513/500000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ4 := rpowN_encl 4 (by norm_num) s.re 38 39 (429654823/1000000000) (219531521/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx4 := phase_boundN 4 (6931471803/5000000000) (108304247/78125000) log4_encl s.im (279/20) (559/40) (39641/2048) (1750667211/100000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc4 := trig_shift (s.im * Real.log ((4:ℕ):ℝ)) (39641/2048) _ _ _ _ (1750667211/100000000000) cs35_7.1 cs35_7.2 hx4.1 hx4.2
  have t4 := tproj_lb (369123/500000) (337191/500000) 4 (s.re - 1) s.im s.re s.im (429654823/1000000000) (219531521/500000000) _ _ _ _ (728617317/80000000) (1461777777/160000000) (1689913947/160000000) (847276443/80000000) (7805210031651/1000000000000) (1234497163479/250000000000) (5475176775701/1000000000000) hρ4 (by norm_num) hc4.1 hc4.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ5 := rpowN_encl 5 (by norm_num) s.re 38 39 (375029259/1000000000) (192289941/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx5 := phase_boundN 5 (8047189559/5000000000) (16094379131/10000000000) log5n_encl s.im (279/20) (559/40) (23011/1024) (20215148073/1000000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc5 := trig_shift (s.im * Real.log ((5:ℕ):ℝ)) (23011/1024) _ _ _ _ (20215148073/1000000000000) cs35_8.1 cs35_8.2 hx5.1 hx5.2
  have t5 := tproj_lb (369123/500000) (337191/500000) 5 (s.re - 1) s.im s.re s.im (375029259/1000000000) (192289941/500000000) _ _ _ _ (728617317/80000000) (1461777777/160000000) (1689913947/160000000) (847276443/80000000) (-8286131962513/1000000000000) (-638723095273/125000000000) (-2575900036633/500000000000) hρ5 (by norm_num) hc5.1 hc5.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ6 := rpowN_encl 6 (by norm_num) s.re 38 39 (335593917/1000000000) (172561021/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx6 := phase_boundN 6 (8958797343/5000000000) (8958797349/5000000000) log6_encl s.im (279/20) (559/40) (102471/4096) (35163447/1562500000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc6 := trig_shift (s.im * Real.log ((6:ℕ):ℝ)) (102471/4096) _ _ _ _ (35163447/1562500000) cs35_9.1 cs35_9.2 hx6.1 hx6.2
  have t6 := tproj_lb (369123/500000) (337191/500000) 6 ((s.re - 1)/2 + 6 + (s.re^2 - s.re - s.im^2)/(12*6)) (s.im/2 + (2*s.re*s.im - s.im)/(12*6)) s.re s.im (335593917/1000000000) (172561021/500000000) _ _ _ _ (7002861345211/1000000000000) (1757095942759/250000000000) (3086465831467/1000000000000) (124482283803/40000000000) (33993405411/5000000000) (-10709859863/25000000000) (2137829461931/1000000000000) hρ6 (by norm_num) hc6.1 hc6.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN4 5 s (by linarith) hs1 (369123/500000) (337191/500000) (309494881633/250000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3, t4, t5, t6]
  · exact K_box4 6 (by norm_num) s.re s.im (19/32) (39/64) (559/40) (172561021/500000000) (309494881633/250000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ6.2 (by norm_num)

theorem rcband_35_b20 (s : ℂ) (h1 : (19/32) ≤ s.re) (h2 : s.re ≤ (39/64)) (h3 : (559/40) ≤ s.im) (h4 : s.im ≤ (14)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hq := box_quad s.re s.im (19/32) (39/64) (559/40) (14) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 38 39 (163870151/250000000) (662618323/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (559/40) (14) (1241/128) (10935039/1250000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (1241/128) _ _ _ _ (10935039/1250000000) cs35_10.1 cs35_10.2 hx2.1 hx2.2
  have t2 := tproj_lb (700769/1000000) (713247/1000000) 2 (s.re - 1) s.im s.re s.im (163870151/250000000) (662618323/1000000000) _ _ _ _ (1549270307/160000000) (621550087/64000000) (3222994843/320000000) (323216723/32000000) (-2360861574317/250000000000) (-2787694968173/1000000000000) (-8104578313683/1000000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 38 39 (25599073/50000000) (130211477/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (559/40) (14) (62943/4096) (13836630383/1000000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (62943/4096) _ _ _ _ (13836630383/1000000000000) cs35_11.1 cs35_11.2 hx3.1 hx3.2
  have t3 := tproj_lb (700769/1000000) (713247/1000000) 3 (s.re - 1) s.im s.re s.im (25599073/50000000) (130211477/250000000) _ _ _ _ (1549270307/160000000) (621550087/64000000) (3222994843/320000000) (323216723/32000000) (-232171084431/25000000000) (201821359051/62500000000) (-3155129107133/1000000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ4 := rpowN_encl 4 (by norm_num) s.re 38 39 (429654823/1000000000) (219531521/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx4 := phase_boundN 4 (6931471803/5000000000) (108304247/78125000) log4_encl s.im (559/40) (14) (1241/64) (10935039/625000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc4 := trig_shift (s.im * Real.log ((4:ℕ):ℝ)) (1241/64) _ _ _ _ (10935039/625000000) cs35_12.1 cs35_12.2 hx4.1 hx4.2
  have t4 := tproj_lb (700769/1000000) (713247/1000000) 4 (s.re - 1) s.im s.re s.im (429654823/1000000000) (219531521/500000000) _ _ _ _ (1549270307/160000000) (621550087/64000000) (3222994843/320000000) (323216723/32000000) (2032599046557/250000000000) (5011312787101/1000000000000) (5646398642853/1000000000000) hρ4 (by norm_num) hc4.1 hc4.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ5 := rpowN_encl 5 (by norm_num) s.re 38 39 (375029259/1000000000) (192289941/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx5 := phase_boundN 5 (8047189559/5000000000) (16094379131/10000000000) log5n_encl s.im (559/40) (14) (92209/4096) (806715711/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc5 := trig_shift (s.im * Real.log ((5:ℕ):ℝ)) (92209/4096) _ _ _ _ (806715711/40000000000) cs35_13.1 cs35_13.2 hx5.1 hx5.2
  have t5 := tproj_lb (700769/1000000) (713247/1000000) 5 (s.re - 1) s.im s.re s.im (375029259/1000000000) (192289941/500000000) _ _ _ _ (1549270307/160000000) (621550087/64000000) (3222994843/320000000) (323216723/32000000) (-4309975594189/500000000000) (-2614803599299/500000000000) (-665782691277/125000000000) hρ5 (by norm_num) hc5.1 hc5.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ6 := rpowN_encl 6 (by norm_num) s.re 38 39 (335593917/1000000000) (172561021/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx6 := phase_boundN 6 (8958797343/5000000000) (8958797349/5000000000) log6_encl s.im (559/40) (14) (102655/4096) (2241728569/100000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc6 := trig_shift (s.im * Real.log ((6:ℕ):ℝ)) (102655/4096) _ _ _ _ (2241728569/100000000000) cs35_14.1 cs35_14.2 hx6.1 hx6.2
  have t6 := tproj_lb (700769/1000000) (713247/1000000) 6 ((s.re - 1)/2 + 6 + (s.re^2 - s.re - s.im^2)/(12*6)) (s.im/2 + (2*s.re*s.im - s.im)/(12*6)) s.re s.im (335593917/1000000000) (172561021/500000000) _ _ _ _ (143240888877/20000000000) (3593826515051/500000000000) (1359498706537/500000000000) (548918526153/200000000000) (6983706697987/1000000000000) (-25482157611/100000000000) (2258172915093/1000000000000) hρ6 (by norm_num) hc6.1 hc6.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN4 5 s (by linarith) hs1 (700769/1000000) (713247/1000000) (15649094151/15625000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3, t4, t5, t6]
  · exact K_box4 6 (by norm_num) s.re s.im (19/32) (39/64) (14) (172561021/500000000) (15649094151/15625000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ6.2 (by norm_num)

theorem rcband_35_b21 (s : ℂ) (h1 : (39/64) ≤ s.re) (h2 : s.re ≤ (5/8)) (h3 : (139/10) ≤ s.im) (h4 : s.im ≤ (279/20)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hq := box_quad s.re s.im (39/64) (5/8) (139/10) (279/20) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 39 40 (10131559/15625000) (655480607/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (139/10) (279/20) (39535/4096) (3470760641/200000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (39535/4096) _ _ _ _ (3470760641/200000000000) cs35_0.1 cs35_0.2 hx2.1 hx2.2
  have t2 := tproj_lb (369891/500000) (672697/1000000) 2 (s.re - 1) s.im s.re s.im (10131559/15625000) (655480607/1000000000) _ _ _ _ (1449841753/160000000) (91067049/10000000) (421409247/40000000) (3386473973/320000000) (-9030457911331/1000000000000) (-1284337005373/500000000000) (-7603006032957/1000000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 39 40 (503267881/1000000000) (511981463/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (139/10) (279/20) (62661/4096) (1101829137/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (62661/4096) _ _ _ _ (1101829137/40000000000) cs35_1.1 cs35_1.2 hx3.1 hx3.2
  have t3 := tproj_lb (369891/500000) (672697/1000000) 3 (s.re - 1) s.im s.re s.im (503267881/1000000000) (511981463/1000000000) _ _ _ _ (1449841753/160000000) (91067049/10000000) (421409247/40000000) (3386473973/320000000) (-4301642679/500000000) (488493060219/125000000000) (-1201963745553/500000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ4 := rpowN_encl 4 (by norm_num) s.re 39 40 (210224103/500000000) (214827413/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx4 := phase_boundN 4 (6931471803/5000000000) (108304247/78125000) log4_encl s.im (139/10) (279/20) (39535/2048) (3470760641/100000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc4 := trig_shift (s.im * Real.log ((4:ℕ):ℝ)) (39535/2048) _ _ _ _ (3470760641/100000000000) cs35_2.1 cs35_2.2 hx4.1 hx4.2
  have t4 := tproj_lb (369891/500000) (672697/1000000) 4 (s.re - 1) s.im s.re s.im (210224103/500000000) (214827413/500000000) _ _ _ _ (1449841753/160000000) (91067049/10000000) (421409247/40000000) (3386473973/320000000) (782651530101/100000000000) (106520016613/25000000000) (2541045156531/500000000000) hρ4 (by norm_num) hc4.1 hc4.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ5 := rpowN_encl 5 (by norm_num) s.re 39 40 (182857909/500000000) (187514631/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx5 := phase_boundN 5 (8047189559/5000000000) (16094379131/10000000000) log5n_encl s.im (139/10) (279/20) (91797/4096) (2014096731/50000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc5 := trig_shift (s.im * Real.log ((5:ℕ):ℝ)) (91797/4096) _ _ _ _ (2014096731/50000000000) cs35_3.1 cs35_3.2 hx5.1 hx5.2
  have t5 := tproj_lb (369891/500000) (672697/1000000) 5 (s.re - 1) s.im s.re s.im (182857909/500000000) (187514631/500000000) _ _ _ _ (1449841753/160000000) (91067049/10000000) (421409247/40000000) (3386473973/320000000) (-4340610714429/500000000000) (-4743737541997/1000000000000) (-5034752455221/1000000000000) hρ5 (by norm_num) hc5.1 hc5.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ6 := rpowN_encl 6 (by norm_num) s.re 39 40 (326328847/1000000000) (1048731/3125000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx6 := phase_boundN 6 (8958797343/5000000000) (8958797349/5000000000) log6_encl s.im (139/10) (279/20) (25549/1024) (4484929121/100000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc6 := trig_shift (s.im * Real.log ((6:ℕ):ℝ)) (25549/1024) _ _ _ _ (4484929121/100000000000) cs35_4.1 cs35_4.2 hx6.1 hx6.2
  have t6 := tproj_lb (369891/500000) (672697/1000000) 6 ((s.re - 1)/2 + 6 + (s.re^2 - s.re - s.im^2)/(12*6)) (s.im/2 + (2*s.re*s.im - s.im)/(12*6)) s.re s.im (326328847/1000000000) (1048731/3125000) _ _ _ _ (3497959135533/500000000000) (7037035618907/1000000000000) (3070028731571/1000000000000) (3111414617769/1000000000000) (262636653187/40000000000) (-704373501607/1000000000000) (478197628181/250000000000) hρ6 (by norm_num) hc6.1 hc6.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN4 5 s (by linarith) hs1 (369891/500000) (672697/1000000) (1981847271/1953125000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3, t4, t5, t6]
  · exact K_box4 6 (by norm_num) s.re s.im (39/64) (5/8) (279/20) (1048731/3125000) (1981847271/1953125000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ6.2 (by norm_num)

theorem rcband_35_b22 (s : ℂ) (h1 : (39/64) ≤ s.re) (h2 : s.re ≤ (5/8)) (h3 : (279/20) ≤ s.im) (h4 : s.im ≤ (14)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hq := box_quad s.re s.im (39/64) (5/8) (279/20) (14) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 39 40 (10131559/15625000) (655480607/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (279/20) (14) (39677/4096) (868220647/50000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (39677/4096) _ _ _ _ (868220647/50000000000) cs35_15.1 cs35_15.2 hx2.1 hx2.2
  have t2 := tproj_lb (674157/1000000) (184613/250000) 2 (s.re - 1) s.im s.re s.im (10131559/15625000) (655480607/1000000000) _ _ _ _ (3212180103/320000000) (80684153/8000000) (193628193/20000000) (155626493/16000000) (-9916496548357/1000000000000) (-2688133415183/1000000000000) (-1032761312439/125000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 39 40 (503267881/1000000000) (511981463/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (279/20) (14) (31443/2048) (110178809/4000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (31443/2048) _ _ _ _ (110178809/4000000000) cs35_16.1 cs35_16.2 hx3.1 hx3.2
  have t3 := tproj_lb (674157/1000000) (184613/250000) 3 (s.re - 1) s.im s.re s.im (503267881/1000000000) (511981463/1000000000) _ _ _ _ (3212180103/320000000) (80684153/8000000) (193628193/20000000) (155626493/16000000) (-152104430721/15625000000) (24783175693/8000000000) (-3397911715401/1000000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ4 := rpowN_encl 4 (by norm_num) s.re 39 40 (210224103/500000000) (214827413/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx4 := phase_boundN 4 (6931471803/5000000000) (108304247/78125000) log4_encl s.im (279/20) (14) (39677/2048) (868220647/25000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc4 := trig_shift (s.im * Real.log ((4:ℕ):ℝ)) (39677/2048) _ _ _ _ (868220647/25000000000) cs35_17.1 cs35_17.2 hx4.1 hx4.2
  have t4 := tproj_lb (674157/1000000) (184613/250000) 4 (s.re - 1) s.im s.re s.im (210224103/500000000) (214827413/500000000) _ _ _ _ (3212180103/320000000) (80684153/8000000) (193628193/20000000) (155626493/16000000) (208567316341/25000000000) (4507663226619/1000000000000) (1350727269079/250000000000) hρ4 (by norm_num) hc4.1 hc4.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ5 := rpowN_encl 5 (by norm_num) s.re 39 40 (182857909/500000000) (187514631/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx5 := phase_boundN 5 (8047189559/5000000000) (16094379131/10000000000) log5n_encl s.im (279/20) (14) (92127/4096) (8056897953/200000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc5 := trig_shift (s.im * Real.log ((5:ℕ):ℝ)) (92127/4096) _ _ _ _ (8056897953/200000000000) cs35_18.1 cs35_18.2 hx5.1 hx5.2
  have t5 := tproj_lb (674157/1000000) (184613/250000) 5 (s.re - 1) s.im s.re s.im (182857909/500000000) (187514631/500000000) _ _ _ _ (3212180103/320000000) (80684153/8000000) (193628193/20000000) (155626493/16000000) (-4626660586103/500000000000) (-5061839090819/1000000000000) (-2684301994427/500000000000) hρ5 (by norm_num) hc5.1 hc5.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ6 := rpowN_encl 6 (by norm_num) s.re 39 40 (326328847/1000000000) (1048731/3125000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx6 := phase_boundN 6 (8958797343/5000000000) (8958797349/5000000000) log6_encl s.im (279/20) (14) (102563/4096) (1793506213/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc6 := trig_shift (s.im * Real.log ((6:ℕ):ℝ)) (102563/4096) _ _ _ _ (1793506213/40000000000) cs35_19.1 cs35_19.2 hx6.1 hx6.2
  have t6 := tproj_lb (674157/1000000) (184613/250000) 6 ((s.re - 1)/2 + 6 + (s.re^2 - s.re - s.im^2)/(12*6)) (s.im/2 + (2*s.re*s.im - s.im)/(12*6)) s.re s.im (326328847/1000000000) (1048731/3125000) _ _ _ _ (1814459276511/250000000000) (1824821011669/250000000000) (475950509/195312500) (2478059246243/1000000000000) (3450542363507/500000000000) (-42638287007/125000000000) (2140710197719/1000000000000) hρ6 (by norm_num) hc6.1 hc6.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN4 5 s (by linarith) hs1 (674157/1000000) (184613/250000) (553075892143/1000000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3, t4, t5, t6]
  · exact K_box4 6 (by norm_num) s.re s.im (39/64) (5/8) (14) (1048731/3125000) (553075892143/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ6.2 (by norm_num)

theorem rcband_35_b23 (s : ℂ) (h1 : (5/8) ≤ s.re) (h2 : s.re ≤ (41/64)) (h3 : (139/10) ≤ s.im) (h4 : s.im ≤ (279/20)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hq := box_quad s.re s.im (5/8) (41/64) (139/10) (279/20) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 40 41 (641435007/1000000000) (648419779/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (139/10) (279/20) (39535/4096) (3470760641/200000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (39535/4096) _ _ _ _ (3470760641/200000000000) cs35_0.1 cs35_0.2 hx2.1 hx2.2
  have t2 := tproj_lb (351571/500000) (177727/250000) 2 (s.re - 1) s.im s.re s.im (641435007/1000000000) (648419779/1000000000) _ _ _ _ (192358859/20000000) (1546315991/160000000) (802332509/80000000) (50377107/5000000) (-95835579579/10000000000) (-2445538178421/1000000000000) (-1949975964571/250000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 40 41 (247351301/500000000) (125816971/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (139/10) (279/20) (62661/4096) (1101829137/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (62661/4096) _ _ _ _ (1101829137/40000000000) cs35_1.1 cs35_1.2 hx3.1 hx3.2
  have t3 := tproj_lb (351571/500000) (177727/250000) 3 (s.re - 1) s.im s.re s.im (247351301/500000000) (125816971/250000000) _ _ _ _ (192358859/20000000) (1546315991/160000000) (802332509/80000000) (50377107/5000000) (-4565110909453/500000000000) (1860110405383/500000000000) (-544535951961/200000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ4 := rpowN_encl 4 (by norm_num) s.re 40 41 (102859717/250000000) (420448209/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx4 := phase_boundN 4 (6931471803/5000000000) (108304247/78125000) log4_encl s.im (139/10) (279/20) (39535/2048) (3470760641/100000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc4 := trig_shift (s.im * Real.log ((4:ℕ):ℝ)) (39535/2048) _ _ _ _ (3470760641/100000000000) cs35_2.1 cs35_2.2 hx4.1 hx4.2
  have t4 := tproj_lb (351571/500000) (177727/250000) 4 (s.re - 1) s.im s.re s.im (102859717/250000000) (420448209/1000000000) _ _ _ _ (192358859/20000000) (1546315991/160000000) (802332509/80000000) (50377107/5000000) (8307111035439/1000000000000) (4056127044969/1000000000000) (5086716680617/1000000000000) hρ4 (by norm_num) hc4.1 hc4.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ5 := rpowN_encl 5 (by norm_num) s.re 40 41 (356633667/1000000000) (365715821/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx5 := phase_boundN 5 (8047189559/5000000000) (16094379131/10000000000) log5n_encl s.im (139/10) (279/20) (91797/4096) (2014096731/50000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc5 := trig_shift (s.im * Real.log ((5:ℕ):ℝ)) (91797/4096) _ _ _ _ (2014096731/50000000000) cs35_3.1 cs35_3.2 hx5.1 hx5.2
  have t5 := tproj_lb (351571/500000) (177727/250000) 5 (s.re - 1) s.im s.re s.im (356633667/1000000000) (365715821/1000000000) _ _ _ _ (192358859/20000000) (1546315991/160000000) (802332509/80000000) (50377107/5000000) (-921293134033/100000000000) (-1129083645767/250000000000) (-5021009758903/1000000000000) hρ5 (by norm_num) hc5.1 hc5.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ6 := rpowN_encl 6 (by norm_num) s.re 40 41 (317319567/1000000000) (6526577/20000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx6 := phase_boundN 6 (8958797343/5000000000) (8958797349/5000000000) log6_encl s.im (139/10) (279/20) (25549/1024) (4484929121/100000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc6 := trig_shift (s.im * Real.log ((6:ℕ):ℝ)) (25549/1024) _ _ _ _ (4484929121/100000000000) cs35_4.1 cs35_4.2 hx6.1 hx6.2
  have t6 := tproj_lb (351571/500000) (177727/250000) 6 ((s.re - 1)/2 + 6 + (s.re^2 - s.re - s.im^2)/(12*6)) (s.im/2 + (2*s.re*s.im - s.im)/(12*6)) s.re s.im (317319567/1000000000) (6526577/20000000) _ _ _ _ (7159384799149/1000000000000) (7200718037069/1000000000000) (168315099563/62500000000) (2734343628099/1000000000000) (3359667719217/500000000000) (-967204347/1562500000) (1935752378513/1000000000000) hρ6 (by norm_num) hc6.1 hc6.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN4 5 s (by linarith) hs1 (351571/500000) (177727/250000) (548409316069/500000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3, t4, t5, t6]
  · exact K_box4 6 (by norm_num) s.re s.im (5/8) (41/64) (279/20) (6526577/20000000) (548409316069/500000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ6.2 (by norm_num)

theorem rcband_35_b24 (s : ℂ) (h1 : (5/8) ≤ s.re) (h2 : s.re ≤ (41/64)) (h3 : (279/20) ≤ s.im) (h4 : s.im ≤ (14)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hq := box_quad s.re s.im (5/8) (41/64) (279/20) (14) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 40 41 (641435007/1000000000) (648419779/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (279/20) (14) (39677/4096) (868220647/50000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (39677/4096) _ _ _ _ (868220647/50000000000) cs35_15.1 cs35_15.2 hx2.1 hx2.2
  have t2 := tproj_lb (125747/200000) (77749/100000) 2 (s.re - 1) s.im s.re s.im (641435007/1000000000) (648419779/1000000000) _ _ _ _ (84881679/8000000) (136434027/12800000) (289608439/32000000) (7275079/800000) (-5240138194423/500000000000) (-2513245988007/1000000000000) (-8425256908031/1000000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 40 41 (247351301/500000000) (125816971/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (279/20) (14) (31443/2048) (110178809/4000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (31443/2048) _ _ _ _ (110178809/4000000000) cs35_16.1 cs35_16.2 hx3.1 hx3.2
  have t3 := tproj_lb (125747/200000) (77749/100000) 3 (s.re - 1) s.im s.re s.im (247351301/500000000) (125816971/250000000) _ _ _ _ (84881679/8000000) (136434027/12800000) (289608439/32000000) (7275079/800000) (-10288126843351/1000000000000) (9049813473/3125000000) (-3720250074089/1000000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ4 := rpowN_encl 4 (by norm_num) s.re 40 41 (102859717/250000000) (420448209/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx4 := phase_boundN 4 (6931471803/5000000000) (108304247/78125000) log4_encl s.im (279/20) (14) (39677/2048) (868220647/25000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc4 := trig_shift (s.im * Real.log ((4:ℕ):ℝ)) (39677/2048) _ _ _ _ (868220647/25000000000) cs35_17.1 cs35_17.2 hx4.1 hx4.2
  have t4 := tproj_lb (125747/200000) (77749/100000) 4 (s.re - 1) s.im s.re s.im (102859717/250000000) (420448209/1000000000) _ _ _ _ (84881679/8000000) (136434027/12800000) (289608439/32000000) (7275079/800000) (1102275926497/125000000000) (4213801753159/1000000000000) (1340468774667/250000000000) hρ4 (by norm_num) hc4.1 hc4.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ5 := rpowN_encl 5 (by norm_num) s.re 40 41 (356633667/1000000000) (365715821/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx5 := phase_boundN 5 (8047189559/5000000000) (16094379131/10000000000) log5n_encl s.im (279/20) (14) (92127/4096) (8056897953/200000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc5 := trig_shift (s.im * Real.log ((5:ℕ):ℝ)) (92127/4096) _ _ _ _ (8056897953/200000000000) cs35_18.1 cs35_18.2 hx5.1 hx5.2
  have t5 := tproj_lb (125747/200000) (77749/100000) 5 (s.re - 1) s.im s.re s.im (356633667/1000000000) (365715821/1000000000) _ _ _ _ (84881679/8000000) (136434027/12800000) (289608439/32000000) (7275079/800000) (-4889698843063/500000000000) (-4732520608943/1000000000000) (-5307238113567/1000000000000) hρ5 (by norm_num) hc5.1 hc5.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ6 := rpowN_encl 6 (by norm_num) s.re 40 41 (317319567/1000000000) (6526577/20000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx6 := phase_boundN 6 (8958797343/5000000000) (8958797349/5000000000) log6_encl s.im (279/20) (14) (102563/4096) (1793506213/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc6 := trig_shift (s.im * Real.log ((6:ℕ):ℝ)) (102563/4096) _ _ _ _ (1793506213/40000000000) cs35_19.1 cs35_19.2 hx6.1 hx6.2
  have t6 := tproj_lb (125747/200000) (77749/100000) 6 ((s.re - 1)/2 + 6 + (s.re^2 - s.re - s.im^2)/(12*6)) (s.im/2 + (2*s.re*s.im - s.im)/(12*6)) s.re s.im (317319567/1000000000) (6526577/20000000) _ _ _ _ (3700785778537/500000000000) (3721509963231/500000000000) (1994541975611/1000000000000) (508849941949/250000000000) (219929813809/31250000000) (-140086980737/500000000000) (536078096271/250000000000) hρ6 (by norm_num) hc6.1 hc6.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN4 5 s (by linarith) hs1 (125747/200000) (77749/100000) (132730452613/200000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3, t4, t5, t6]
  · exact K_box4 6 (by norm_num) s.re s.im (5/8) (41/64) (14) (6526577/20000000) (132730452613/200000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ6.2 (by norm_num)

theorem rcband_35_b25 (s : ℂ) (h1 : (41/64) ≤ s.re) (h2 : s.re ≤ (21/32)) (h3 : (139/10) ≤ s.im) (h4 : s.im ≤ (279/20)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hq := box_quad s.re s.im (41/64) (21/32) (139/10) (279/20) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 41 42 (634525477/1000000000) (64143501/100000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (139/10) (279/20) (39535/4096) (3470760641/200000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (39535/4096) _ _ _ _ (3470760641/200000000000) cs35_0.1 cs35_0.2 hx2.1 hx2.2
  have t2 := tproj_lb (667021/1000000) (93113/125000) 2 (s.re - 1) s.im s.re s.im (634525477/1000000000) (64143501/100000000) _ _ _ _ (3236625577/320000000) (1625939573/160000000) (190553053/20000000) (382905713/40000000) (-5038519366217/500000000000) (-580875542757/250000000000) (-3977070539209/500000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 41 42 (243141549/500000000) (98940521/200000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (139/10) (279/20) (62661/4096) (1101829137/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (62661/4096) _ _ _ _ (1101829137/40000000000) cs35_1.1 cs35_1.2 hx3.1 hx3.2
  have t3 := tproj_lb (667021/1000000) (93113/125000) 3 (s.re - 1) s.im s.re s.im (243141549/500000000) (98940521/200000000) _ _ _ _ (3236625577/320000000) (1625939573/160000000) (190553053/20000000) (382905713/40000000) (-960035920991/100000000000) (3534192746143/1000000000000) (-300094835199/100000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ4 := rpowN_encl 4 (by norm_num) s.re 41 42 (402622581/1000000000) (411438871/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx4 := phase_boundN 4 (6931471803/5000000000) (108304247/78125000) log4_encl s.im (139/10) (279/20) (39535/2048) (3470760641/100000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc4 := trig_shift (s.im * Real.log ((4:ℕ):ℝ)) (39535/2048) _ _ _ _ (3470760641/100000000000) cs35_2.1 cs35_2.2 hx4.1 hx4.2
  have t4 := tproj_lb (667021/1000000) (93113/125000) 4 (s.re - 1) s.im s.re s.im (402622581/1000000000) (411438871/1000000000) _ _ _ _ (3236625577/320000000) (1625939573/160000000) (190553053/20000000) (382905713/40000000) (109199415857/12500000000) (481662766437/125000000000) (2534359251019/500000000000) hρ4 (by norm_num) hc4.1 hc4.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ5 := rpowN_encl 5 (by norm_num) s.re 41 42 (347777061/1000000000) (35663367/100000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx5 := phase_boundN 5 (8047189559/5000000000) (16094379131/10000000000) log5n_encl s.im (139/10) (279/20) (91797/4096) (2014096731/50000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc5 := trig_shift (s.im * Real.log ((5:ℕ):ℝ)) (91797/4096) _ _ _ _ (2014096731/50000000000) cs35_3.1 cs35_3.2 hx5.1 hx5.2
  have t5 := tproj_lb (667021/1000000) (93113/125000) 5 (s.re - 1) s.im s.re s.im (347777061/1000000000) (35663367/100000000) _ _ _ _ (3236625577/320000000) (1625939573/160000000) (190553053/20000000) (382905713/40000000) (-9687327646329/1000000000000) (-1072740685613/250000000000) (-4985129001677/1000000000000) hρ5 (by norm_num) hc5.1 hc5.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ6 := rpowN_encl 6 (by norm_num) s.re 41 42 (61711803/200000000) (31731957/100000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx6 := phase_boundN 6 (8958797343/5000000000) (8958797349/5000000000) log6_encl s.im (139/10) (279/20) (25549/1024) (4484929121/100000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc6 := trig_shift (s.im * Real.log ((6:ℕ):ℝ)) (25549/1024) _ _ _ _ (4484929121/100000000000) cs35_4.1 cs35_4.2 hx6.1 hx6.2
  have t6 := tproj_lb (667021/1000000) (93113/125000) 6 ((s.re - 1)/2 + 6 + (s.re^2 - s.re - s.im^2)/(12*6)) (s.im/2 + (2*s.re*s.im - s.im)/(12*6)) s.re s.im (61711803/200000000) (31731957/100000000) _ _ _ _ (291793355381/40000000000) (3668133290503/500000000000) (18655060481/8000000000) (1186500585169/500000000000) (684645918789/100000000000) (-537208745541/1000000000000) (1946776101879/1000000000000) hρ6 (by norm_num) hc6.1 hc6.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN4 5 s (by linarith) hs1 (667021/1000000) (93113/125000) (1189731099957/1000000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3, t4, t5, t6]
  · exact K_box4 6 (by norm_num) s.re s.im (41/64) (21/32) (279/20) (31731957/100000000) (1189731099957/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ6.2 (by norm_num)

theorem rcband_35_b26 (s : ℂ) (h1 : (41/64) ≤ s.re) (h2 : s.re ≤ (21/32)) (h3 : (279/20) ≤ s.im) (h4 : s.im ≤ (14)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hq := box_quad s.re s.im (41/64) (21/32) (279/20) (14) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 41 42 (634525477/1000000000) (64143501/100000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (279/20) (14) (39677/4096) (868220647/50000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (39677/4096) _ _ _ _ (868220647/50000000000) cs35_15.1 cs35_15.2 hx2.1 hx2.2
  have t2 := tproj_lb (585391/1000000) (810627/1000000) 2 (s.re - 1) s.im s.re s.im (634525477/1000000000) (64143501/100000000) _ _ _ _ (3551318963/320000000) (71344319/6400000) (1351177197/160000000) (543154757/64000000) (-5480364380757/500000000000) (-1172737706609/500000000000) (-4267532603941/500000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 41 42 (243141549/500000000) (98940521/200000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (279/20) (14) (31443/2048) (110178809/4000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (31443/2048) _ _ _ _ (110178809/4000000000) cs35_16.1 cs35_16.2 hx3.1 hx3.2
  have t3 := tproj_lb (585391/1000000) (810627/1000000) 3 (s.re - 1) s.im s.re s.im (243141549/500000000) (98940521/200000000) _ _ _ _ (3551318963/320000000) (71344319/6400000) (1351177197/160000000) (543154757/64000000) (-1344971301449/125000000000) (2702219953323/1000000000000) (-31888729613/8000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ4 := rpowN_encl 4 (by norm_num) s.re 41 42 (402622581/1000000000) (411438871/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx4 := phase_boundN 4 (6931471803/5000000000) (108304247/78125000) log4_encl s.im (279/20) (14) (39677/2048) (868220647/25000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc4 := trig_shift (s.im * Real.log ((4:ℕ):ℝ)) (39677/2048) _ _ _ _ (868220647/25000000000) cs35_17.1 cs35_17.2 hx4.1 hx4.2
  have t4 := tproj_lb (585391/1000000) (810627/1000000) 4 (s.re - 1) s.im s.re s.im (402622581/1000000000) (411438871/1000000000) _ _ _ _ (3551318963/320000000) (71344319/6400000) (1351177197/160000000) (543154757/64000000) (4611753026501/500000000000) (1965962339083/500000000000) (5296673475149/1000000000000) hρ4 (by norm_num) hc4.1 hc4.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ5 := rpowN_encl 5 (by norm_num) s.re 41 42 (347777061/1000000000) (35663367/100000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx5 := phase_boundN 5 (8047189559/5000000000) (16094379131/10000000000) log5n_encl s.im (279/20) (14) (92127/4096) (8056897953/200000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc5 := trig_shift (s.im * Real.log ((5:ℕ):ℝ)) (92127/4096) _ _ _ _ (8056897953/200000000000) cs35_18.1 cs35_18.2 hx5.1 hx5.2
  have t5 := tproj_lb (585391/1000000) (810627/1000000) 5 (s.re - 1) s.im s.re s.im (347777061/1000000000) (35663367/100000000) _ _ _ _ (3551318963/320000000) (71344319/6400000) (1351177197/160000000) (543154757/64000000) (-10227719337887/1000000000000) (-883320676431/200000000000) (-5222658556313/1000000000000) hρ5 (by norm_num) hc5.1 hc5.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ6 := rpowN_encl 6 (by norm_num) s.re 41 42 (61711803/200000000) (31731957/100000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx6 := phase_boundN 6 (8958797343/5000000000) (8958797349/5000000000) log6_encl s.im (279/20) (14) (102563/4096) (1793506213/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc6 := trig_shift (s.im * Real.log ((6:ℕ):ℝ)) (102563/4096) _ _ _ _ (1793506213/40000000000) cs35_19.1 cs35_19.2 hx6.1 hx6.2
  have t6 := tproj_lb (585391/1000000) (810627/1000000) 6 ((s.re - 1)/2 + 6 + (s.re^2 - s.re - s.im^2)/(12*6)) (s.im/2 + (2*s.re*s.im - s.im)/(12*6)) s.re s.im (61711803/200000000) (31731957/100000000) _ _ _ _ (1877504626019/250000000000) (7551341547847/1000000000000) (1584078571469/1000000000000) (324900807561/200000000000) (3570435188943/500000000000) (-44722785067/200000000000) (2134381837501/1000000000000) hρ6 (by norm_num) hc6.1 hc6.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN4 5 s (by linarith) hs1 (585391/1000000) (810627/1000000) (157022421241/200000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3, t4, t5, t6]
  · exact K_box4 6 (by norm_num) s.re s.im (41/64) (21/32) (14) (31731957/100000000) (157022421241/200000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ6.2 (by norm_num)

theorem rcband_35_b27 (s : ℂ) (h1 : (21/32) ≤ s.re) (h2 : s.re ≤ (43/64)) (h3 : (139/10) ≤ s.im) (h4 : s.im ≤ (279/20)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hq := box_quad s.re s.im (21/32) (43/64) (139/10) (279/20) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 42 43 (627690377/1000000000) (15863137/25000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (139/10) (279/20) (39535/4096) (3470760641/200000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (39535/4096) _ _ _ _ (3470760641/200000000000) cs35_0.1 cs35_0.2 hx2.1 hx2.2
  have t2 := tproj_lb (39489/62500) (387491/500000) 2 (s.re - 1) s.im s.re s.im (627690377/1000000000) (15863137/25000000) _ _ _ _ (105550603/10000000) (212073633/20000000) (1445863131/160000000) (726427589/80000000) (-262872526059/25000000000) (-55100251277/25000000000) (-8070473166643/1000000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 42 43 (478006889/1000000000) (486283101/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (139/10) (279/20) (62661/4096) (1101829137/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (62661/4096) _ _ _ _ (1101829137/40000000000) cs35_1.1 cs35_1.2 hx3.1 hx3.2
  have t3 := tproj_lb (39489/62500) (387491/500000) 3 (s.re - 1) s.im s.re s.im (478006889/1000000000) (486283101/1000000000) _ _ _ _ (105550603/10000000) (212073633/20000000) (1445863131/160000000) (726427589/80000000) (-10017509086117/1000000000000) (3352057936783/1000000000000) (-3241296254463/1000000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ4 := rpowN_encl 4 (by norm_num) s.re 42 43 (39399521/100000000) (50327823/125000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx4 := phase_boundN 4 (6931471803/5000000000) (108304247/78125000) log4_encl s.im (139/10) (279/20) (39535/2048) (3470760641/100000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc4 := trig_shift (s.im * Real.log ((4:ℕ):ℝ)) (39535/2048) _ _ _ _ (3470760641/100000000000) cs35_2.1 cs35_2.2 hx4.1 hx4.2
  have t4 := tproj_lb (39489/62500) (387491/500000) 4 (s.re - 1) s.im s.re s.im (39399521/100000000) (50327823/125000000) _ _ _ _ (105550603/10000000) (212073633/20000000) (1445863131/160000000) (726427589/80000000) (4558254210577/500000000000) (3654722003151/1000000000000) (2515901806491/500000000000) hρ4 (by norm_num) hc4.1 hc4.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ5 := rpowN_encl 5 (by norm_num) s.re 42 43 (339140399/1000000000) (43472133/125000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx5 := phase_boundN 5 (8047189559/5000000000) (16094379131/10000000000) log5n_encl s.im (139/10) (279/20) (91797/4096) (2014096731/50000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc5 := trig_shift (s.im * Real.log ((5:ℕ):ℝ)) (91797/4096) _ _ _ _ (2014096731/50000000000) cs35_3.1 cs35_3.2 hx5.1 hx5.2
  have t5 := tproj_lb (39489/62500) (387491/500000) 5 (s.re - 1) s.im s.re s.im (339140399/1000000000) (43472133/125000000) _ _ _ _ (105550603/10000000) (212073633/20000000) (1445863131/160000000) (726427589/80000000) (-2021651286071/200000000000) (-4070288864413/1000000000000) (-2465486427203/500000000000) hρ5 (by norm_num) hc5.1 hc5.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ6 := rpowN_encl 6 (by norm_num) s.re 42 43 (75010081/250000000) (154279509/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx6 := phase_boundN 6 (8958797343/5000000000) (8958797349/5000000000) log6_encl s.im (139/10) (279/20) (25549/1024) (4484929121/100000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc6 := trig_shift (s.im * Real.log ((6:ℕ):ℝ)) (25549/1024) _ _ _ _ (4484929121/100000000000) cs35_4.1 cs35_4.2 hx6.1 hx6.2
  have t6 := tproj_lb (39489/62500) (387491/500000) 6 ((s.re - 1)/2 + 6 + (s.re^2 - s.re - s.im^2)/(12*6)) (s.im/2 + (2*s.re*s.im - s.im)/(12*6)) s.re s.im (75010081/250000000) (154279509/500000000) _ _ _ _ (3702773654813/500000000000) (3723491541351/500000000000) (1988563749161/1000000000000) (50735501483/25000000000) (347518382337/50000000000) (-229713794049/500000000000) (1947543758259/1000000000000) hρ6 (by norm_num) hc6.1 hc6.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN4 5 s (by linarith) hs1 (39489/62500) (387491/500000) (1291665395729/1000000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3, t4, t5, t6]
  · exact K_box4 6 (by norm_num) s.re s.im (21/32) (43/64) (279/20) (154279509/500000000) (1291665395729/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ6.2 (by norm_num)

theorem rcband_35_b28 (s : ℂ) (h1 : (21/32) ≤ s.re) (h2 : s.re ≤ (43/64)) (h3 : (279/20) ≤ s.im) (h4 : s.im ≤ (14)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hq := box_quad s.re s.im (21/32) (43/64) (279/20) (14) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 42 43 (627690377/1000000000) (15863137/25000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (279/20) (14) (39677/4096) (868220647/50000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (39677/4096) _ _ _ _ (868220647/50000000000) cs35_15.1 cs35_15.2 hx2.1 hx2.2
  have t2 := tproj_lb (544511/1000000) (419317/500000) 2 (s.re - 1) s.im s.re s.im (627690377/1000000000) (15863137/25000000) _ _ _ _ (1841882983/160000000) (739981333/64000000) (1259376837/160000000) (126582951/16000000) (-2273687602119/200000000000) (-218646487379/100000000000) (-2150232814767/250000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 42 43 (478006889/1000000000) (486283101/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (279/20) (14) (31443/2048) (110178809/4000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (31443/2048) _ _ _ _ (110178809/4000000000) cs35_16.1 cs35_16.2 hx3.1 hx3.2
  have t3 := tproj_lb (544511/1000000) (419317/500000) 3 (s.re - 1) s.im s.re s.im (478006889/1000000000) (486283101/1000000000) _ _ _ _ (1841882983/160000000) (739981333/64000000) (1259376837/160000000) (126582951/16000000) (-11160004557537/1000000000000) (491919603/195312500) (-4202155210667/1000000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ4 := rpowN_encl 4 (by norm_num) s.re 42 43 (39399521/100000000) (50327823/125000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx4 := phase_boundN 4 (6931471803/5000000000) (108304247/78125000) log4_encl s.im (279/20) (14) (39677/2048) (868220647/25000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc4 := trig_shift (s.im * Real.log ((4:ℕ):ℝ)) (39677/2048) _ _ _ _ (868220647/25000000000) cs35_17.1 cs35_17.2 hx4.1 hx4.2
  have t4 := tproj_lb (544511/1000000) (419317/500000) 4 (s.re - 1) s.im s.re s.im (39399521/100000000) (50327823/125000000) _ _ _ _ (1841882983/160000000) (739981333/64000000) (1259376837/160000000) (126582951/16000000) (1195937271449/125000000000) (458098212017/125000000000) (1042691292249/200000000000) hρ4 (by norm_num) hc4.1 hc4.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ5 := rpowN_encl 5 (by norm_num) s.re 42 43 (339140399/1000000000) (43472133/125000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx5 := phase_boundN 5 (8047189559/5000000000) (16094379131/10000000000) log5n_encl s.im (279/20) (14) (92127/4096) (8056897953/200000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc5 := trig_shift (s.im * Real.log ((5:ℕ):ℝ)) (92127/4096) _ _ _ _ (8056897953/200000000000) cs35_18.1 cs35_18.2 hx5.1 hx5.2
  have t5 := tproj_lb (544511/1000000) (419317/500000) 5 (s.re - 1) s.im s.re s.im (339140399/1000000000) (43472133/125000000) _ _ _ _ (1841882983/160000000) (739981333/64000000) (1259376837/160000000) (126582951/16000000) (-10608162633383/1000000000000) (-4117181575267/1000000000000) (-2560568487637/500000000000) hρ5 (by norm_num) hc5.1 hc5.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ6 := rpowN_encl 6 (by norm_num) s.re 42 43 (75010081/250000000) (154279509/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx6 := phase_boundN 6 (8958797343/5000000000) (8958797349/5000000000) log6_encl s.im (279/20) (14) (102563/4096) (1793506213/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc6 := trig_shift (s.im * Real.log ((6:ℕ):ℝ)) (102563/4096) _ _ _ _ (1793506213/40000000000) cs35_19.1 cs35_19.2 hx6.1 hx6.2
  have t6 := tproj_lb (544511/1000000) (419317/500000) 6 ((s.re - 1)/2 + 6 + (s.re^2 - s.re - s.im^2)/(12*6)) (s.im/2 + (2*s.re*s.im - s.im)/(12*6)) s.re s.im (75010081/250000000) (154279509/500000000) _ _ _ _ (3794870508641/500000000000) (7630846301639/1000000000000) (120595535209/100000000000) (622942076213/500000000000) (1443334840699/200000000000) (-171496677973/1000000000000) (422767469479/200000000000) hρ6 (by norm_num) hc6.1 hc6.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN4 5 s (by linarith) hs1 (544511/1000000) (419317/500000) (914839007381/1000000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3, t4, t5, t6]
  · exact K_box4 6 (by norm_num) s.re s.im (21/32) (43/64) (14) (154279509/500000000) (914839007381/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ6.2 (by norm_num)

theorem rcband_35_b29 (s : ℂ) (h1 : (43/64) ≤ s.re) (h2 : s.re ≤ (11/16)) (h3 : (139/10) ≤ s.im) (h4 : s.im ≤ (279/20)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hq := box_quad s.re s.im (43/64) (11/16) (139/10) (279/20) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 43 44 (124185781/200000000) (31384519/50000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (139/10) (279/20) (39535/4096) (3470760641/200000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (39535/4096) _ _ _ _ (3470760641/200000000000) cs35_0.1 cs35_0.2 hx2.1 hx2.2
  have t2 := tproj_lb (597849/1000000) (801483/1000000) 2 (s.re - 1) s.im s.re s.im (124185781/200000000) (31384519/50000000) _ _ _ _ (3502222239/320000000) (879508803/80000000) (684845163/80000000) (2752953651/320000000) (-10901812614099/1000000000000) (-2088142579123/1000000000000) (-8153669911417/1000000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 43 44 (93974307/200000000) (119501723/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (139/10) (279/20) (62661/4096) (1101829137/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (62661/4096) _ _ _ _ (1101829137/40000000000) cs35_1.1 cs35_1.2 hx3.1 hx3.2
  have t3 := tproj_lb (597849/1000000) (801483/1000000) 3 (s.re - 1) s.im s.re s.im (93974307/200000000) (119501723/250000000) _ _ _ _ (3502222239/320000000) (879508803/80000000) (684845163/80000000) (2752953651/320000000) (-2596529593501/250000000000) (3175460546551/1000000000000) (-3446744137377/1000000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ4 := rpowN_encl 4 (by norm_num) s.re 43 44 (77110541/200000000) (393995213/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx4 := phase_boundN 4 (6931471803/5000000000) (108304247/78125000) log4_encl s.im (139/10) (279/20) (39535/2048) (3470760641/100000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc4 := trig_shift (s.im * Real.log ((4:ℕ):ℝ)) (39535/2048) _ _ _ _ (3470760641/100000000000) cs35_2.1 cs35_2.2 hx4.1 hx4.2
  have t4 := tproj_lb (597849/1000000) (801483/1000000) 4 (s.re - 1) s.im s.re s.im (77110541/200000000) (393995213/1000000000) _ _ _ _ (3502222239/320000000) (879508803/80000000) (684845163/80000000) (2752953651/320000000) (4726411672921/500000000000) (1731089639333/500000000000) (4979414196961/1000000000000) hρ4 (by norm_num) hc4.1 hc4.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ5 := rpowN_encl 5 (by norm_num) s.re 43 44 (330718219/1000000000) (169570201/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx5 := phase_boundN 5 (8047189559/5000000000) (16094379131/10000000000) log5n_encl s.im (139/10) (279/20) (91797/4096) (2014096731/50000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc5 := trig_shift (s.im * Real.log ((5:ℕ):ℝ)) (91797/4096) _ _ _ _ (2014096731/50000000000) cs35_3.1 cs35_3.2 hx5.1 hx5.2
  have t5 := tproj_lb (597849/1000000) (801483/1000000) 5 (s.re - 1) s.im s.re s.im (330718219/1000000000) (169570201/500000000) _ _ _ _ (3502222239/320000000) (879508803/80000000) (684845163/80000000) (2752953651/320000000) (-10480204903029/1000000000000) (-3856308859819/1000000000000) (-4862091040811/1000000000000) hρ5 (by norm_num) hc5.1 hc5.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ6 := rpowN_encl 6 (by norm_num) s.re 43 44 (145878409/500000000) (300040327/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx6 := phase_boundN 6 (8958797343/5000000000) (8958797349/5000000000) log6_encl s.im (139/10) (279/20) (25549/1024) (4484929121/100000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc6 := trig_shift (s.im * Real.log ((6:ℕ):ℝ)) (25549/1024) _ _ _ _ (4484929121/100000000000) cs35_4.1 cs35_4.2 hx6.1 hx6.2
  have t6 := tproj_lb (597849/1000000) (801483/1000000) 6 ((s.re - 1)/2 + 6 + (s.re^2 - s.re - s.im^2)/(12*6)) (s.im/2 + (2*s.re*s.im - s.im)/(12*6)) s.re s.im (145878409/500000000) (300040327/1000000000) _ _ _ _ (3747400310007/500000000000) (376808081863/50000000000) (416052043911/250000000000) (340948380429/200000000000) (1406827006031/200000000000) (-385925750973/1000000000000) (484915096173/250000000000) hρ6 (by norm_num) hc6.1 hc6.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN4 5 s (by linarith) hs1 (597849/1000000) (801483/1000000) (1401013988923/1000000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3, t4, t5, t6]
  · exact K_box4 6 (by norm_num) s.re s.im (43/64) (11/16) (279/20) (300040327/1000000000) (1401013988923/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ6.2 (by norm_num)

theorem rcband_35_b30 (s : ℂ) (h1 : (43/64) ≤ s.re) (h2 : s.re ≤ (11/16)) (h3 : (279/20) ≤ s.im) (h4 : s.im ≤ (14)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hq := box_quad s.re s.im (43/64) (11/16) (279/20) (14) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 43 44 (124185781/200000000) (31384519/50000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (279/20) (14) (39677/4096) (868220647/50000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (39677/4096) _ _ _ _ (868220647/50000000000) cs35_15.1 cs35_15.2 hx2.1 hx2.2
  have t2 := tproj_lb (101257/200000) (3449/4000) 2 (s.re - 1) s.im s.re s.im (124185781/200000000) (31384519/50000000) _ _ _ _ (151836963/12800000) (7624503/640000) (58657031/8000000) (47173861/6400000) (-11713631932537/1000000000000) (-2037082980423/1000000000000) (-2157797867247/250000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 43 44 (93974307/200000000) (119501723/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (279/20) (14) (31443/2048) (110178809/4000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (31443/2048) _ _ _ _ (110178809/4000000000) cs35_16.1 cs35_16.2 hx3.1 hx3.2
  have t3 := tproj_lb (101257/200000) (3449/4000) 3 (s.re - 1) s.im s.re s.im (93974307/200000000) (119501723/250000000) _ _ _ _ (151836963/12800000) (7624503/640000) (58657031/8000000) (47173861/6400000) (-5749434778577/500000000000) (2346164513771/1000000000000) (-4375056091181/1000000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ4 := rpowN_encl 4 (by norm_num) s.re 43 44 (77110541/200000000) (393995213/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx4 := phase_boundN 4 (6931471803/5000000000) (108304247/78125000) log4_encl s.im (279/20) (14) (39677/2048) (868220647/25000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc4 := trig_shift (s.im * Real.log ((4:ℕ):ℝ)) (39677/2048) _ _ _ _ (868220647/25000000000) cs35_17.1 cs35_17.2 hx4.1 hx4.2
  have t4 := tproj_lb (101257/200000) (3449/4000) 4 (s.re - 1) s.im s.re s.im (77110541/200000000) (393995213/1000000000) _ _ _ _ (151836963/12800000) (7624503/640000) (58657031/8000000) (47173861/6400000) (9858795857897/1000000000000) (1706919183131/500000000000) (12793250069/2500000000) hρ4 (by norm_num) hc4.1 hc4.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ5 := rpowN_encl 5 (by norm_num) s.re 43 44 (330718219/1000000000) (169570201/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx5 := phase_boundN 5 (8047189559/5000000000) (16094379131/10000000000) log5n_encl s.im (279/20) (14) (92127/4096) (8056897953/200000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc5 := trig_shift (s.im * Real.log ((5:ℕ):ℝ)) (92127/4096) _ _ _ _ (8056897953/200000000000) cs35_18.1 cs35_18.2 hx5.1 hx5.2
  have t5 := tproj_lb (101257/200000) (3449/4000) 5 (s.re - 1) s.im s.re s.im (330718219/1000000000) (169570201/500000000) _ _ _ _ (151836963/12800000) (7624503/640000) (58657031/8000000) (47173861/6400000) (-10930271375199/1000000000000) (-239743175583/62500000000) (-2503901089629/500000000000) hρ5 (by norm_num) hc5.1 hc5.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ6 := rpowN_encl 6 (by norm_num) s.re 43 44 (145878409/500000000) (300040327/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx6 := phase_boundN 6 (8958797343/5000000000) (8958797349/5000000000) log6_encl s.im (279/20) (14) (102563/4096) (1793506213/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc6 := trig_shift (s.im * Real.log ((6:ℕ):ℝ)) (102563/4096) _ _ _ _ (1793506213/40000000000) cs35_19.1 cs35_19.2 hx6.1 hx6.2
  have t6 := tproj_lb (101257/200000) (3449/4000) 6 ((s.re - 1)/2 + 6 + (s.re^2 - s.re - s.im^2)/(12*6)) (s.im/2 + (2*s.re*s.im - s.im)/(12*6)) s.re s.im (145878409/500000000) (300040327/1000000000) _ _ _ _ (7646498077273/1000000000000) (3843660606733/500000000000) (429678395399/500000000000) (449375382877/500000000000) (3635320710923/500000000000) (-15464195683/125000000000) (2085164929853/1000000000000) hρ6 (by norm_num) hc6.1 hc6.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN4 5 s (by linarith) hs1 (101257/200000) (3449/4000) (1050677952401/1000000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3, t4, t5, t6]
  · exact K_box4 6 (by norm_num) s.re s.im (43/64) (11/16) (14) (300040327/1000000000) (1050677952401/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ6.2 (by norm_num)

theorem rcband_35_b31 (s : ℂ) (h1 : (11/16) ≤ s.re) (h2 : s.re ≤ (45/64)) (h3 : (139/10) ≤ s.im) (h4 : s.im ≤ (279/20)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hq := box_quad s.re s.im (11/16) (45/64) (139/10) (279/20) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 44 45 (614240267/1000000000) (155232227/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (139/10) (279/20) (39535/4096) (3470760641/200000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (39535/4096) _ _ _ _ (3470760641/200000000000) cs35_0.1 cs35_0.2 hx2.1 hx2.2
  have t2 := tproj_lb (113061/200000) (20619/25000) 2 (s.re - 1) s.im s.re s.im (614240267/1000000000) (155232227/250000000) _ _ _ _ (180600099/16000000) (725604933/64000000) (64820721/8000000) (32574969/4000000) (-11242651842213/1000000000000) (-197667489993/100000000000) (-1641652423699/200000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 44 45 (461874639/1000000000) (234935769/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (139/10) (279/20) (62661/4096) (1101829137/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (62661/4096) _ _ _ _ (1101829137/40000000000) cs35_1.1 cs35_1.2 hx3.1 hx3.2
  have t3 := tproj_lb (113061/200000) (20619/25000) 3 (s.re - 1) s.im s.re s.im (461874639/1000000000) (234935769/500000000) _ _ _ _ (180600099/16000000) (725604933/64000000) (64820721/8000000) (32574969/4000000) (-5355417351419/500000000000) (3005579264557/1000000000000) (-905120055867/250000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ4 := rpowN_encl 4 (by norm_num) s.re 44 45 (75458221/200000000) (96388177/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx4 := phase_boundN 4 (6931471803/5000000000) (108304247/78125000) log4_encl s.im (139/10) (279/20) (39535/2048) (3470760641/100000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc4 := trig_shift (s.im * Real.log ((4:ℕ):ℝ)) (39535/2048) _ _ _ _ (3470760641/100000000000) cs35_2.1 cs35_2.2 hx4.1 hx4.2
  have t4 := tproj_lb (113061/200000) (20619/25000) 4 (s.re - 1) s.im s.re s.im (75458221/200000000) (96388177/250000000) _ _ _ _ (180600099/16000000) (725604933/64000000) (64820721/8000000) (32574969/4000000) (9749129070553/1000000000000) (3276959073367/1000000000000) (2457313594823/500000000000) hρ4 (by norm_num) hc4.1 hc4.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ5 := rpowN_encl 5 (by norm_num) s.re 44 45 (161252597/500000000) (165359111/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx5 := phase_boundN 5 (8047189559/5000000000) (16094379131/10000000000) log5n_encl s.im (139/10) (279/20) (91797/4096) (2014096731/50000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc5 := trig_shift (s.im * Real.log ((5:ℕ):ℝ)) (91797/4096) _ _ _ _ (2014096731/50000000000) cs35_3.1 cs35_3.2 hx5.1 hx5.2
  have t5 := tproj_lb (113061/200000) (20619/25000) 5 (s.re - 1) s.im s.re s.im (161252597/500000000) (165359111/500000000) _ _ _ _ (180600099/16000000) (725604933/64000000) (64820721/8000000) (32574969/4000000) (-108078627959/10000000000) (-228153389937/62500000000) (-1195407225723/250000000000) hρ5 (by norm_num) hc5.1 hc5.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ6 := rpowN_encl 6 (by norm_num) s.re 44 45 (141851001/500000000) (291756821/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx6 := phase_boundN 6 (8958797343/5000000000) (8958797349/5000000000) log6_encl s.im (139/10) (279/20) (25549/1024) (4484929121/100000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc6 := trig_shift (s.im * Real.log ((6:ℕ):ℝ)) (25549/1024) _ _ _ _ (4484929121/100000000000) cs35_4.1 cs35_4.2 hx6.1 hx6.2
  have t6 := tproj_lb (113061/200000) (20619/25000) 6 ((s.re - 1)/2 + 6 + (s.re^2 - s.re - s.im^2)/(12*6)) (s.im/2 + (2*s.re*s.im - s.im)/(12*6)) s.re s.im (141851001/500000000) (291756821/1000000000) _ _ _ _ (3782846012093/500000000000) (7606916992039/1000000000000) (1359272458447/1000000000000) (69971974209/50000000000) (7100669116211/1000000000000) (-158405132529/500000000000) (1924594337357/1000000000000) hρ6 (by norm_num) hc6.1 hc6.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN4 5 s (by linarith) hs1 (113061/200000) (20619/25000) (94772279353/62500000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3, t4, t5, t6]
  · exact K_box4 6 (by norm_num) s.re s.im (11/16) (45/64) (279/20) (291756821/1000000000) (94772279353/62500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ6.2 (by norm_num)

theorem rcband_35_b32 (s : ℂ) (h1 : (11/16) ≤ s.re) (h2 : s.re ≤ (45/64)) (h3 : (279/20) ≤ s.im) (h4 : s.im ≤ (14)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hq := box_quad s.re s.im (11/16) (45/64) (279/20) (14) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 44 45 (614240267/1000000000) (155232227/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (279/20) (14) (39677/4096) (868220647/50000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (39677/4096) _ _ _ _ (868220647/50000000000) cs35_15.1 cs35_15.2 hx2.1 hx2.2
  have t2 := tproj_lb (470763/1000000) (441073/500000) 2 (s.re - 1) s.im s.re s.im (614240267/1000000000) (155232227/250000000) _ _ _ _ (972705861/80000000) (781458319/64000000) (1092644951/160000000) (54930821/8000000) (-2401130964047/200000000000) (-1897638025597/1000000000000) (-8632956444367/1000000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 44 45 (461874639/1000000000) (234935769/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (279/20) (14) (31443/2048) (110178809/4000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (31443/2048) _ _ _ _ (110178809/4000000000) cs35_16.1 cs35_16.2 hx3.1 hx3.2
  have t3 := tproj_lb (470763/1000000) (441073/500000) 3 (s.re - 1) s.im s.re s.im (461874639/1000000000) (234935769/500000000) _ _ _ _ (972705861/80000000) (781458319/64000000) (1092644951/160000000) (54930821/8000000) (-2357107676273/200000000000) (2185181185003/1000000000000) (-1127733650301/250000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ4 := rpowN_encl 4 (by norm_num) s.re 44 45 (75458221/200000000) (96388177/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx4 := phase_boundN 4 (6931471803/5000000000) (108304247/78125000) log4_encl s.im (279/20) (14) (39677/2048) (868220647/25000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc4 := trig_shift (s.im * Real.log ((4:ℕ):ℝ)) (39677/2048) _ _ _ _ (868220647/25000000000) cs35_17.1 cs35_17.2 hx4.1 hx4.2
  have t4 := tproj_lb (470763/1000000) (441073/500000) 4 (s.re - 1) s.im s.re s.im (75458221/200000000) (96388177/250000000) _ _ _ _ (972705861/80000000) (781458319/64000000) (1092644951/160000000) (54930821/8000000) (10105269045329/1000000000000) (397449503371/125000000000) (2506130711451/500000000000) hρ4 (by norm_num) hc4.1 hc4.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ5 := rpowN_encl 5 (by norm_num) s.re 44 45 (161252597/500000000) (165359111/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx5 := phase_boundN 5 (8047189559/5000000000) (16094379131/10000000000) log5n_encl s.im (279/20) (14) (92127/4096) (8056897953/200000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc5 := trig_shift (s.im * Real.log ((5:ℕ):ℝ)) (92127/4096) _ _ _ _ (8056897953/200000000000) cs35_18.1 cs35_18.2 hx5.1 hx5.2
  have t5 := tproj_lb (470763/1000000) (441073/500000) 5 (s.re - 1) s.im s.re s.im (161252597/500000000) (165359111/500000000) _ _ _ _ (972705861/80000000) (781458319/64000000) (1092644951/160000000) (54930821/8000000) (-5601382473767/500000000000) (-1786655804347/500000000000) (-1221679441703/250000000000) hρ5 (by norm_num) hc5.1 hc5.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ6 := rpowN_encl 6 (by norm_num) s.re 44 45 (141851001/500000000) (291756821/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx6 := phase_boundN 6 (8958797343/5000000000) (8958797349/5000000000) log6_encl s.im (279/20) (14) (102563/4096) (1793506213/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc6 := trig_shift (s.im * Real.log ((6:ℕ):ℝ)) (102563/4096) _ _ _ _ (1793506213/40000000000) cs35_19.1 cs35_19.2 hx6.1 hx6.2
  have t6 := tproj_lb (470763/1000000) (441073/500000) 6 ((s.re - 1)/2 + 6 + (s.re^2 - s.re - s.im^2)/(12*6)) (s.im/2 + (2*s.re*s.im - s.im)/(12*6)) s.re s.im (141851001/500000000) (291756821/1000000000) _ _ _ _ (3842578411279/500000000000) (7725655582307/1000000000000) (135669018217/250000000000) (11630340727/20000000000) (3653699965841/500000000000) (-20011539541/250000000000) (2050414734709/1000000000000) hρ6 (by norm_num) hc6.1 hc6.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN4 5 s (by linarith) hs1 (470763/1000000) (441073/500000) (74430662983/62500000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3, t4, t5, t6]
  · exact K_box4 6 (by norm_num) s.re s.im (11/16) (45/64) (14) (291756821/1000000000) (74430662983/62500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ6.2 (by norm_num)

theorem rcband_35_b33 (s : ℂ) (h1 : (45/64) ≤ s.re) (h2 : s.re ≤ (23/32)) (h3 : (139/10) ≤ s.im) (h4 : s.im ≤ (279/20)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hq := box_quad s.re s.im (45/64) (23/32) (139/10) (279/20) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 45 46 (303811839/500000000) (61424027/100000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (139/10) (279/20) (39535/4096) (3470760641/200000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (39535/4096) _ _ _ _ (3470760641/200000000000) cs35_0.1 cs35_0.2 hx2.1 hx2.2
  have t2 := tproj_lb (534321/1000000) (845163/1000000) 2 (s.re - 1) s.im s.re s.im (303811839/500000000) (61424027/100000000) _ _ _ _ (3708524529/320000000) (1862359371/160000000) (1226362239/160000000) (2465499429/320000000) (-5771145443201/500000000000) (-374021141593/200000000000) (-64362766449/7812500000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 45 46 (90802769/200000000) (230937321/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (139/10) (279/20) (62661/4096) (1101829137/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (62661/4096) _ _ _ _ (1101829137/40000000000) cs35_1.1 cs35_1.2 hx3.1 hx3.2
  have t3 := tproj_lb (534321/1000000) (845163/1000000) 3 (s.re - 1) s.im s.re s.im (90802769/200000000) (230937321/500000000) _ _ _ _ (3708524529/320000000) (1862359371/160000000) (1226362239/160000000) (2465499429/320000000) (-274907494049/25000000000) (2843171797159/1000000000000) (-3765723059923/1000000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ4 := rpowN_encl 4 (by norm_num) s.re 45 46 (73841307/200000000) (94322777/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx4 := phase_boundN 4 (6931471803/5000000000) (108304247/78125000) log4_encl s.im (139/10) (279/20) (39535/2048) (3470760641/100000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc4 := trig_shift (s.im * Real.log ((4:ℕ):ℝ)) (39535/2048) _ _ _ _ (3470760641/100000000000) cs35_2.1 cs35_2.2 hx4.1 hx4.2
  have t4 := tproj_lb (534321/1000000) (845163/1000000) 4 (s.re - 1) s.im s.re s.im (73841307/200000000) (94322777/250000000) _ _ _ _ (3708524529/320000000) (1862359371/160000000) (1226362239/160000000) (2465499429/320000000) (10009652401833/1000000000000) (774971877111/250000000000) (4840127805717/1000000000000) hρ4 (by norm_num) hc4.1 hc4.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ5 := rpowN_encl 5 (by norm_num) s.re 45 46 (314496131/1000000000) (322505197/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx5 := phase_boundN 5 (8047189559/5000000000) (16094379131/10000000000) log5n_encl s.im (139/10) (279/20) (91797/4096) (2014096731/50000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc5 := trig_shift (s.im * Real.log ((5:ℕ):ℝ)) (91797/4096) _ _ _ _ (2014096731/50000000000) cs35_3.1 cs35_3.2 hx5.1 hx5.2
  have t5 := tproj_lb (534321/1000000) (845163/1000000) 5 (s.re - 1) s.im s.re s.im (314496131/1000000000) (322505197/1000000000) _ _ _ _ (3708524529/320000000) (1862359371/160000000) (1226362239/160000000) (2465499429/320000000) (-5547956923393/500000000000) (-107926436671/31250000000) (-146634645503/31250000000) hρ5 (by norm_num) hc5.1 hc5.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ6 := rpowN_encl 6 (by norm_num) s.re 45 46 (275869563/1000000000) (56740401/200000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx6 := phase_boundN 6 (8958797343/5000000000) (8958797349/5000000000) log6_encl s.im (139/10) (279/20) (25549/1024) (4484929121/100000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc6 := trig_shift (s.im * Real.log ((6:ℕ):ℝ)) (25549/1024) _ _ _ _ (4484929121/100000000000) cs35_4.1 cs35_4.2 hx6.1 hx6.2
  have t6 := tproj_lb (534321/1000000) (845163/1000000) 6 ((s.re - 1)/2 + 6 + (s.re^2 - s.re - s.im^2)/(12*6)) (s.im/2 + (2*s.re*s.im - s.im)/(12*6)) s.re s.im (275869563/1000000000) (56740401/200000000) _ _ _ _ (3810531073853/500000000000) (478881504639/62500000000) (134206811253/125000000000) (222684860683/200000000000) (447039745769/62500000000) (-252061094941/1000000000000) (59489330151/31250000000) hρ6 (by norm_num) hc6.1 hc6.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN4 5 s (by linarith) hs1 (534321/1000000) (845163/1000000) (1636459702183/1000000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3, t4, t5, t6]
  · exact K_box4 6 (by norm_num) s.re s.im (45/64) (23/32) (279/20) (56740401/200000000) (1636459702183/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ6.2 (by norm_num)

theorem rcband_35_b34 (s : ℂ) (h1 : (45/64) ≤ s.re) (h2 : s.re ≤ (23/32)) (h3 : (279/20) ≤ s.im) (h4 : s.im ≤ (14)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hq := box_quad s.re s.im (45/64) (23/32) (279/20) (14) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 45 46 (303811839/500000000) (61424027/100000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (279/20) (14) (39677/4096) (868220647/50000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (39677/4096) _ _ _ _ (868220647/50000000000) cs35_15.1 cs35_15.2 hx2.1 hx2.2
  have t2 := tproj_lb (437899/1000000) (28091/31250) 2 (s.re - 1) s.im s.re s.im (303811839/500000000) (61424027/100000000) _ _ _ _ (3971142763/320000000) (79754297/6400000) (127230201/20000000) (12794901/2000000) (-38289892473/3125000000) (-884024313831/500000000000) (-1076518588939/125000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 45 46 (90802769/200000000) (230937321/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (279/20) (14) (31443/2048) (110178809/4000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (31443/2048) _ _ _ _ (110178809/4000000000) cs35_16.1 cs35_16.2 hx3.1 hx3.2
  have t3 := tproj_lb (437899/1000000) (28091/31250) 3 (s.re - 1) s.im s.re s.im (90802769/200000000) (230937321/500000000) _ _ _ _ (3971142763/320000000) (79754297/6400000) (127230201/20000000) (12794901/2000000) (-93969675981/7812500000) (407116388371/200000000000) (-184611970291/40000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ4 := rpowN_encl 4 (by norm_num) s.re 45 46 (73841307/200000000) (94322777/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx4 := phase_boundN 4 (6931471803/5000000000) (108304247/78125000) log4_encl s.im (279/20) (14) (39677/2048) (868220647/25000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc4 := trig_shift (s.im * Real.log ((4:ℕ):ℝ)) (39677/2048) _ _ _ _ (868220647/25000000000) cs35_17.1 cs35_17.2 hx4.1 hx4.2
  have t4 := tproj_lb (437899/1000000) (28091/31250) 4 (s.re - 1) s.im s.re s.im (73841307/200000000) (94322777/250000000) _ _ _ _ (3971142763/320000000) (79754297/6400000) (127230201/20000000) (12794901/2000000) (5156937421487/500000000000) (2961918352267/1000000000000) (4901509604991/1000000000000) hρ4 (by norm_num) hc4.1 hc4.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ5 := rpowN_encl 5 (by norm_num) s.re 45 46 (314496131/1000000000) (322505197/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx5 := phase_boundN 5 (8047189559/5000000000) (16094379131/10000000000) log5n_encl s.im (279/20) (14) (92127/4096) (8056897953/200000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc5 := trig_shift (s.im * Real.log ((5:ℕ):ℝ)) (92127/4096) _ _ _ _ (8056897953/200000000000) cs35_18.1 cs35_18.2 hx5.1 hx5.2
  have t5 := tproj_lb (437899/1000000) (28091/31250) 5 (s.re - 1) s.im s.re s.im (314496131/1000000000) (322505197/1000000000) _ _ _ _ (3971142763/320000000) (79754297/6400000) (127230201/20000000) (12794901/2000000) (-2858337486221/250000000000) (-166464536459/50000000000) (-476102833883/100000000000) hρ5 (by norm_num) hc5.1 hc5.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ6 := rpowN_encl 6 (by norm_num) s.re 45 46 (275869563/1000000000) (56740401/200000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx6 := phase_boundN 6 (8958797343/5000000000) (8958797349/5000000000) log6_encl s.im (279/20) (14) (102563/4096) (1793506213/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc6 := trig_shift (s.im * Real.log ((6:ℕ):ℝ)) (102563/4096) _ _ _ _ (1793506213/40000000000) cs35_19.1 cs35_19.2 hx6.1 hx6.2
  have t6 := tproj_lb (437899/1000000) (28091/31250) 6 ((s.re - 1)/2 + 6 + (s.re^2 - s.re - s.im^2)/(12*6)) (s.im/2 + (2*s.re*s.im - s.im)/(12*6)) s.re s.im (275869563/1000000000) (56740401/200000000) _ _ _ _ (3854865420469/500000000000) (3874940026937/500000000000) (253864856601/1000000000000) (73037348877/250000000000) (1832691509137/250000000000) (-10053633539/250000000000) (2011241256993/1000000000000) hρ6 (by norm_num) hc6.1 hc6.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN4 5 s (by linarith) hs1 (437899/1000000) (28091/31250) (667047844371/500000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3, t4, t5, t6]
  · exact K_box4 6 (by norm_num) s.re s.im (45/64) (23/32) (14) (56740401/200000000) (667047844371/500000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ6.2 (by norm_num)

theorem rcband_35_b35 (s : ℂ) (h1 : (23/32) ≤ s.re) (h2 : s.re ≤ (47/64)) (h3 : (139/10) ≤ s.im) (h4 : s.im ≤ (14)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hq := box_quad s.re s.im (23/32) (47/64) (139/10) (14) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 46 47 (150269591/250000000) (607623681/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (139/10) (14) (19803/2048) (1734389379/50000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (19803/2048) _ _ _ _ (1734389379/50000000000) cs35_20.1 cs35_20.2 hx2.1 hx2.2
  have t2 := tproj_lb (460183/1000000) (887711/1000000) 2 (s.re - 1) s.im s.re s.im (150269591/250000000) (607623681/1000000000) _ _ _ _ (1953561029/160000000) (157513189/12800000) (2122349419/320000000) (214151383/32000000) (-6183061437163/500000000000) (-463287484453/250000000000) (-1727993377451/200000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 46 47 (111571709/250000000) (56751731/125000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (139/10) (14) (31387/2048) (2748639319/50000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (31387/2048) _ _ _ _ (2748639319/50000000000) cs35_21.1 cs35_21.2 hx3.1 hx3.2
  have t3 := tproj_lb (460183/1000000) (887711/1000000) 3 (s.re - 1) s.im s.re s.im (111571709/250000000) (56751731/125000000) _ _ _ _ (1953561029/160000000) (157513189/12800000) (2122349419/320000000) (214151383/32000000) (-12093935540789/1000000000000) (2109497903853/1000000000000) (-2266536475831/500000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ4 := rpowN_encl 4 (by norm_num) s.re 46 47 (451619/1250000) (184603269/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx4 := phase_boundN 4 (6931471803/5000000000) (108304247/78125000) log4_encl s.im (139/10) (14) (19803/1024) (1734389379/25000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc4 := trig_shift (s.im * Real.log ((4:ℕ):ℝ)) (19803/1024) _ _ _ _ (1734389379/25000000000) cs35_22.1 cs35_22.2 hx4.1 hx4.2
  have t4 := tproj_lb (460183/1000000) (887711/1000000) 4 (s.re - 1) s.im s.re s.im (451619/1250000) (184603269/500000000) _ _ _ _ (1953561029/160000000) (157513189/12800000) (2122349419/320000000) (214151383/32000000) (9929958965307/1000000000000) (2657190972401/1000000000000) (2273838427087/500000000000) hρ4 (by norm_num) hc4.1 hc4.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ5 := rpowN_encl 5 (by norm_num) s.re 46 47 (61337193/200000000) (157248067/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx5 := phase_boundN 5 (8047189559/5000000000) (16094379131/10000000000) log5n_encl s.im (139/10) (14) (45981/2048) (8047318223/100000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc5 := trig_shift (s.im * Real.log ((5:ℕ):ℝ)) (45981/2048) _ _ _ _ (8047318223/100000000000) cs35_23.1 cs35_23.2 hx5.1 hx5.2
  have t5 := tproj_lb (460183/1000000) (887711/1000000) 5 (s.re - 1) s.im s.re s.im (61337193/200000000) (157248067/500000000) _ _ _ _ (1953561029/160000000) (157513189/12800000) (2122349419/320000000) (214151383/32000000) (-12014055776783/1000000000000) (-1756312654217/500000000000) (-305192573447/62500000000) hρ5 (by norm_num) hc5.1 hc5.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ6 := rpowN_encl 6 (by norm_num) s.re 46 47 (134126681/500000000) (137934783/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx6 := phase_boundN 6 (8958797343/5000000000) (8958797349/5000000000) log6_encl s.im (139/10) (14) (25595/1024) (2241514349/25000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc6 := trig_shift (s.im * Real.log ((6:ℕ):ℝ)) (25595/1024) _ _ _ _ (2241514349/25000000000) cs35_24.1 cs35_24.2 hx6.1 hx6.2
  have t6 := tproj_lb (460183/1000000) (887711/1000000) 6 ((s.re - 1)/2 + 6 + (s.re^2 - s.re - s.im^2)/(12*6)) (s.im/2 + (2*s.re*s.im - s.im)/(12*6)) s.re s.im (134126681/500000000) (137934783/500000000) _ _ _ _ (7686941482907/1000000000000) (484920815041/62500000000) (41332572423/100000000000) (480832086169/1000000000000) (6925043564699/1000000000000) (-109077216763/1000000000000) (114275368007/62500000000) hρ6 (by norm_num) hc6.1 hc6.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN4 5 s (by linarith) hs1 (460183/1000000) (887711/1000000) (529718159467/1000000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3, t4, t5, t6]
  · exact K_box4 6 (by norm_num) s.re s.im (23/32) (47/64) (14) (137934783/500000000) (529718159467/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ6.2 (by norm_num)

theorem rcband_35_b36 (s : ℂ) (h1 : (47/64) ≤ s.re) (h2 : s.re ≤ (3/4)) (h3 : (139/10) ≤ s.im) (h4 : s.im ≤ (14)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hq := box_quad s.re s.im (47/64) (3/4) (139/10) (14) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 47 48 (148650889/250000000) (601078367/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (139/10) (14) (19803/2048) (1734389379/50000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (19803/2048) _ _ _ _ (1734389379/50000000000) cs35_20.1 cs35_20.2 hx2.1 hx2.2
  have t2 := tproj_lb (432077/1000000) (36069/40000) 2 (s.re - 1) s.im s.re s.im (148650889/250000000) (601078367/1000000000) _ _ _ _ (794829251/64000000) (50064523/4000000) (124626031/20000000) (402470317/64000000) (-12577568585701/1000000000000) (-1741379935239/1000000000000) (-2151702548531/250000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 47 48 (54836417/125000000) (446286839/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (139/10) (14) (31387/2048) (2748639319/50000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (31387/2048) _ _ _ _ (2748639319/50000000000) cs35_21.1 cs35_21.2 hx3.1 hx3.2
  have t3 := tproj_lb (432077/1000000) (36069/40000) 3 (s.re - 1) s.im s.re s.im (54836417/125000000) (446286839/1000000000) _ _ _ _ (794829251/64000000) (50064523/4000000) (124626031/20000000) (402470317/64000000) (-12300727178697/1000000000000) (1981942078389/1000000000000) (-4605137984737/1000000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ4 := rpowN_encl 4 (by norm_num) s.re 47 48 (353553389/1000000000) (361295203/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx4 := phase_boundN 4 (6931471803/5000000000) (108304247/78125000) log4_encl s.im (139/10) (14) (19803/1024) (1734389379/25000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc4 := trig_shift (s.im * Real.log ((4:ℕ):ℝ)) (19803/1024) _ _ _ _ (1734389379/25000000000) cs35_22.1 cs35_22.2 hx4.1 hx4.2
  have t4 := tproj_lb (432077/1000000) (36069/40000) 4 (s.re - 1) s.im s.re s.im (353553389/1000000000) (361295203/1000000000) _ _ _ _ (794829251/64000000) (50064523/4000000) (124626031/20000000) (402470317/64000000) (1010030110359/100000000000) (2496517578377/1000000000000) (4453647935627/1000000000000) hρ4 (by norm_num) hc4.1 hc4.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ5 := rpowN_encl 5 (by norm_num) s.re 47 48 (59813951/200000000) (19167873/62500000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx5 := phase_boundN 5 (8047189559/5000000000) (16094379131/10000000000) log5n_encl s.im (139/10) (14) (45981/2048) (8047318223/100000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc5 := trig_shift (s.im * Real.log ((5:ℕ):ℝ)) (45981/2048) _ _ _ _ (8047318223/100000000000) cs35_23.1 cs35_23.2 hx5.1 hx5.2
  have t5 := tproj_lb (432077/1000000) (36069/40000) 5 (s.re - 1) s.im s.re s.im (59813951/200000000) (19167873/62500000) _ _ _ _ (794829251/64000000) (50064523/4000000) (124626031/20000000) (402470317/64000000) (-6109740783777/500000000000) (-3300766498873/1000000000000) (-4759842301853/1000000000000) hρ5 (by norm_num) hc5.1 hc5.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ6 := rpowN_encl 6 (by norm_num) s.re 47 48 (260847429/1000000000) (53650673/200000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx6 := phase_boundN 6 (8958797343/5000000000) (8958797349/5000000000) log6_encl s.im (139/10) (14) (25595/1024) (2241514349/25000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc6 := trig_shift (s.im * Real.log ((6:ℕ):ℝ)) (25595/1024) _ _ _ _ (2241514349/25000000000) cs35_24.1 cs35_24.2 hx6.1 hx6.2
  have t6 := tproj_lb (432077/1000000) (36069/40000) 6 ((s.re - 1)/2 + 6 + (s.re^2 - s.re - s.im^2)/(12*6)) (s.im/2 + (2*s.re*s.im - s.im)/(12*6)) s.re s.im (260847429/1000000000) (53650673/200000000) _ _ _ _ (770628670957/100000000000) (1944400813863/250000000000) (166503724869/1000000000000) (58273924753/250000000000) (6942471372327/1000000000000) (-13219495339/250000000000) (179713272289/100000000000) hρ6 (by norm_num) hc6.1 hc6.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN4 5 s (by linarith) hs1 (432077/1000000) (36069/40000) (349098612339/500000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3, t4, t5, t6]
  · exact K_box4 6 (by norm_num) s.re s.im (47/64) (3/4) (14) (53650673/200000000) (349098612339/500000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ6.2 (by norm_num)

theorem rcband_35_b37 (s : ℂ) (h1 : (3/4) ≤ s.re) (h2 : s.re ≤ (13/16)) (h3 : (139/10) ≤ s.im) (h4 : s.im ≤ (14)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hq := box_quad s.re s.im (3/4) (13/16) (139/10) (14) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 48 52 (142348579/250000000) (594603559/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (139/10) (14) (19803/2048) (1734389379/50000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (19803/2048) _ _ _ _ (1734389379/50000000000) cs35_20.1 cs35_20.2 hx2.1 hx2.2
  have t2 := tproj_lb (46261/125000) (928889/1000000) 2 (s.re - 1) s.im s.re s.im (142348579/250000000) (594603559/1000000000) _ _ _ _ (128190351/10000000) (25870109/2000000) (425471191/80000000) (21653817/4000000) (-12998548703523/1000000000000) (-1499043118557/1000000000000) (-8620319694339/1000000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 48 52 (6399691/15625000) (438691339/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (139/10) (14) (31387/2048) (2748639319/50000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (31387/2048) _ _ _ _ (2748639319/50000000000) cs35_21.1 cs35_21.2 hx3.1 hx3.2
  have t3 := tproj_lb (46261/125000) (928889/1000000) 3 (s.re - 1) s.im s.re s.im (6399691/15625000) (438691339/1000000000) _ _ _ _ (128190351/10000000) (25870109/2000000) (425471191/80000000) (21653817/4000000) (-12712441218791/1000000000000) (1691579298921/1000000000000) (-2417378336281/500000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ4 := rpowN_encl 4 (by norm_num) s.re 48 52 (324209887/1000000000) (22097087/62500000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx4 := phase_boundN 4 (6931471803/5000000000) (108304247/78125000) log4_encl s.im (139/10) (14) (19803/1024) (1734389379/25000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc4 := trig_shift (s.im * Real.log ((4:ℕ):ℝ)) (19803/1024) _ _ _ _ (1734389379/25000000000) cs35_22.1 cs35_22.2 hx4.1 hx4.2
  have t4 := tproj_lb (46261/125000) (928889/1000000) 4 (s.re - 1) s.im s.re s.im (324209887/1000000000) (22097087/62500000) _ _ _ _ (128190351/10000000) (25870109/2000000) (425471191/80000000) (21653817/4000000) (2085094706591/200000000000) (1065383671153/500000000000) (4070857435313/1000000000000) hρ4 (by norm_num) hc4.1 hc4.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ5 := rpowN_encl 5 (by norm_num) s.re 48 52 (270449927/1000000000) (149534879/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx5 := phase_boundN 5 (8047189559/5000000000) (16094379131/10000000000) log5n_encl s.im (139/10) (14) (45981/2048) (8047318223/100000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc5 := trig_shift (s.im * Real.log ((5:ℕ):ℝ)) (45981/2048) _ _ _ _ (8047318223/100000000000) cs35_23.1 cs35_23.2 hx5.1 hx5.2
  have t5 := tproj_lb (46261/125000) (928889/1000000) 5 (s.re - 1) s.im s.re s.im (270449927/1000000000) (149534879/500000000) _ _ _ _ (128190351/10000000) (25870109/2000000) (425471191/80000000) (21653817/4000000) (-1262847625957/100000000000) (-2841419730393/1000000000000) (-1156644512501/250000000000) hρ5 (by norm_num) hc5.1 hc5.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ6 := rpowN_encl 6 (by norm_num) s.re 48 52 (233212651/1000000000) (32605929/125000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx6 := phase_boundN 6 (8958797343/5000000000) (8958797349/5000000000) log6_encl s.im (139/10) (14) (25595/1024) (2241514349/25000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc6 := trig_shift (s.im * Real.log ((6:ℕ):ℝ)) (25595/1024) _ _ _ _ (2241514349/25000000000) cs35_24.1 cs35_24.2 hx6.1 hx6.2
  have t6 := tproj_lb (46261/125000) (928889/1000000) 6 ((s.re - 1)/2 + 6 + (s.re^2 - s.re - s.im^2)/(12*6)) (s.im/2 + (2*s.re*s.im - s.im)/(12*6)) s.re s.im (233212651/1000000000) (32605929/125000000) _ _ _ _ (7711283592361/1000000000000) (7807037134393/1000000000000) (-47975254039/125000000000) (-290569643229/1000000000000) (1736743246179/250000000000) (13810130903/1000000000000) (1623342683429/1000000000000) hρ6 (by norm_num) hc6.1 hc6.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN4 5 s (by linarith) hs1 (46261/125000) (928889/1000000) (431580801837/1000000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3, t4, t5, t6]
  · exact K_box4 6 (by norm_num) s.re s.im (3/4) (13/16) (14) (32605929/125000000) (431580801837/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ6.2 (by norm_num)

theorem rcband_35_b38 (s : ℂ) (h1 : (13/16) ≤ s.re) (h2 : s.re ≤ (7/8)) (h3 : (139/10) ≤ s.im) (h4 : s.im ≤ (14)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hq := box_quad s.re s.im (13/16) (7/8) (139/10) (14) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 52 56 (109050773/200000000) (569394319/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (139/10) (14) (19803/2048) (1734389379/50000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (19803/2048) _ _ _ _ (1734389379/50000000000) cs35_20.1 cs35_20.2 hx2.1 hx2.2
  have t2 := tproj_lb (291971/1000000) (478161/500000) 2 (s.re - 1) s.im s.re s.im (109050773/200000000) (569394319/1000000000) _ _ _ _ (1059050499/80000000) (106816093/8000000) (83558743/20000000) (6827047/1600000) (-13417552542787/1000000000000) (-29538781273/25000000000) (-8312646762629/1000000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 52 56 (76480179/200000000) (409580227/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (139/10) (14) (31387/2048) (2748639319/50000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (31387/2048) _ _ _ _ (2748639319/50000000000) cs35_21.1 cs35_21.2 hx3.1 hx3.2
  have t3 := tproj_lb (291971/1000000) (478161/500000) 3 (s.re - 1) s.im s.re s.im (76480179/200000000) (409580227/1000000000) _ _ _ _ (1059050499/80000000) (106816093/8000000) (83558743/20000000) (6827047/1600000) (-13122222479653/1000000000000) (332211070673/250000000000) (-4830334519009/1000000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ4 := rpowN_encl 4 (by norm_num) s.re 52 56 (297301777/1000000000) (32420989/100000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx4 := phase_boundN 4 (6931471803/5000000000) (108304247/78125000) log4_encl s.im (139/10) (14) (19803/1024) (1734389379/25000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc4 := trig_shift (s.im * Real.log ((4:ℕ):ℝ)) (19803/1024) _ _ _ _ (1734389379/25000000000) cs35_22.1 cs35_22.2 hx4.1 hx4.2
  have t4 := tproj_lb (291971/1000000) (478161/500000) 4 (s.re - 1) s.im s.re s.im (297301777/1000000000) (32420989/100000000) _ _ _ _ (1059050499/80000000) (106816093/8000000) (83558743/20000000) (6827047/1600000) (168223692547/15625000000) (1673854724031/1000000000000) (924621239617/250000000000) hρ4 (by norm_num) hc4.1 hc4.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ5 := rpowN_encl 5 (by norm_num) s.re 52 56 (244568907/1000000000) (27044993/100000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx5 := phase_boundN 5 (8047189559/5000000000) (16094379131/10000000000) log5n_encl s.im (139/10) (14) (45981/2048) (8047318223/100000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc5 := trig_shift (s.im * Real.log ((5:ℕ):ℝ)) (45981/2048) _ _ _ _ (8047318223/100000000000) cs35_23.1 cs35_23.2 hx5.1 hx5.2
  have t5 := tproj_lb (291971/1000000) (478161/500000) 5 (s.re - 1) s.im s.re s.im (244568907/1000000000) (27044993/100000000) _ _ _ _ (1059050499/80000000) (106816093/8000000) (83558743/20000000) (6827047/1600000) (-3258887734563/250000000000) (-2239617390103/1000000000000) (-2065584102571/500000000000) hρ5 (by norm_num) hc5.1 hc5.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ6 := rpowN_encl 6 (by norm_num) s.re 52 56 (104252783/500000000) (116606327/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx6 := phase_boundN 6 (8958797343/5000000000) (8958797349/5000000000) log6_encl s.im (139/10) (14) (25595/1024) (2241514349/25000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc6 := trig_shift (s.im * Real.log ((6:ℕ):ℝ)) (25595/1024) _ _ _ _ (2241514349/25000000000) cs35_24.1 cs35_24.2 hx6.1 hx6.2
  have t6 := tproj_lb (291971/1000000) (478161/500000) 6 ((s.re - 1)/2 + 6 + (s.re^2 - s.re - s.im^2)/(12*6)) (s.im/2 + (2*s.re*s.im - s.im)/(12*6)) s.re s.im (104252783/500000000) (116606327/500000000) _ _ _ _ (7690853443999/1000000000000) (7783355836971/1000000000000) (-20920360333/20000000000) (-956556240559/1000000000000) (6928567788351/1000000000000) (11365749319/250000000000) (727062118129/500000000000) hρ6 (by norm_num) hc6.1 hc6.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN4 5 s (by linarith) hs1 (291971/1000000) (478161/500000) (558295472723/500000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3, t4, t5, t6]
  · exact K_box4 6 (by norm_num) s.re s.im (13/16) (7/8) (14) (116606327/500000000) (558295472723/500000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ6.2 (by norm_num)

theorem rcband_35_b39 (s : ℂ) (h1 : (7/8) ≤ s.re) (h2 : s.re ≤ (1)) (h3 : (139/10) ≤ s.im) (h4 : s.im ≤ (14)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hq := box_quad s.re s.im (7/8) (1) (139/10) (14) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 56 64 (499999999/1000000000) (136313467/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (139/10) (14) (19803/2048) (1734389379/50000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (19803/2048) _ _ _ _ (1734389379/50000000000) cs35_20.1 cs35_20.2 hx2.1 hx2.2
  have t2 := tproj_lb (52631/250000) (488743/500000) 2 (s.re - 1) s.im s.re s.im (499999999/1000000000) (136313467/250000000) _ _ _ _ (135607399/10000000) (3421201/250000) (7315709/2500000) (12278087/4000000) (-53718665989/3906250000) (-424991626797/500000000000) (-7961776122819/1000000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 56 64 (83333333/250000000) (191200449/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (139/10) (14) (31387/2048) (2748639319/50000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (31387/2048) _ _ _ _ (2748639319/50000000000) cs35_21.1 cs35_21.2 hx3.1 hx3.2
  have t3 := tproj_lb (52631/250000) (488743/500000) 3 (s.re - 1) s.im s.re s.im (83333333/250000000) (191200449/500000000) _ _ _ _ (135607399/10000000) (3421201/250000) (7315709/2500000) (12278087/4000000) (-3362321868081/250000000000) (930740480717/1000000000000) (-2393551805623/500000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ4 := rpowN_encl 4 (by norm_num) s.re 56 64 (249999999/1000000000) (14865089/50000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx4 := phase_boundN 4 (6931471803/5000000000) (108304247/78125000) log4_encl s.im (139/10) (14) (19803/1024) (1734389379/25000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc4 := trig_shift (s.im * Real.log ((4:ℕ):ℝ)) (19803/1024) _ _ _ _ (1734389379/25000000000) cs35_22.1 cs35_22.2 hx4.1 hx4.2
  have t4 := tproj_lb (52631/250000) (488743/500000) 4 (s.re - 1) s.im s.re s.im (249999999/1000000000) (14865089/50000000) _ _ _ _ (135607399/10000000) (3421201/250000) (7315709/2500000) (12278087/4000000) (11028687714159/1000000000000) (1172390452957/1000000000000) (3050269529577/1000000000000) hρ4 (by norm_num) hc4.1 hc4.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ5 := rpowN_encl 5 (by norm_num) s.re 56 64 (199999999/1000000000) (24456891/100000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx5 := phase_boundN 5 (8047189559/5000000000) (16094379131/10000000000) log5n_encl s.im (139/10) (14) (45981/2048) (8047318223/100000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc5 := trig_shift (s.im * Real.log ((5:ℕ):ℝ)) (45981/2048) _ _ _ _ (8047318223/100000000000) cs35_23.1 cs35_23.2 hx5.1 hx5.2
  have t5 := tproj_lb (52631/250000) (488743/500000) 5 (s.re - 1) s.im s.re s.im (199999999/1000000000) (24456891/100000000) _ _ _ _ (135607399/10000000) (3421201/250000) (7315709/2500000) (12278087/4000000) (-13360455685043/1000000000000) (-1611133900933/1000000000000) (-366158534601/100000000000) hρ5 (by norm_num) hc5.1 hc5.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ6 := rpowN_encl 6 (by norm_num) s.re 56 64 (33333333/200000000) (208505569/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx6 := phase_boundN 6 (8958797343/5000000000) (8958797349/5000000000) log6_encl s.im (139/10) (14) (25595/1024) (2241514349/25000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc6 := trig_shift (s.im * Real.log ((6:ℕ):ℝ)) (25595/1024) _ _ _ _ (2241514349/25000000000) cs35_24.1 cs35_24.2 hx6.1 hx6.2
  have t6 := tproj_lb (52631/250000) (488743/500000) 6 ((s.re - 1)/2 + 6 + (s.re^2 - s.re - s.im^2)/(12*6)) (s.im/2 + (2*s.re*s.im - s.im)/(12*6)) s.re s.im (33333333/200000000) (208505569/1000000000) _ _ _ _ (1902908214887/250000000000) (483167338507/62500000000) (-437058887639/250000000000) (-1626800895399/1000000000000) (107143737833/15625000000) (38659119841/500000000000) (72234556163/62500000000) hρ6 (by norm_num) hc6.1 hc6.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN4 5 s (by linarith) hs1 (52631/250000) (488743/500000) (135629724811/100000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3, t4, t5, t6]
  · exact K_box4 6 (by norm_num) s.re s.im (7/8) (1) (14) (208505569/1000000000) (135629724811/100000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ6.2 (by norm_num)

set_option maxHeartbeats 8000000 in
theorem rcband_35 (s : ℂ) (h1 : (1/2) ≤ s.re) (h2 : s.re ≤ 1) (h3 : (139/10) ≤ s.im) (h4 : s.im ≤ (14)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  rcases le_total s.re (3/4) with hh | hh
  · 
    rcases le_total s.re (5/8) with hh | hh
    · 
      rcases le_total s.re (9/16) with hh | hh
      · 
        rcases le_total s.re (17/32) with hh | hh
        · 
          rcases le_total s.re (33/64) with hh | hh
          · 
            rcases le_total s.im (279/20) with hh | hh
            · 
              exact rcband_35_b0 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
            · 
              rcases le_total s.im (559/40) with hh | hh
              · 
                exact rcband_35_b1 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
              · 
                exact rcband_35_b2 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
          · 
            rcases le_total s.im (279/20) with hh | hh
            · 
              exact rcband_35_b3 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
            · 
              rcases le_total s.im (559/40) with hh | hh
              · 
                exact rcband_35_b4 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
              · 
                exact rcband_35_b5 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
        · 
          rcases le_total s.re (35/64) with hh | hh
          · 
            rcases le_total s.im (279/20) with hh | hh
            · 
              exact rcband_35_b6 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
            · 
              rcases le_total s.im (559/40) with hh | hh
              · 
                exact rcband_35_b7 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
              · 
                exact rcband_35_b8 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
          · 
            rcases le_total s.im (279/20) with hh | hh
            · 
              exact rcband_35_b9 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
            · 
              rcases le_total s.im (559/40) with hh | hh
              · 
                exact rcband_35_b10 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
              · 
                exact rcband_35_b11 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
      · 
        rcases le_total s.re (19/32) with hh | hh
        · 
          rcases le_total s.re (37/64) with hh | hh
          · 
            rcases le_total s.im (279/20) with hh | hh
            · 
              exact rcband_35_b12 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
            · 
              rcases le_total s.im (559/40) with hh | hh
              · 
                exact rcband_35_b13 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
              · 
                exact rcband_35_b14 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
          · 
            rcases le_total s.im (279/20) with hh | hh
            · 
              exact rcband_35_b15 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
            · 
              rcases le_total s.im (559/40) with hh | hh
              · 
                exact rcband_35_b16 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
              · 
                exact rcband_35_b17 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
        · 
          rcases le_total s.re (39/64) with hh | hh
          · 
            rcases le_total s.im (279/20) with hh | hh
            · 
              exact rcband_35_b18 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
            · 
              rcases le_total s.im (559/40) with hh | hh
              · 
                exact rcband_35_b19 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
              · 
                exact rcband_35_b20 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
          · 
            rcases le_total s.im (279/20) with hh | hh
            · 
              exact rcband_35_b21 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
            · 
              exact rcband_35_b22 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
    · 
      rcases le_total s.re (11/16) with hh | hh
      · 
        rcases le_total s.re (21/32) with hh | hh
        · 
          rcases le_total s.re (41/64) with hh | hh
          · 
            rcases le_total s.im (279/20) with hh | hh
            · 
              exact rcband_35_b23 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
            · 
              exact rcband_35_b24 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
          · 
            rcases le_total s.im (279/20) with hh | hh
            · 
              exact rcband_35_b25 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
            · 
              exact rcband_35_b26 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
        · 
          rcases le_total s.re (43/64) with hh | hh
          · 
            rcases le_total s.im (279/20) with hh | hh
            · 
              exact rcband_35_b27 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
            · 
              exact rcband_35_b28 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
          · 
            rcases le_total s.im (279/20) with hh | hh
            · 
              exact rcband_35_b29 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
            · 
              exact rcband_35_b30 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
      · 
        rcases le_total s.re (23/32) with hh | hh
        · 
          rcases le_total s.re (45/64) with hh | hh
          · 
            rcases le_total s.im (279/20) with hh | hh
            · 
              exact rcband_35_b31 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
            · 
              exact rcband_35_b32 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
          · 
            rcases le_total s.im (279/20) with hh | hh
            · 
              exact rcband_35_b33 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
            · 
              exact rcband_35_b34 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
        · 
          rcases le_total s.re (47/64) with hh | hh
          · 
            exact rcband_35_b35 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
          · 
            exact rcband_35_b36 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
  · 
    rcases le_total s.re (7/8) with hh | hh
    · 
      rcases le_total s.re (13/16) with hh | hh
      · 
        exact rcband_35_b37 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
      · 
        exact rcband_35_b38 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
    · 
      exact rcband_35_b39 s (by linarith) (by linarith) (by linarith) (by linarith) hs1

end EM

#print axioms EM.rcband_35
