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


noncomputable def Re2 (σ t : ℝ) : ℝ := (σ-1) + (2:ℝ)^(-σ)/2*((σ+3)*Real.cos (t*Real.log 2) + t*Real.sin (t*Real.log 2))
noncomputable def Im2 (σ t : ℝ) : ℝ := t + (2:ℝ)^(-σ)/2*(t*Real.cos (t*Real.log 2) - (σ+3)*Real.sin (t*Real.log 2))
/-- Real-inequality certificate for the N = 2 second-order Euler-Maclaurin criterion. -/
def CE2 (σ t : ℝ) : Prop :=
  (σ^2+t^2)*((σ+1)^2+t^2)*((σ-1)^2+t^2)*((2:ℝ)^(-σ))^2*(σ+3)^2 < 2304*(σ+1)^2*(Re2 σ t^2 + Im2 σ t^2)

theorem zeta_ne_zero_E2 (s : ℂ) (h0 : 0 < s.re) (h1 : s ≠ 1) (hC : CE2 s.re s.im) :
    riemannZeta s ≠ 0 := by
  apply zeta_ne_zero_EM2 2 (by norm_num) s h0 h1
  have hu : s - 1 ≠ 0 := sub_ne_zero.2 h1
  set w : ℂ := (2:ℂ)^(-s) with hw
  have h2 : (2:ℂ)^(1-s) = 2*w := by
    rw [hw, Complex.cpow_sub _ _ (by norm_num), Complex.cpow_neg, Complex.cpow_one]; ring
  have h3 : (1:ℂ)/(((1:ℕ):ℂ)+1)^s = w := by
    rw [hw, Complex.cpow_neg]; norm_num
  have hsum : ∑ n ∈ Finset.range 2, 1 / ((n : ℂ) + 1) ^ s - ((2:ℕ):ℂ) ^ (-s) / 2 + ((2:ℕ) : ℂ) ^ (1 - s) / (s - 1)
      = ((s - 1) + w * (s + 3) / 2) / (s - 1) := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.cast_ofNat, h2]
    simp only [Nat.cast_zero, zero_add, Complex.one_cpow, div_one]
    rw [h3, ← hw]
    field_simp
    ring
  rw [hsum, norm_div]
  have hwre : w.re = (2:ℝ)^(-s.re)*Real.cos (s.im*Real.log 2) := by rw [hw, w_eq]
  have hwim : w.im = -((2:ℝ)^(-s.re)*Real.sin (s.im*Real.log 2)) := by rw [hw, w_eq]
  have hQ : ‖(s - 1) + w * (s + 3) / 2‖^2 = Re2 s.re s.im ^2 + Im2 s.re s.im ^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.one_re, Complex.add_im,
      Complex.sub_im, Complex.mul_im, Complex.one_im, Complex.div_re, Complex.div_im, hwre, hwim]
    unfold Re2 Im2
    norm_num
    ring
  have hs2 : ‖s‖^2 = s.re^2 + s.im^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hp2 : ‖s + 1‖^2 = (s.re+1)^2 + s.im^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have hu2 : ‖s - 1‖^2 = (s.re-1)^2 + s.im^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have hun : 0 < ‖s - 1‖ := norm_pos_iff.2 hu
  set r : ℝ := (2:ℝ)^(-s.re) with hr
  have hrp : 0 < r := by positivity
  have hr1 : ((2:ℕ):ℝ) ^ (-(s.re+1)) = r / 2 := by
    rw [hr, show -(s.re+1) = -s.re + (-1) by ring, Real.rpow_add (by norm_num), Real.rpow_neg_one]; norm_num; ring
  have hr2 : ((2:ℕ):ℝ) ^ (-(s.re+2)) = r / 4 := by
    rw [hr, show -(s.re+2) = -s.re + (-2) by ring, Real.rpow_add (by norm_num),
      show (-2:ℝ) = ((-2:ℤ):ℝ) by norm_num, Real.rpow_intCast]; norm_num; ring
  rw [hr1, hr2]
  have hK : ‖s‖ * ‖s + 1‖ / 12 * (r / 4 + r / 2 / (s.re + 1)) =
      ‖s‖ * ‖s + 1‖ * r * (s.re + 3) / (48 * (s.re + 1)) := by
    field_simp; ring
  rw [hK, div_lt_div_iff₀ (by positivity) hun]
  have hA : 0 ≤ ‖(s - 1) + w * (s + 3) / 2‖ * (48 * (s.re + 1)) := by positivity
  apply lt_of_pow_lt_pow_left₀ 2 hA
  have e1 : (‖s‖ * ‖s + 1‖ * r * (s.re + 3) * ‖s - 1‖)^2 =
      (s.re^2+s.im^2)*((s.re+1)^2+s.im^2)*((s.re-1)^2+s.im^2)*r^2*(s.re+3)^2 := by
    rw [mul_pow, mul_pow, mul_pow, mul_pow, hs2, hp2, hu2]; ring
  have e2 : (‖(s - 1) + w * (s + 3) / 2‖ * (48 * (s.re + 1)))^2 =
      2304*(s.re+1)^2*(Re2 s.re s.im ^2 + Im2 s.re s.im ^2) := by
    rw [mul_pow, hQ]; ring
  rw [e1, e2]
  unfold CE2 at hC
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


/-- Cauchy-Schwarz floor: a positive projection bounds the modulus. -/
theorem proj_floor (X Y α β ℓ : ℝ) (hab : α^2 + β^2 ≤ 1) (hl : 0 ≤ ℓ) (h : ℓ ≤ α*X + β*Y) :
    ℓ^2 ≤ X^2 + Y^2 := by
  have h1 : (α*X + β*Y)^2 ≤ (α^2+β^2)*(X^2+Y^2) := by nlinarith [sq_nonneg (α*Y - β*X)]
  have h2 : (α^2+β^2)*(X^2+Y^2) ≤ X^2 + Y^2 := by nlinarith [sq_nonneg X, sq_nonneg Y]
  have h3 : ℓ^2 ≤ (α*X + β*Y)^2 := pow_le_pow_left₀ hl h 2
  linarith

set_option maxHeartbeats 4000000 in
/-- Generic CE2 box step at one point (σ,τ): all constants are rationals checked by norm_num. -/
theorem boxE2_pt (σ τ a b t1 r0 r1 C0 C1 S0 S1 α β U0 U1 V0 V1 P0 R0 W0 ℓ K : ℝ)
    (ha : 0 < a) (h1 : a ≤ σ) (h2 : σ ≤ b) (hb : b ≤ 1) (h3 : 0 ≤ τ) (h4 : τ ≤ t1)
    (hr : r0 ≤ (2:ℝ)^(-σ) ∧ (2:ℝ)^(-σ) ≤ r1) (hr0 : 0 < r0)
    (hc : C0 ≤ Real.cos (τ * Real.log 2) ∧ Real.cos (τ * Real.log 2) ≤ C1)
    (hs : S0 ≤ Real.sin (τ * Real.log 2) ∧ Real.sin (τ * Real.log 2) ≤ S1)
    (hU : U0 ≤ α*(σ+3) + β*τ ∧ α*(σ+3) + β*τ ≤ U1)
    (hV : V0 ≤ α*τ - β*(σ+3) ∧ α*τ - β*(σ+3) ≤ V1)
    (hW : W0 ≤ α*(σ-1) + β*τ)
    (hab : α^2 + β^2 ≤ 1)
    (hP1 : P0 ≤ C0*U0) (hP2 : P0 ≤ C0*U1) (hP3 : P0 ≤ C1*U0) (hP4 : P0 ≤ C1*U1)
    (hR1 : R0 ≤ S0*V0) (hR2 : R0 ≤ S0*V1) (hR3 : R0 ≤ S1*V0) (hR4 : R0 ≤ S1*V1)
    (hl0 : 0 ≤ ℓ) (hl1 : ℓ ≤ W0 + r0*(P0+R0)/2) (hl2 : ℓ ≤ W0 + r1*(P0+R0)/2)
    (hK : (b^2+t1^2)*((b+1)^2+t1^2)*((1-a)^2+t1^2)*r1^2*(b+3)^2 ≤ K)
    (hfin : K < 2304*(a+1)^2*ℓ^2) : CE2 σ τ := by
  unfold CE2 Re2 Im2
  set r := (2:ℝ)^(-σ) with hrdef
  set c := Real.cos (τ * Real.log 2)
  set S := Real.sin (τ * Real.log 2)
  have hcU := mul_lb c (α*(σ+3) + β*τ) C0 C1 U0 U1 P0 hc.1 hc.2 hU.1 hU.2 hP1 hP2 hP3 hP4
  have hsV := mul_lb S (α*τ - β*(σ+3)) S0 S1 V0 V1 R0 hs.1 hs.2 hV.1 hV.2 hR1 hR2 hR3 hR4
  set X := c*(α*(σ+3) + β*τ) + S*(α*τ - β*(σ+3)) with hX
  have hX0 : P0 + R0 ≤ X := by rw [hX]; linarith
  have hrX : min (r0*(P0+R0)) (r1*(P0+R0)) ≤ r*X := by
    rcases le_total 0 (P0+R0) with h | h
    · have : r0*(P0+R0) ≤ r*X := by
        calc r0*(P0+R0) ≤ r*(P0+R0) := mul_le_mul_of_nonneg_right hr.1 h
          _ ≤ r*X := mul_le_mul_of_nonneg_left hX0 (by linarith [hr.1])
      exact (min_le_left _ _).trans this
    · have : r1*(P0+R0) ≤ r*X := by
        calc r1*(P0+R0) ≤ r*(P0+R0) := mul_le_mul_of_nonpos_right hr.2 h
          _ ≤ r*X := mul_le_mul_of_nonneg_left hX0 (by linarith [hr.1])
      exact (min_le_right _ _).trans this
  have hproj : ℓ ≤ α*((σ-1) + r/2*((σ+3)*c + τ*S)) + β*(τ + r/2*(τ*c - (σ+3)*S)) := by
    have e : α*((σ-1) + r/2*((σ+3)*c + τ*S)) + β*(τ + r/2*(τ*c - (σ+3)*S)) =
        (α*(σ-1) + β*τ) + r*X/2 := by rw [hX]; ring
    rw [e]
    rcases min_choice (r0*(P0+R0)) (r1*(P0+R0)) with hm | hm
    · rw [hm] at hrX; linarith
    · rw [hm] at hrX; linarith
  have hQ := proj_floor _ _ α β ℓ hab hl0 hproj
  have hrp : 0 < r := lt_of_lt_of_le hr0 hr.1
  have hr2 : r^2 ≤ r1^2 := pow_le_pow_left₀ hrp.le hr.2 2
  have hτ0 : 0 ≤ τ := h3
  have s1 : σ^2 ≤ b^2 := pow_le_pow_left₀ (by linarith) h2 2
  have s2 : τ^2 ≤ t1^2 := pow_le_pow_left₀ hτ0 h4 2
  have s3 : (σ+1)^2 ≤ (b+1)^2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have s4 : (1-σ)^2 ≤ (1-a)^2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have e4 : (σ+3)^2 ≤ (b+3)^2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have e5 : (a+1)^2 ≤ (σ+1)^2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have e1 : σ^2+τ^2 ≤ b^2+t1^2 := by linarith
  have e2 : (σ+1)^2+τ^2 ≤ (b+1)^2+t1^2 := by linarith
  have e3 : (σ-1)^2+τ^2 ≤ (1-a)^2+t1^2 := by
    have : (σ-1)^2 = (1-σ)^2 := by ring
    linarith
  have hL : (σ^2+τ^2)*((σ+1)^2+τ^2)*((σ-1)^2+τ^2)*r^2*(σ+3)^2 ≤
      (b^2+t1^2)*((b+1)^2+t1^2)*((1-a)^2+t1^2)*r1^2*(b+3)^2 := by
    have p1 : 0 ≤ σ^2+τ^2 := by positivity
    have p2 : 0 ≤ (σ+1)^2+τ^2 := by positivity
    have p3 : 0 ≤ (σ-1)^2+τ^2 := by positivity
    apply mul_le_mul _ e4 (by positivity) (by positivity)
    apply mul_le_mul _ hr2 (by positivity) (by positivity)
    apply mul_le_mul _ e3 p3 (by positivity)
    exact mul_le_mul e1 e2 p2 (by positivity)
  have hR : 2304*(a+1)^2*ℓ^2 ≤ 2304*(σ+1)^2*(((σ-1) + r/2*((σ+3)*c + τ*S))^2 + (τ + r/2*(τ*c - (σ+3)*S))^2) := by
    have := mul_le_mul e5 hQ (sq_nonneg ℓ) (by positivity)
    linarith
  linarith


theorem rpow_encl (σ : ℝ) (ka kb : ℕ) (r0 r1 : ℝ) (hr0 : 0 < r0) (hr1 : 0 < r1)
    (hr0' : r0^64 * 2^kb ≤ 1) (hr1' : 1 ≤ r1^64 * 2^ka)
    (h1 : (ka:ℝ)/64 ≤ σ) (h2 : σ ≤ (kb:ℝ)/64) : r0 ≤ (2:ℝ)^(-σ) ∧ (2:ℝ)^(-σ) ≤ r1 := by
  have hlo := two_rpow_lo r0 kb 64 hr0.le (by norm_num) (by exact_mod_cast hr0')
  have hhi := two_rpow_hi r1 ka 64 hr1.le (by norm_num) (by exact_mod_cast hr1')
  push_cast at hlo hhi
  constructor
  · exact le_trans hlo (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  · exact le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) hhi

theorem phase_bound (τ t0 t1 xc δ : ℝ) (h3 : t0 ≤ τ) (h4 : τ ≤ t1) (ht0 : 0 ≤ t0)
    (hlo : xc - δ ≤ t0 * (6931471803/10000000000)) (hhi : t1 * (6931471808/10000000000) ≤ xc + δ) :
    xc - δ ≤ τ * Real.log 2 ∧ τ * Real.log 2 ≤ xc + δ := by
  have l0 := Real.log_two_gt_d9
  have l1 := Real.log_two_lt_d9
  have hτ : 0 ≤ τ := le_trans ht0 h3
  constructor
  · nlinarith
  · nlinarith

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

theorem cs8_0_0 : ((741910087627/1000000000000) ≤ Real.cos (14373/2048) ∧ Real.cos (14373/2048) ≤ (7419105792377/10000000000000)) ∧ ((1676246662173/2500000000000) ≤ Real.sin (14373/2048) ∧ Real.sin (14373/2048) ≤ (67049951385871/100000000000000)) := by
  have h0 := trig_base (14373/16777216) (99999963303461/100000000000000) (24999990825867/25000000000000) (85669745453/100000000000000) (4283487273/5000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (14373/16777216) (99999963303461/100000000000000) (24999990825867/25000000000000) (85669745453/100000000000000) (4283487273/5000000000000) (19999985321387/20000000000000) (1999998532139/2000000000000) (9999985321387/10000000000000) (999998532139/1000000000000) (17133942803/10000000000000) (34267885609/20000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14373/16777216) = (14373/8388608) by norm_num] at h1
  have h2 := trig_dbl (14373/8388608) (9999985321387/10000000000000) (999998532139/1000000000000) (17133942803/10000000000000) (34267885609/20000000000000) (19999941285591/20000000000000) (6249981651751/6250000000000) (9999941285591/10000000000000) (3124981651751/3125000000000) (171339176527/50000000000000) (171339176543/50000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14373/8388608) = (14373/4194304) by norm_num] at h2
  have h3 := trig_dbl (14373/4194304) (9999941285591/10000000000000) (3124981651751/3125000000000) (171339176527/50000000000000) (171339176543/50000000000000) (99998825715267/100000000000000) (12499853214439/12500000000000) (49998825715267/50000000000000) (6249853214439/6250000000000) (171338170519/25000000000000) (342676341071/50000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14373/4194304) = (14373/2097152) by norm_num] at h3
  have h4 := trig_dbl (14373/2097152) (49998825715267/50000000000000) (6249853214439/6250000000000) (171338170519/25000000000000) (342676341071/50000000000000) (3999812116649/4000000000000) (49997651458603/50000000000000) (1999812116649/2000000000000) (24997651458603/25000000000000) (171334146523/12500000000000) (342668293081/25000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14373/2097152) = (14373/1048576) by norm_num] at h4
  have h5 := trig_dbl (14373/1048576) (1999812116649/2000000000000) (24997651458603/25000000000000) (171334146523/12500000000000) (342668293081/25000000000000) (99981212547403/100000000000000) (3124412892229/3125000000000) (49981212547403/50000000000000) (1561912892229/1562500000000) (2741088817699/100000000000000) (1370544409017/50000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14373/1048576) = (14373/524288) by norm_num] at h5
  have h6 := trig_dbl (14373/524288) (49981212547403/50000000000000) (1561912892229/1562500000000) (2741088817699/100000000000000) (1370544409017/50000000000000) (99924864308347/100000000000000) (49962432162021/50000000000000) (49924864308347/50000000000000) (24962432162021/25000000000000) (1370029428087/25000000000000) (109602354269/2000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14373/524288) = (14373/262144) by norm_num] at h6
  have h7 := trig_dbl (14373/262144) (49924864308347/50000000000000) (24962432162021/25000000000000) (1370029428087/25000000000000) (109602354269/2000000000000) (49849841524137/50000000000000) (99699683110961/100000000000000) (24849841524137/25000000000000) (49699683110961/50000000000000) (10943765327309/100000000000000) (10943765332951/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14373/262144) = (14373/131072) by norm_num] at h7
  have h8 := trig_dbl (14373/131072) (24849841524137/25000000000000) (49699683110961/50000000000000) (10943765327309/100000000000000) (10943765332951/100000000000000) (19760467960791/20000000000000) (49401170026599/50000000000000) (9760467960791/10000000000000) (24401170026599/25000000000000) (21756066724877/100000000000000) (1359754172721/6250000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14373/131072) = (14373/65536) by norm_num] at h8
  have h9 := trig_dbl (14373/65536) (9760467960791/10000000000000) (24401170026599/25000000000000) (21756066724877/100000000000000) (1359754172721/6250000000000) (95266734813627/100000000000000) (95266735786719/100000000000000) (45266734813627/50000000000000) (45266735786719/50000000000000) (21234939222099/50000000000000) (42469878736567/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14373/65536) = (14373/32768) by norm_num] at h9
  have h10 := trig_dbl (14373/32768) (45266734813627/50000000000000) (45266735786719/50000000000000) (21234939222099/50000000000000) (42469878736567/100000000000000) (81963091227489/100000000000000) (40981547375693/50000000000000) (31963091227489/50000000000000) (15981547375693/25000000000000) (76898909004019/100000000000000) (76898911186487/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14373/32768) = (14373/16384) by norm_num] at h10
  have h11 := trig_dbl (14373/16384) (31963091227489/50000000000000) (15981547375693/25000000000000) (76898909004019/100000000000000) (76898911186487/100000000000000) (40865568032671/100000000000000) (10216394260861/25000000000000) (-9134431967329/50000000000000) (-2283605739139/12500000000000) (98317073751593/100000000000000) (19663417476257/20000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14373/16384) = (14373/8192) by norm_num] at h11
  have h12 := trig_dbl (14373/8192) (-9134431967329/50000000000000) (-2283605739139/12500000000000) (98317073751593/100000000000000) (19663417476257/20000000000000) (333750730997/10000000000000) (3337513894631/100000000000000) (-4666249269003/5000000000000) (-46662486105369/50000000000000) (-8980707459103/25000000000000) (-17961394709959/50000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14373/8192) = (14373/4096) by norm_num] at h12
  have h13 := trig_dbl (14373/4096) (-4666249269003/5000000000000) (-46662486105369/50000000000000) (-8980707459103/25000000000000) (-17961394709959/50000000000000) (1741910087627/2000000000000) (17419105792377/20000000000000) (741910087627/1000000000000) (7419105792377/10000000000000) (1676246662173/2500000000000) (67049951385871/100000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14373/4096) = (14373/2048) by norm_num] at h13
  exact h13

theorem cs8_0_1 : ((6380584311111/50000000000000) ≤ Real.cos (22781/2048) ∧ Real.cos (22781/2048) ≤ (3190314096479/25000000000000)) ∧ ((-99182469941687/100000000000000) ≤ Real.sin (22781/2048) ∧ Real.sin (22781/2048) ≤ (-19836471401237/20000000000000)) := by
  have h0 := trig_base (22781/33554432) (3999999078117/4000000000000) (3124999279779/3125000000000) (33946332707/50000000000000) (67892665417/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (22781/33554432) (3999999078117/4000000000000) (3124999279779/3125000000000) (33946332707/50000000000000) (67892665417/100000000000000) (19999990781171/20000000000000) (49999976952931/50000000000000) (9999990781171/10000000000000) (24999976952931/25000000000000) (135785299533/100000000000000) (6789264977/5000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(22781/33554432) = (22781/16777216) by norm_num] at h1
  have h2 := trig_dbl (22781/16777216) (9999990781171/10000000000000) (24999976952931/25000000000000) (135785299533/100000000000000) (6789264977/5000000000000) (6249988476469/6250000000000) (99999815623533/100000000000000) (3124988476469/3125000000000) (49999815623533/50000000000000) (271570348709/100000000000000) (67892587181/25000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(22781/16777216) = (22781/8388608) by norm_num] at h2
  have h3 := trig_dbl (22781/8388608) (3124988476469/3125000000000) (49999815623533/50000000000000) (271570348709/100000000000000) (67892587181/25000000000000) (799994099963/800000000000) (24999815623873/25000000000000) (399994099963/400000000000) (12499815623873/12500000000000) (54313869457/10000000000000) (543138694601/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(22781/8388608) = (22781/4194304) by norm_num] at h3
  have h4 := trig_dbl (22781/4194304) (399994099963/400000000000) (12499815623873/12500000000000) (54313869457/10000000000000) (543138694601/100000000000000) (12499631250407/12500000000000) (3999882000149/4000000000000) (6249631250407/6250000000000) (1999882000149/2000000000000) (67891335403/6250000000000) (1086261366513/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(22781/4194304) = (22781/2097152) by norm_num] at h4
  have h5 := trig_dbl (22781/2097152) (6249631250407/6250000000000) (1999882000149/2000000000000) (67891335403/6250000000000) (1086261366513/100000000000000) (99988200361123/100000000000000) (99988200363/100000000000) (49988200361123/50000000000000) (49988200363/50000000000) (543098638549/25000000000000) (2172394554347/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(22781/2097152) = (22781/1048576) by norm_num] at h5
  have h6 := trig_dbl (22781/1048576) (49988200361123/50000000000000) (49988200363/50000000000) (543098638549/25000000000000) (2172394554347/100000000000000) (99952807013751/100000000000000) (49976403510629/50000000000000) (49952807013751/50000000000000) (24976403510629/25000000000000) (2171881884771/50000000000000) (542970471251/12500000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(22781/1048576) = (22781/524288) by norm_num] at h6
  have h7 := trig_dbl (22781/524288) (49952807013751/50000000000000) (24976403510629/25000000000000) (2171881884771/50000000000000) (542970471251/12500000000000) (49905658571061/50000000000000) (49905658586061/50000000000000) (24905658571061/25000000000000) (24905658586061/25000000000000) (867932773173/10000000000000) (4339663866983/50000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(22781/524288) = (22781/262144) by norm_num] at h7
  have h8 := trig_dbl (22781/262144) (24905658571061/25000000000000) (24905658586061/25000000000000) (867932773173/10000000000000) (4339663866983/50000000000000) (49623346308661/50000000000000) (9924669273687/10000000000000) (24623346308661/25000000000000) (4924669273687/5000000000000) (270205466391/1562500000000) (2161643732987/12500000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(22781/262144) = (22781/131072) by norm_num] at h8
  have h9 := trig_dbl (22781/131072) (24623346308661/25000000000000) (4924669273687/5000000000000) (270205466391/1562500000000) (2161643732987/12500000000000) (97009469349799/100000000000000) (24252367455197/25000000000000) (47009469349799/50000000000000) (11752367455197/12500000000000) (17032608700003/50000000000000) (17032608755999/50000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(22781/131072) = (22781/65536) by norm_num] at h9
  have h10 := trig_dbl (22781/65536) (47009469349799/50000000000000) (11752367455197/12500000000000) (17032608700003/50000000000000) (17032608755999/50000000000000) (88395608341987/100000000000000) (5524725632079/6250000000000) (38395608341987/50000000000000) (2399725632079/3125000000000) (8006938966299/12500000000000) (32027756291377/50000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(22781/65536) = (22781/32768) by norm_num] at h10
  have h11 := trig_dbl (22781/32768) (38395608341987/50000000000000) (2399725632079/3125000000000) (8006938966299/12500000000000) (32027756291377/50000000000000) (1179378191961/2000000000000) (7371114379849/12500000000000) (179378191961/1000000000000) (1121114379849/6250000000000) (98378013621827/100000000000000) (24594504867327/25000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(22781/32768) = (22781/16384) by norm_num] at h11
  have h12 := trig_dbl (22781/16384) (179378191961/1000000000000) (1121114379849/6250000000000) (98378013621827/100000000000000) (24594504867327/25000000000000) (3217653575119/100000000000000) (3217657478923/100000000000000) (-46782346424881/50000000000000) (-46782342521077/50000000000000) (7058748084879/20000000000000) (17646881966097/50000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(22781/16384) = (22781/8192) by norm_num] at h12
  have h13 := trig_dbl (22781/8192) (-46782346424881/50000000000000) (-46782342521077/50000000000000) (7058748084879/20000000000000) (17646881966097/50000000000000) (43771751435187/50000000000000) (341966865159/390625000000) (18771751435187/25000000000000) (146654365159/195312500000) (-13209000727311/20000000000000) (-66044954135361/100000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(22781/8192) = (22781/4096) by norm_num] at h13
  have h14 := trig_dbl (22781/4096) (18771751435187/25000000000000) (146654365159/195312500000) (-13209000727311/20000000000000) (-66044954135361/100000000000000) (56380584311111/100000000000000) (28190314096479/50000000000000) (6380584311111/50000000000000) (3190314096479/25000000000000) (-99182469941687/100000000000000) (-19836471401237/20000000000000) h13.1 h13.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(22781/4096) = (22781/2048) by norm_num] at h14
  exact h14

theorem cs8_0_2 : ((504305781227/5000000000000) ≤ Real.cos (14373/1024) ∧ Real.cos (14373/1024) ≤ (2521565379241/25000000000000)) ∧ ((49744972320689/50000000000000) ≤ Real.sin (14373/1024) ∧ Real.sin (14373/1024) ≤ (99490136541103/100000000000000)) := by
  have h := trig_dbl (14373/2048) (741910087627/1000000000000) (7419105792377/10000000000000) (1676246662173/2500000000000) (67049951385871/100000000000000) (5504305781227/10000000000000) (27521565379241/50000000000000) (504305781227/5000000000000) (2521565379241/25000000000000) (49744972320689/50000000000000) (99490136541103/100000000000000) cs8_0_0.1 cs8_0_0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14373/2048) = (14373/1024) by norm_num] at h
  exact h

theorem cs8_0_3 : ((-20805583288663/25000000000000) ≤ Real.cos (66747/4096) ∧ Real.cos (66747/4096) ≤ (-41611136137549/50000000000000)) ∧ ((-216578798829/390625000000) ≤ Real.sin (66747/4096) ∧ Real.sin (66747/4096) ≤ (-6930503588633/12500000000000)) := by
  have h0 := trig_base (66747/134217728) (99999987634441/100000000000000) (49999993817221/50000000000000) (2486519413/5000000000000) (49730388261/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (66747/134217728) (99999987634441/100000000000000) (49999993817221/50000000000000) (2486519413/5000000000000) (49730388261/100000000000000) (99999975268883/100000000000000) (49999987634443/50000000000000) (49999975268883/50000000000000) (24999987634443/25000000000000) (99460764221/100000000000000) (1554074441/1562500000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(66747/134217728) = (66747/67108864) by norm_num] at h1
  have h2 := trig_dbl (66747/67108864) (49999975268883/50000000000000) (24999987634443/25000000000000) (99460764221/100000000000000) (1554074441/1562500000000) (24999975268889/25000000000000) (99999901075569/100000000000000) (12499975268889/12500000000000) (49999901075569/50000000000000) (3978428601/2000000000000) (198921430057/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(66747/67108864) = (66747/33554432) by norm_num] at h2
  have h3 := trig_dbl (66747/33554432) (12499975268889/12500000000000) (49999901075569/50000000000000) (3978428601/2000000000000) (198921430057/100000000000000) (19999920860523/20000000000000) (24999901075667/25000000000000) (9999920860523/10000000000000) (12499901075667/12500000000000) (99460518243/25000000000000) (397842072987/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(66747/33554432) = (66747/16777216) by norm_num] at h3
  have h4 := trig_dbl (66747/16777216) (9999920860523/10000000000000) (12499901075667/12500000000000) (99460518243/25000000000000) (397842072987/100000000000000) (99998417216723/100000000000000) (12499802152117/12500000000000) (49998417216723/50000000000000) (6249802152117/6250000000000) (795677848941/100000000000000) (795677848973/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(66747/16777216) = (66747/8388608) by norm_num] at h4
  have h5 := trig_dbl (66747/8388608) (49998417216723/50000000000000) (6249802152117/6250000000000) (795677848941/100000000000000) (795677848973/100000000000000) (999936689671/1000000000000) (99993668967953/100000000000000) (499936689671/500000000000) (49993668967953/50000000000000) (795652661229/50000000000000) (159130532253/10000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(66747/8388608) = (66747/4194304) by norm_num] at h5
  have h6 := trig_dbl (66747/4194304) (499936689671/500000000000) (49993668967953/50000000000000) (795652661229/50000000000000) (159130532253/10000000000000) (99974677471679/100000000000000) (99974677475091/100000000000000) (49974677471679/50000000000000) (49974677475091/50000000000000) (3182207660661/100000000000000) (3182207660861/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(66747/4194304) = (66747/2097152) by norm_num] at h6
  have h7 := trig_dbl (66747/2097152) (49974677471679/50000000000000) (49974677475091/50000000000000) (3182207660661/100000000000000) (3182207660861/100000000000000) (99898735535933/100000000000000) (3995949421983/4000000000000) (49898735535933/50000000000000) (1995949421983/2000000000000) (6361192059577/100000000000000) (1590298015103/25000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(66747/2097152) = (66747/1048576) by norm_num] at h7
  have h8 := trig_dbl (66747/1048576) (49898735535933/50000000000000) (1995949421983/2000000000000) (6361192059577/100000000000000) (1590298015103/25000000000000) (99595352323399/100000000000000) (99595352377857/100000000000000) (49595352323399/50000000000000) (49595352377857/50000000000000) (3174154402741/25000000000000) (12696617616103/100000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(66747/1048576) = (66747/524288) by norm_num] at h8
  have h9 := trig_dbl (66747/524288) (49595352323399/50000000000000) (49595352377857/50000000000000) (3174154402741/25000000000000) (12696617616103/100000000000000) (98387958883283/100000000000000) (98387959099353/100000000000000) (48387958883283/50000000000000) (48387959099353/50000000000000) (25187728949249/100000000000000) (12593864493551/50000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(66747/524288) = (66747/262144) by norm_num] at h9
  have h10 := trig_dbl (66747/262144) (48387958883283/50000000000000) (48387959099353/50000000000000) (25187728949249/100000000000000) (12593864493551/50000000000000) (93655782595611/100000000000000) (93655783432027/100000000000000) (43655782595611/50000000000000) (43655783432027/50000000000000) (48751311710381/100000000000000) (2437565600067/5000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(66747/262144) = (66747/131072) by norm_num] at h10
  have h11 := trig_dbl (66747/131072) (43655782595611/50000000000000) (43655783432027/50000000000000) (48751311710381/100000000000000) (2437565600067/5000000000000) (7623309416141/10000000000000) (38116548541281/50000000000000) (2623309416141/5000000000000) (13116548541281/25000000000000) (8513106661117/10000000000000) (21282767187577/25000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(66747/131072) = (66747/65536) by norm_num] at h11
  have h12 := trig_dbl (66747/65536) (2623309416141/5000000000000) (13116548541281/25000000000000) (8513106661117/10000000000000) (21282767187577/25000000000000) (3440876146407/12500000000000) (1101080612069/4000000000000) (-2809123853593/6250000000000) (-898919387931/2000000000000) (89330051458883/100000000000000) (22332515912691/25000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(66747/65536) = (66747/32768) by norm_num] at h12
  have h13 := trig_dbl (66747/32768) (-2809123853593/6250000000000) (-898919387931/2000000000000) (89330051458883/100000000000000) (22332515912691/25000000000000) (5050350412489/25000000000000) (20201412671553/100000000000000) (-7449649587511/12500000000000) (-29798587328447/50000000000000) (-8030054804619/10000000000000) (-80300515181263/100000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(66747/32768) = (66747/16384) by norm_num] at h13
  have h14 := trig_dbl (66747/16384) (-7449649587511/12500000000000) (-29798587328447/50000000000000) (-8030054804619/10000000000000) (-80300515181263/100000000000000) (35518232270843/100000000000000) (3551825854509/10000000000000) (-14481767729157/50000000000000) (-1448174145491/5000000000000) (3828547062637/4000000000000) (47856875570337/50000000000000) h13.1 h13.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(66747/16384) = (66747/8192) by norm_num] at h14
  have h15 := trig_dbl (66747/8192) (-14481767729157/50000000000000) (-1448174145491/5000000000000) (3828547062637/4000000000000) (47856875570337/50000000000000) (4194416711337/50000000000000) (8388863862451/100000000000000) (-20805583288663/25000000000000) (-41611136137549/50000000000000) (-216578798829/390625000000) (-6930503588633/12500000000000) h14.1 h14.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(66747/8192) = (66747/4096) by norm_num] at h15
  exact h15

theorem cs8_0_4 : ((9496168747291/12500000000000) ≤ Real.cos (18577/1024) ∧ Real.cos (18577/1024) ≤ (18992363153611/25000000000000)) ∧ ((-65028166758239/100000000000000) ≤ Real.sin (18577/1024) ∧ Real.sin (18577/1024) ≤ (-32513986304037/50000000000000)) := by
  have h0 := trig_base (18577/33554432) (99999984674261/100000000000000) (99999984674263/100000000000000) (5536377147/10000000000000) (3460235717/6250000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (18577/33554432) (99999984674261/100000000000000) (99999984674263/100000000000000) (5536377147/10000000000000) (3460235717/6250000000000) (24999992337131/25000000000000) (99999969348529/100000000000000) (12499992337131/12500000000000) (49999969348529/50000000000000) (11072752597/10000000000000) (4429101039/4000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(18577/33554432) = (18577/16777216) by norm_num] at h1
  have h2 := trig_dbl (18577/16777216) (12499992337131/12500000000000) (49999969348529/50000000000000) (11072752597/10000000000000) (4429101039/4000000000000) (99999877394133/100000000000000) (49999938697077/50000000000000) (49999877394133/50000000000000) (24999938697077/25000000000000) (221454916181/100000000000000) (6920466131/3125000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(18577/16777216) = (18577/8388608) by norm_num] at h2
  have h3 := trig_dbl (18577/8388608) (49999877394133/50000000000000) (24999938697077/25000000000000) (221454916181/100000000000000) (6920466131/3125000000000) (99999509577133/100000000000000) (49999754788609/50000000000000) (49999509577133/50000000000000) (24999754788609/25000000000000) (88581749259/20000000000000) (221454373159/50000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(18577/8388608) = (18577/4194304) by norm_num] at h3
  have h4 := trig_dbl (18577/4194304) (49999509577133/50000000000000) (24999754788609/25000000000000) (88581749259/20000000000000) (221454373159/50000000000000) (12499754789769/12500000000000) (99998038318493/100000000000000) (6249754789769/6250000000000) (49998038318493/50000000000000) (442904402043/50000000000000) (177161760827/20000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(18577/4194304) = (18577/2097152) by norm_num] at h4
  have h5 := trig_dbl (18577/2097152) (6249754789769/6250000000000) (49998038318493/50000000000000) (442904402043/50000000000000) (177161760827/20000000000000) (19998430685307/20000000000000) (999921534279/1000000000000) (9998430685307/10000000000000) (499921534279/500000000000) (1771548101169/100000000000000) (1771548101281/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(18577/2097152) = (18577/1048576) by norm_num] at h5
  have h6 := trig_dbl (18577/1048576) (9998430685307/10000000000000) (499921534279/500000000000) (1771548101169/100000000000000) (1771548101281/100000000000000) (12496077021111/12500000000000) (24992154043587/25000000000000) (6246077021111/6250000000000) (12492154043587/12500000000000) (708508035809/20000000000000) (1771270089683/50000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(18577/1048576) = (18577/524288) by norm_num] at h6
  have h7 := trig_dbl (18577/524288) (6246077021111/6250000000000) (12492154043587/12500000000000) (708508035809/20000000000000) (1771270089683/50000000000000) (49937252036673/50000000000000) (99874504095173/100000000000000) (24937252036673/25000000000000) (49874504095173/50000000000000) (3540316609391/50000000000000) (3540316610099/50000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(18577/524288) = (18577/262144) by norm_num] at h7
  have h8 := trig_dbl (18577/262144) (24937252036673/25000000000000) (49874504095173/50000000000000) (3540316609391/50000000000000) (3540316610099/50000000000000) (12437330782811/12500000000000) (49749323174789/50000000000000) (6187330782811/6250000000000) (24749323174789/25000000000000) (44142883789/312500000000) (882857676343/6250000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(18577/262144) = (18577/131072) by norm_num] at h8
  have h9 := trig_dbl (18577/131072) (6187330782811/6250000000000) (24749323174789/25000000000000) (44142883789/312500000000) (882857676343/6250000000000) (24501159818189/25000000000000) (12250579952203/12500000000000) (12001159818189/12500000000000) (6000579952203/6250000000000) (6992041566969/25000000000000) (699204158373/2500000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(18577/131072) = (18577/65536) by norm_num] at h9
  have h10 := trig_dbl (18577/65536) (12001159818189/12500000000000) (6000579952203/6250000000000) (6992041566969/25000000000000) (699204158373/2500000000000) (92177815668297/100000000000000) (92177816992719/100000000000000) (42177815668297/50000000000000) (42177816992719/50000000000000) (53704069312393/100000000000000) (419563045523/781250000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(18577/65536) = (18577/32768) by norm_num] at h10
  have h11 := trig_dbl (18577/32768) (42177815668297/50000000000000) (42177816992719/50000000000000) (53704069312393/100000000000000) (419563045523/781250000000) (71158725381953/100000000000000) (17789682462713/25000000000000) (21158725381953/50000000000000) (5289682462713/12500000000000) (45302406721911/50000000000000) (45302408578501/50000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(18577/32768) = (18577/16384) by norm_num] at h11
  have h12 := trig_dbl (18577/16384) (21158725381953/50000000000000) (5289682462713/12500000000000) (45302406721911/50000000000000) (45302408578501/50000000000000) (4476916597889/25000000000000) (8953836978027/50000000000000) (-8023083402111/12500000000000) (-16046163021973/25000000000000) (19170823659409/25000000000000) (38341656988217/50000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(18577/16384) = (18577/8192) by norm_num] at h12
  have h13 := trig_dbl (18577/8192) (-8023083402111/12500000000000) (-16046163021973/25000000000000) (19170823659409/25000000000000) (38341656988217/50000000000000) (41196695636437/100000000000000) (41196715057427/100000000000000) (-8803304363563/50000000000000) (-8803284942573/50000000000000) (-769045779479/781250000000) (-98437811745399/100000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(18577/8192) = (18577/4096) by norm_num] at h13
  have h14 := trig_dbl (18577/4096) (-8803304363563/50000000000000) (-8803284942573/50000000000000) (-769045779479/781250000000) (-98437811745399/100000000000000) (619982606241/20000000000000) (1549963354351/50000000000000) (-9380017393759/10000000000000) (-23450036645649/25000000000000) (8665761059181/25000000000000) (34663137619289/100000000000000) h13.1 h13.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(18577/4096) = (18577/2048) by norm_num] at h14
  have h15 := trig_dbl (18577/2048) (-9380017393759/10000000000000) (-23450036645649/25000000000000) (8665761059181/25000000000000) (34663137619289/100000000000000) (21996168747291/25000000000000) (43992363153611/50000000000000) (9496168747291/12500000000000) (18992363153611/25000000000000) (-65028166758239/100000000000000) (-32513986304037/50000000000000) h14.1 h14.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(18577/2048) = (18577/1024) by norm_num] at h15
  exact h15

theorem cs8_0_5 : ((7689361270363/12500000000000) ≤ Real.cos (1841/256) ∧ Real.cos (1841/256) ≤ (30757473281311/50000000000000)) ∧ ((39420513955449/50000000000000) ≤ Real.sin (1841/256) ∧ Real.sin (1841/256) ≤ (9855139226491/12500000000000)) := by
  have h0 := trig_base (1841/2097152) (99999961468333/100000000000000) (4999998073417/5000000000000) (87785709547/100000000000000) (43892854777/50000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (1841/2097152) (99999961468333/100000000000000) (4999998073417/5000000000000) (87785709547/100000000000000) (43892854777/50000000000000) (2499998073417/2500000000000) (19999984587339/20000000000000) (1249998073417/1250000000000) (9999984587339/10000000000000) (175571351443/100000000000000) (87785675729/50000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1841/2097152) = (1841/1048576) by norm_num] at h1
  have h2 := trig_dbl (1841/1048576) (1249998073417/1250000000000) (9999984587339/10000000000000) (175571351443/100000000000000) (87785675729/50000000000000) (99999691746957/100000000000000) (49999845873509/50000000000000) (49999691746957/50000000000000) (24999845873509/25000000000000) (351142161681/100000000000000) (21946385107/6250000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1841/1048576) = (1841/524288) by norm_num] at h2
  have h3 := trig_dbl (1841/524288) (49999691746957/50000000000000) (24999845873509/25000000000000) (351142161681/100000000000000) (21946385107/6250000000000) (24999691747907/25000000000000) (99998766991873/100000000000000) (12499691747907/12500000000000) (49998766991873/50000000000000) (87784999217/12500000000000) (3511399969/500000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1841/524288) = (1841/262144) by norm_num] at h3
  have h4 := trig_dbl (1841/262144) (12499691747907/12500000000000) (49998766991873/50000000000000) (87784999217/12500000000000) (3511399969/500000000000) (24998767006831/25000000000000) (19999013605661/20000000000000) (12498767006831/12500000000000) (9999013605661/10000000000000) (1404525350787/100000000000000) (1404525350923/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1841/262144) = (1841/131072) by norm_num] at h4
  have h5 := trig_dbl (1841/131072) (12498767006831/12500000000000) (9999013605661/10000000000000) (1404525350787/100000000000000) (1404525350923/100000000000000) (9998027308227/10000000000000) (49990136543097/50000000000000) (4998027308227/5000000000000) (24990136543097/25000000000000) (2808773618347/100000000000000) (112350944747/4000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1841/131072) = (1841/65536) by norm_num] at h5
  have h6 := trig_dbl (1841/65536) (4998027308227/5000000000000) (24990136543097/25000000000000) (2808773618347/100000000000000) (112350944747/4000000000000) (99921107895131/100000000000000) (49960553955411/50000000000000) (49921107895131/50000000000000) (24960553955411/25000000000000) (112306617977/2000000000000) (5615330899947/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1841/65536) = (1841/32768) by norm_num] at h6
  have h7 := trig_dbl (1841/32768) (49921107895131/50000000000000) (24960553955411/25000000000000) (112306617977/2000000000000) (5615330899947/100000000000000) (24921170134773/25000000000000) (49842340300879/50000000000000) (12421170134773/12500000000000) (24842340300879/25000000000000) (5606470793367/50000000000000) (224258831849/2000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1841/32768) = (1841/16384) by norm_num] at h7
  have h8 := trig_dbl (1841/16384) (12421170134773/12500000000000) (24842340300879/25000000000000) (5606470793367/50000000000000) (224258831849/2000000000000) (19748539842173/20000000000000) (98742699459949/100000000000000) (9748539842173/10000000000000) (48742699459949/50000000000000) (4456891365123/20000000000000) (11142228432541/50000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1841/16384) = (1841/8192) by norm_num] at h8
  have h9 := trig_dbl (1841/8192) (9748539842173/10000000000000) (48742699459949/50000000000000) (4456891365123/20000000000000) (11142228432541/50000000000000) (47517014527217/50000000000000) (95034030025717/100000000000000) (22517014527217/25000000000000) (45034030025717/50000000000000) (21724091522569/50000000000000) (10862045836029/25000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1841/8192) = (1841/4096) by norm_num] at h9
  have h10 := trig_dbl (1841/4096) (22517014527217/25000000000000) (45034030025717/50000000000000) (21724091522569/50000000000000) (10862045836029/25000000000000) (5070159432189/6250000000000) (5070159650893/6250000000000) (1945159432189/3125000000000) (1945159650893/3125000000000) (19566467376171/25000000000000) (9783233966409/12500000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1841/4096) = (1841/2048) by norm_num] at h10
  have h11 := trig_dbl (1841/2048) (1945159432189/3125000000000) (1945159650893/3125000000000) (19566467376171/25000000000000) (9783233966409/12500000000000) (3874452701833/10000000000000) (38744535730813/100000000000000) (-1125547298167/5000000000000) (-11255464269187/50000000000000) (48716670171363/50000000000000) (12179169258691/12500000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1841/2048) = (1841/1024) by norm_num] at h11
  have h12 := trig_dbl (1841/1024) (-1125547298167/5000000000000) (-11255464269187/50000000000000) (48716670171363/50000000000000) (12179169258691/12500000000000) (5067419036597/100000000000000) (1013485376329/20000000000000) (-44932580963403/50000000000000) (-8986514623671/10000000000000) (-43866339369723/100000000000000) (-43866299234203/100000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1841/1024) = (1841/512) by norm_num] at h12
  have h13 := trig_dbl (1841/512) (-44932580963403/50000000000000) (-8986514623671/10000000000000) (-43866339369723/100000000000000) (-43866299234203/100000000000000) (20189361270363/25000000000000) (80757473281311/100000000000000) (7689361270363/12500000000000) (30757473281311/50000000000000) (39420513955449/50000000000000) (9855139226491/12500000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1841/512) = (1841/256) by norm_num] at h13
  exact h13

theorem cs8_0_6 : ((391829190719/1000000000000) ≤ Real.cos (46687/4096) ∧ Real.cos (46687/4096) ≤ (19591499262177/50000000000000)) ∧ ((-23000957870553/25000000000000) ≤ Real.sin (46687/4096) ∧ Real.sin (46687/4096) ≤ (-23000931550983/25000000000000)) := by
  have h0 := trig_base (46687/67108864) (49999987900367/50000000000000) (99999975800737/100000000000000) (17392261413/25000000000000) (8696130707/12500000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (46687/67108864) (49999987900367/50000000000000) (99999975800737/100000000000000) (17392261413/25000000000000) (8696130707/12500000000000) (99999951601473/100000000000000) (2499998790037/2500000000000) (49999951601473/50000000000000) (1249998790037/1250000000000) (139138057633/100000000000000) (69569028821/50000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(46687/67108864) = (46687/33554432) by norm_num] at h1
  have h2 := trig_dbl (46687/33554432) (49999951601473/50000000000000) (1249998790037/1250000000000) (139138057633/100000000000000) (69569028821/50000000000000) (19999961281197/20000000000000) (49999903203007/50000000000000) (9999961281197/10000000000000) (24999903203007/25000000000000) (139137922951/50000000000000) (278275845921/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(46687/33554432) = (46687/16777216) by norm_num] at h2
  have h3 := trig_dbl (46687/16777216) (9999961281197/10000000000000) (24999903203007/25000000000000) (139137922951/50000000000000) (278275845921/100000000000000) (99999225625439/100000000000000) (24999806406389/25000000000000) (49999225625439/50000000000000) (12499806406389/12500000000000) (278274768451/50000000000000) (556549536941/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(46687/16777216) = (46687/8388608) by norm_num] at h3
  have h4 := trig_dbl (46687/8388608) (49999225625439/50000000000000) (12499806406389/12500000000000) (278274768451/50000000000000) (556549536941/100000000000000) (49998451262871/50000000000000) (99996902526211/100000000000000) (24998451262871/25000000000000) (49996902526211/50000000000000) (1113081834691/100000000000000) (1113081834773/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(46687/8388608) = (46687/4194304) by norm_num] at h4
  have h5 := trig_dbl (46687/4194304) (24998451262871/25000000000000) (49996902526211/50000000000000) (1113081834691/100000000000000) (1113081834773/100000000000000) (99987610486741/100000000000000) (49993805244309/50000000000000) (49987610486741/50000000000000) (24993805244309/25000000000000) (278253219961/12500000000000) (1113012879937/50000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(46687/4194304) = (46687/2097152) by norm_num] at h5
  have h6 := trig_dbl (46687/2097152) (49987610486741/50000000000000) (24993805244309/25000000000000) (278253219961/12500000000000) (1113012879937/50000000000000) (19990089617393/20000000000000) (12493806011809/12500000000000) (9990089617393/10000000000000) (6243806011809/6250000000000) (4450948344349/100000000000000) (4450948344889/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(46687/2097152) = (46687/1048576) by norm_num] at h6
  have h7 := trig_dbl (46687/1048576) (9990089617393/10000000000000) (6243806011809/6250000000000) (4450948344349/100000000000000) (4450948344889/100000000000000) (99801890563543/100000000000000) (49900945296771/50000000000000) (49801890563543/50000000000000) (24900945296771/25000000000000) (4446537284243/50000000000000) (8893074570903/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(46687/1048576) = (46687/524288) by norm_num] at h7
  have h8 := trig_dbl (46687/524288) (49801890563543/50000000000000) (24900945296771/25000000000000) (4446537284243/50000000000000) (8893074570903/100000000000000) (24802283037031/25000000000000) (49604566133823/50000000000000) (12302283037031/12500000000000) (24604566133823/25000000000000) (8857838528663/50000000000000) (17715677072813/100000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(46687/524288) = (46687/262144) by norm_num] at h8
  have h9 := trig_dbl (46687/262144) (12302283037031/12500000000000) (24604566133823/25000000000000) (8857838528663/50000000000000) (17715677072813/100000000000000) (96861547470861/100000000000000) (24215386985347/25000000000000) (46861547470861/50000000000000) (11715386985347/12500000000000) (34870923736297/100000000000000) (34870923851479/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(46687/262144) = (46687/131072) by norm_num] at h9
  have h10 := trig_dbl (46687/131072) (46861547470861/50000000000000) (11715386985347/12500000000000) (34870923736297/100000000000000) (34870923851479/100000000000000) (1756803705091/2000000000000) (87840187018521/100000000000000) (756803705091/1000000000000) (37840187018521/50000000000000) (1307284358417/2000000000000) (65364218793063/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(46687/131072) = (46687/65536) by norm_num] at h10
  have h11 := trig_dbl (46687/65536) (756803705091/1000000000000) (37840187018521/50000000000000) (1307284358417/2000000000000) (65364218793063/100000000000000) (28637592401973/50000000000000) (28637595071933/50000000000000) (3637592401973/25000000000000) (3637595071933/25000000000000) (98935764605749/100000000000000) (49467885268981/50000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(46687/65536) = (46687/32768) by norm_num] at h11
  have h12 := trig_dbl (46687/32768) (3637592401973/25000000000000) (3637595071933/25000000000000) (98935764605749/100000000000000) (49467885268981/50000000000000) (1058566278631/50000000000000) (2117135665177/100000000000000) (-23941433721369/25000000000000) (-47882864334823/50000000000000) (1439551942453/5000000000000) (28791061707743/100000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(46687/32768) = (46687/16384) by norm_num] at h12
  have h13 := trig_dbl (46687/16384) (-23941433721369/25000000000000) (-47882864334823/50000000000000) (1439551942453/5000000000000) (28791061707743/100000000000000) (45855373938141/50000000000000) (91710759781553/100000000000000) (20855373938141/25000000000000) (41710759781553/50000000000000) (-27571971825751/50000000000000) (-27571948145363/50000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(46687/16384) = (46687/8192) by norm_num] at h13
  have h14 := trig_dbl (46687/8192) (20855373938141/25000000000000) (41710759781553/50000000000000) (-27571971825751/50000000000000) (-27571948145363/50000000000000) (1391829190719/2000000000000) (69591499262177/100000000000000) (391829190719/1000000000000) (19591499262177/50000000000000) (-23000957870553/25000000000000) (-23000931550983/25000000000000) h13.1 h13.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(46687/8192) = (46687/4096) by norm_num] at h14
  exact h14

theorem cs8_0_7 : ((-12159182882459/50000000000000) ≤ Real.cos (1841/128) ∧ Real.cos (1841/128) ≤ (-12159113493977/50000000000000)) ∧ ((48498971722693/50000000000000) ≤ Real.sin (1841/128) ∧ Real.sin (1841/128) ≤ (378898976803/390625000000)) := by
  have h := trig_dbl (1841/256) (7689361270363/12500000000000) (30757473281311/50000000000000) (39420513955449/50000000000000) (9855139226491/12500000000000) (37840817117541/100000000000000) (37840886506023/100000000000000) (-12159182882459/50000000000000) (-12159113493977/50000000000000) (48498971722693/50000000000000) (378898976803/390625000000) cs8_0_5.1 cs8_0_5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1841/256) = (1841/128) by norm_num] at h
  exact h

theorem cs8_0_8 : ((-13716533975643/25000000000000) ≤ Real.cos (68395/4096) ∧ Real.cos (68395/4096) ≤ (-27432996272359/50000000000000)) ∧ ((-83604636145083/100000000000000) ≤ Real.sin (68395/4096) ∧ Real.sin (68395/4096) ≤ (-41802196485123/50000000000000)) := by
  have h0 := trig_base (68395/134217728) (19999997403257/20000000000000) (99999987016287/100000000000000) (25479121893/50000000000000) (12739560947/25000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (68395/134217728) (19999997403257/20000000000000) (99999987016287/100000000000000) (25479121893/50000000000000) (12739560947/25000000000000) (99999974032571/100000000000000) (1562499594259/1562500000000) (49999974032571/50000000000000) (781249594259/781250000000) (101916474339/100000000000000) (12739559293/12500000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(68395/134217728) = (68395/67108864) by norm_num] at h1
  have h2 := trig_dbl (68395/67108864) (49999974032571/50000000000000) (781249594259/781250000000) (101916474339/100000000000000) (12739559293/12500000000000) (9999989613031/10000000000000) (99999896130331/100000000000000) (4999989613031/5000000000000) (49999896130331/50000000000000) (203832842817/100000000000000) (50958210707/25000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(68395/67108864) = (68395/33554432) by norm_num] at h2
  have h3 := trig_dbl (68395/33554432) (4999989613031/5000000000000) (49999896130331/50000000000000) (203832842817/100000000000000) (50958210707/25000000000000) (99999584521671/100000000000000) (24999896130439/25000000000000) (49999584521671/50000000000000) (12499896130439/12500000000000) (407664838751/100000000000000) (16306593551/4000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(68395/33554432) = (68395/16777216) by norm_num] at h3
  have h4 := trig_dbl (68395/16777216) (49999584521671/50000000000000) (12499896130439/12500000000000) (407664838751/100000000000000) (16306593551/4000000000000) (24999584523397/25000000000000) (99998338093929/100000000000000) (12499584523397/12500000000000) (49998338093929/50000000000000) (163064580493/20000000000000) (203830725629/25000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(68395/16777216) = (68395/8388608) by norm_num] at h4
  have h5 := trig_dbl (68395/8388608) (12499584523397/12500000000000) (49998338093929/50000000000000) (163064580493/20000000000000) (203830725629/25000000000000) (99993352484829/100000000000000) (49996676243097/50000000000000) (49993352484829/50000000000000) (24996676243097/25000000000000) (326118321063/20000000000000) (1630591605429/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(68395/8388608) = (68395/4194304) by norm_num] at h5
  have h6 := trig_dbl (68395/4194304) (49993352484829/50000000000000) (24996676243097/25000000000000) (326118321063/20000000000000) (1630591605429/100000000000000) (49986705853447/50000000000000) (49986705856177/50000000000000) (24986705853447/25000000000000) (24986705856177/25000000000000) (815187408833/25000000000000) (65214992713/2000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(68395/4194304) = (68395/2097152) by norm_num] at h6
  have h7 := trig_dbl (68395/2097152) (24986705853447/25000000000000) (24986705856177/25000000000000) (815187408833/25000000000000) (65214992713/2000000000000) (99893675105069/100000000000000) (49946837563449/50000000000000) (49893675105069/50000000000000) (24946837563449/25000000000000) (3259015679991/50000000000000) (651803136133/10000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(68395/2097152) = (68395/1048576) by norm_num] at h7
  have h8 := trig_dbl (68395/1048576) (49893675105069/50000000000000) (24946837563449/25000000000000) (3259015679991/50000000000000) (651803136133/10000000000000) (99575152619607/100000000000000) (49787576353369/50000000000000) (49575152619607/50000000000000) (24787576353369/25000000000000) (13008341559983/100000000000000) (6504170784183/50000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(68395/1048576) = (68395/524288) by norm_num] at h8
  have h9 := trig_dbl (68395/524288) (49575152619607/50000000000000) (24787576353369/25000000000000) (13008341559983/100000000000000) (6504170784183/50000000000000) (98307830290293/100000000000000) (6144239414741/6250000000000) (48307830290293/50000000000000) (3019239414741/3125000000000) (5159124145313/20000000000000) (25795620788527/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(68395/524288) = (68395/262144) by norm_num] at h9
  have h10 := trig_dbl (68395/262144) (48307830290293/50000000000000) (3019239414741/3125000000000) (5159124145313/20000000000000) (25795620788527/100000000000000) (93345858694229/100000000000000) (46672930014851/50000000000000) (43345858694229/50000000000000) (21672930014851/25000000000000) (24922609365833/50000000000000) (24922609603979/50000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(68395/262144) = (68395/131072) by norm_num] at h10
  have h11 := trig_dbl (68395/131072) (43345858694229/50000000000000) (21672930014851/25000000000000) (24922609365833/50000000000000) (24922609603979/50000000000000) (37577269318801/50000000000000) (75154543268581/100000000000000) (12577269318801/25000000000000) (25154543268581/50000000000000) (86423352309029/100000000000000) (86423355797519/100000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(68395/131072) = (68395/65536) by norm_num] at h11
  have h12 := trig_dbl (68395/65536) (12577269318801/25000000000000) (25154543268581/50000000000000) (86423352309029/100000000000000) (86423355797519/100000000000000) (3163754070353/12500000000000) (25310041882037/100000000000000) (-3086245929647/6250000000000) (-24689958117963/50000000000000) (43478791096971/50000000000000) (86957601712987/100000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(68395/65536) = (68395/32768) by norm_num] at h12
  have h13 := trig_dbl (68395/32768) (-3086245929647/6250000000000) (-24689958117963/50000000000000) (43478791096971/50000000000000) (86957601712987/100000000000000) (2438376127467/10000000000000) (24383779681953/100000000000000) (-2561623872533/5000000000000) (-25616220318047/50000000000000) (-85879214188343/100000000000000) (-8587916249631/10000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(68395/32768) = (68395/16384) by norm_num] at h13
  have h14 := trig_dbl (68395/16384) (-2561623872533/5000000000000) (-25616220318047/50000000000000) (-85879214188343/100000000000000) (-8587916249631/10000000000000) (6561907433827/25000000000000) (6561916864331/25000000000000) (-5938092566173/12500000000000) (-5938083135669/12500000000000) (87995981889393/100000000000000) (43998049043847/50000000000000) h13.1 h13.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(68395/16384) = (68395/8192) by norm_num] at h14
  have h15 := trig_dbl (68395/8192) (-5938092566173/12500000000000) (-5938083135669/12500000000000) (87995981889393/100000000000000) (43998049043847/50000000000000) (11283466024357/50000000000000) (22567003727641/100000000000000) (-13716533975643/25000000000000) (-27432996272359/50000000000000) (-83604636145083/100000000000000) (-41802196485123/50000000000000) h14.1 h14.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(68395/8192) = (68395/4096) by norm_num] at h15
  exact h15

theorem cs8_0_9 : ((4832005595221/5000000000000) ≤ Real.cos (76143/4096) ∧ Real.cos (76143/4096) ≤ (24160037874391/25000000000000)) ∧ ((-25703875202349/100000000000000) ≤ Real.sin (76143/4096) ∧ Real.sin (76143/4096) ≤ (-25703708471631/100000000000000)) := by
  have h0 := trig_base (76143/134217728) (12499997988499/12500000000000) (49999991953997/50000000000000) (11346190559/20000000000000) (56730952797/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (76143/134217728) (12499997988499/12500000000000) (49999991953997/50000000000000) (11346190559/20000000000000) (56730952797/100000000000000) (49999983907993/50000000000000) (99999967815991/100000000000000) (24999983907993/25000000000000) (49999967815991/50000000000000) (113461887331/100000000000000) (14182735917/12500000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(76143/134217728) = (76143/67108864) by norm_num] at h1
  have h2 := trig_dbl (76143/67108864) (24999983907993/25000000000000) (49999967815991/50000000000000) (113461887331/100000000000000) (14182735917/12500000000000) (19999974252797/20000000000000) (49999935632003/50000000000000) (9999974252797/10000000000000) (24999935632003/25000000000000) (45384725719/20000000000000) (113461814303/50000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(76143/67108864) = (76143/33554432) by norm_num] at h2
  have h3 := trig_dbl (76143/33554432) (9999974252797/10000000000000) (24999935632003/25000000000000) (45384725719/20000000000000) (113461814303/50000000000000) (49999742528301/50000000000000) (99999485056687/100000000000000) (24999742528301/25000000000000) (49999485056687/50000000000000) (22692304433/5000000000000) (453846088683/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(76143/33554432) = (76143/16777216) by norm_num] at h3
  have h4 := trig_dbl (76143/16777216) (24999742528301/25000000000000) (49999485056687/50000000000000) (22692304433/5000000000000) (453846088683/100000000000000) (49998970118507/50000000000000) (19999588047471/20000000000000) (24998970118507/25000000000000) (9999588047471/10000000000000) (453841414559/50000000000000) (453841414583/50000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(76143/16777216) = (76143/8388608) by norm_num] at h4
  have h5 := trig_dbl (76143/8388608) (24998970118507/25000000000000) (9999588047471/10000000000000) (453841414559/50000000000000) (453841414583/50000000000000) (312474253493/312500000000) (799934088953/800000000000) (156224253493/156250000000) (399934088953/400000000000) (113455679611/6250000000000) (363058174777/20000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(76143/8388608) = (76143/4194304) by norm_num] at h5
  have h6 := trig_dbl (76143/4194304) (156224253493/156250000000) (399934088953/400000000000) (113455679611/6250000000000) (363058174777/20000000000000) (99967047186207/100000000000000) (99967047191667/100000000000000) (49967047186207/50000000000000) (49967047191667/50000000000000) (1814991754421/50000000000000) (90749587729/2500000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(76143/4194304) = (76143/2097152) by norm_num] at h6
  have h7 := trig_dbl (76143/2097152) (49967047186207/50000000000000) (49967047191667/50000000000000) (1814991754421/50000000000000) (90749587729/2500000000000) (19973646436069/20000000000000) (24967058050543/25000000000000) (9973646436069/10000000000000) (12467058050543/12500000000000) (3627591145429/50000000000000) (7255182292287/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(76143/2097152) = (76143/1048576) by norm_num] at h7
  have h8 := trig_dbl (76143/1048576) (9973646436069/10000000000000) (12467058050543/12500000000000) (3627591145429/50000000000000) (7255182292287/100000000000000) (99473623231711/100000000000000) (9947362331879/10000000000000) (49473623231711/50000000000000) (4947362331879/5000000000000) (14472124599649/100000000000000) (2894424921767/20000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(76143/1048576) = (76143/524288) by norm_num] at h8
  have h9 := trig_dbl (76143/524288) (49473623231711/50000000000000) (4947362331879/5000000000000) (14472124599649/100000000000000) (2894424921767/20000000000000) (97905575826931/100000000000000) (97905576171581/100000000000000) (47905575826931/50000000000000) (47905576171581/50000000000000) (3579942199027/12500000000000) (7159884415201/25000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(76143/524288) = (76143/262144) by norm_num] at h9
  have h10 := trig_dbl (76143/262144) (47905575826931/50000000000000) (47905576171581/50000000000000) (3579942199027/12500000000000) (7159884415201/25000000000000) (91797767812393/100000000000000) (45898884566623/50000000000000) (41797767812393/50000000000000) (20898884566623/25000000000000) (10975948318177/20000000000000) (54879742117141/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(76143/262144) = (76143/131072) by norm_num] at h10
  have h11 := trig_dbl (76143/131072) (41797767812393/50000000000000) (20898884566623/25000000000000) (10975948318177/20000000000000) (54879742117141/100000000000000) (17470533940987/25000000000000) (34941070090323/50000000000000) (4970533940987/12500000000000) (9941070090323/25000000000000) (91754027864797/100000000000000) (45877015822087/50000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(76143/131072) = (76143/65536) by norm_num] at h11
  have h12 := trig_dbl (76143/65536) (4970533940987/12500000000000) (9941070090323/25000000000000) (91754027864797/100000000000000) (45877015822087/50000000000000) (7905986450721/50000000000000) (3162395985303/20000000000000) (-17094013549279/25000000000000) (-6837604014697/10000000000000) (36485320777939/50000000000000) (18242665192889/25000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(76143/65536) = (76143/32768) by norm_num] at h12
  have h13 := trig_dbl (76143/32768) (-17094013549279/25000000000000) (-6837604014697/10000000000000) (36485320777939/50000000000000) (18242665192889/25000000000000) (233764143309/500000000000) (4675284787567/10000000000000) (-16235856691/250000000000) (-324715212433/5000000000000) (-49894458557153/50000000000000) (-99788870331497/100000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(76143/32768) = (76143/16384) by norm_num] at h13
  have h14 := trig_dbl (76143/16384) (-16235856691/250000000000) (-324715212433/5000000000000) (-49894458557153/50000000000000) (-99788870331497/100000000000000) (421759876741/100000000000000) (210882433993/50000000000000) (-49578240123259/50000000000000) (-24789117566007/25000000000000) (1620148211407/12500000000000) (810079278809/6250000000000) h13.1 h13.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(76143/16384) = (76143/8192) by norm_num] at h14
  have h15 := trig_dbl (76143/8192) (-49578240123259/50000000000000) (-24789117566007/25000000000000) (1620148211407/12500000000000) (810079278809/6250000000000) (9832005595221/10000000000000) (49160037874391/50000000000000) (4832005595221/5000000000000) (24160037874391/25000000000000) (-25703875202349/100000000000000) (-25703708471631/100000000000000) h14.1 h14.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(76143/8192) = (76143/4096) by norm_num] at h15
  exact h15

theorem cs8_0_10 : ((34054299299783/50000000000000) ≤ Real.cos (29101/4096) ∧ Real.cos (29101/4096) ≤ (34054322355331/50000000000000)) ∧ ((73220283477421/100000000000000) ≤ Real.sin (29101/4096) ∧ Real.sin (29101/4096) ≤ (3661017887683/5000000000000)) := by
  have h0 := trig_base (29101/33554432) (49999981195747/50000000000000) (199999924783/200000000000) (17345545501/20000000000000) (10840965939/12500000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (29101/33554432) (49999981195747/50000000000000) (199999924783/200000000000) (17345545501/20000000000000) (10840965939/12500000000000) (49999962391501/50000000000000) (19999984956603/20000000000000) (24999962391501/25000000000000) (9999984956603/10000000000000) (6938215591/4000000000000) (173455389791/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(29101/33554432) = (29101/16777216) by norm_num] at h1
  have h2 := trig_dbl (29101/16777216) (24999962391501/25000000000000) (9999984956603/10000000000000) (6938215591/4000000000000) (173455389791/100000000000000) (49999849566117/50000000000000) (99999699132287/100000000000000) (24999849566117/25000000000000) (49999699132287/50000000000000) (173455128839/50000000000000) (346910257711/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(29101/16777216) = (29101/8388608) by norm_num] at h2
  have h3 := trig_dbl (29101/8388608) (24999849566117/25000000000000) (49999699132287/50000000000000) (173455128839/50000000000000) (346910257711/100000000000000) (24999699133139/25000000000000) (99998796532769/100000000000000) (12499699133139/12500000000000) (49998796532769/50000000000000) (693816340391/100000000000000) (693816340459/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(29101/8388608) = (29101/4194304) by norm_num] at h3
  have h4 := trig_dbl (29101/4194304) (12499699133139/12500000000000) (49998796532769/50000000000000) (693816340391/100000000000000) (693816340459/100000000000000) (99995186188157/100000000000000) (9999518618901/10000000000000) (49995186188157/50000000000000) (4999518618901/5000000000000) (693799640683/50000000000000) (1387599281509/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(29101/4194304) = (29101/2097152) by norm_num] at h4
  have h5 := trig_dbl (29101/2097152) (49995186188157/50000000000000) (4999518618901/5000000000000) (693799640683/50000000000000) (1387599281509/100000000000000) (99980745679539/100000000000000) (12497593210369/12500000000000) (49980745679539/50000000000000) (6247593210369/6250000000000) (2774931377057/100000000000000) (173433211087/6250000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(29101/2097152) = (29101/1048576) by norm_num] at h5
  have h6 := trig_dbl (29101/1048576) (49980745679539/50000000000000) (6247593210369/6250000000000) (2774931377057/100000000000000) (173433211087/6250000000000) (9992299754731/10000000000000) (99922997560957/100000000000000) (4992299754731/5000000000000) (49922997560957/50000000000000) (2773862788697/50000000000000) (5547725578443/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(29101/1048576) = (29101/524288) by norm_num] at h6
  have h7 := trig_dbl (29101/524288) (4992299754731/5000000000000) (49922997560957/50000000000000) (2773862788697/50000000000000) (5547725578443/100000000000000) (24923056841087/25000000000000) (99692227418853/100000000000000) (12423056841087/12500000000000) (49692227418853/50000000000000) (2215672723147/20000000000000) (11078363620859/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(29101/524288) = (29101/262144) by norm_num] at h7
  have h8 := trig_dbl (29101/262144) (12423056841087/12500000000000) (49692227418853/50000000000000) (2215672723147/20000000000000) (11078363620859/100000000000000) (49386349208601/50000000000000) (98772698633881/100000000000000) (24386349208601/25000000000000) (48772698633881/50000000000000) (275254281809/1250000000000) (22020342579059/100000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(29101/262144) = (29101/131072) by norm_num] at h8
  have h9 := trig_dbl (29101/131072) (24386349208601/25000000000000) (48772698633881/50000000000000) (275254281809/1250000000000) (22020342579059/100000000000000) (95151044435813/100000000000000) (11893880660157/12500000000000) (45151044435813/50000000000000) (5643880660157/6250000000000) (10739915259771/25000000000000) (42959661296931/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(29101/131072) = (29101/65536) by norm_num] at h9
  have h10 := trig_dbl (29101/65536) (45151044435813/50000000000000) (5643880660157/6250000000000) (10739915259771/25000000000000) (42959661296931/100000000000000) (8154467254579/10000000000000) (40772337799801/50000000000000) (3154467254579/5000000000000) (15772337799801/25000000000000) (3103477703237/4000000000000) (77586944499407/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(29101/65536) = (29101/32768) by norm_num] at h10
  have h11 := trig_dbl (29101/32768) (3154467254579/5000000000000) (15772337799801/25000000000000) (3103477703237/4000000000000) (77586944499407/100000000000000) (9950663660211/25000000000000) (19901331173683/50000000000000) (-2549336339789/12500000000000) (-5098668826317/25000000000000) (97898187901771/100000000000000) (3915927991997/4000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(29101/32768) = (29101/16384) by norm_num] at h11
  have h12 := trig_dbl (29101/16384) (-2549336339789/12500000000000) (-5098668826317/25000000000000) (97898187901771/100000000000000) (3915927991997/4000000000000) (4159427808073/100000000000000) (4159434094957/100000000000000) (-45840572191927/50000000000000) (-45840565905043/50000000000000) (-1996603506799/5000000000000) (-19966017552307/50000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(29101/16384) = (29101/8192) by norm_num] at h12
  have h13 := trig_dbl (29101/8192) (-45840572191927/50000000000000) (-45840565905043/50000000000000) (-1996603506799/5000000000000) (-19966017552307/50000000000000) (84054299299783/100000000000000) (84054322355331/100000000000000) (34054299299783/50000000000000) (34054322355331/50000000000000) (73220283477421/100000000000000) (3661017887683/5000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(29101/8192) = (29101/4096) by norm_num] at h13
  exact h13

theorem cs8_0_11 : ((13103547293143/50000000000000) ≤ Real.cos (11531/1024) ∧ Real.cos (11531/1024) ≤ (13103600977387/50000000000000)) ∧ ((-48252457148959/50000000000000) ≤ Real.sin (11531/1024) ∧ Real.sin (11531/1024) ≤ (-9650477532767/10000000000000)) := by
  have h0 := trig_base (11531/16777216) (49999988190427/50000000000000) (49999988190429/50000000000000) (34365055239/50000000000000) (68730110481/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (11531/16777216) (49999988190427/50000000000000) (49999988190429/50000000000000) (34365055239/50000000000000) (68730110481/100000000000000) (99999952761713/100000000000000) (49999976380861/50000000000000) (49999952761713/50000000000000) (24999976380861/25000000000000) (137460188489/100000000000000) (8591261781/6250000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(11531/16777216) = (11531/8388608) by norm_num] at h1
  have h2 := trig_dbl (11531/8388608) (49999952761713/50000000000000) (24999976380861/25000000000000) (137460188489/100000000000000) (8591261781/6250000000000) (99999811046941/100000000000000) (49999905523489/50000000000000) (49999811046941/50000000000000) (24999905523489/25000000000000) (137460058621/50000000000000) (274920117257/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(11531/8388608) = (11531/4194304) by norm_num] at h2
  have h3 := trig_dbl (11531/4194304) (49999811046941/50000000000000) (24999905523489/25000000000000) (137460058621/50000000000000) (274920117257/100000000000000) (12499905523649/12500000000000) (99999244189341/100000000000000) (6249905523649/6250000000000) (49999244189341/50000000000000) (137459539151/25000000000000) (109967631327/20000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(11531/4194304) = (11531/2097152) by norm_num] at h3
  have h4 := trig_dbl (11531/2097152) (6249905523649/6250000000000) (49999244189341/50000000000000) (137459539151/25000000000000) (109967631327/20000000000000) (99996976779617/100000000000000) (49998488390107/50000000000000) (49996976779617/50000000000000) (24998488390107/25000000000000) (1099659690263/100000000000000) (1099659690329/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(11531/2097152) = (11531/1048576) by norm_num] at h4
  have h5 := trig_dbl (11531/1048576) (49996976779617/50000000000000) (24998488390107/25000000000000) (1099659690263/100000000000000) (1099659690329/100000000000000) (49993953742031/50000000000000) (99987907486451/100000000000000) (24993953742031/25000000000000) (49987907486451/50000000000000) (1099593199991/50000000000000) (2199186400141/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(11531/1048576) = (11531/524288) by norm_num] at h5
  have h6 := trig_dbl (11531/524288) (24993953742031/25000000000000) (49987907486451/50000000000000) (1099593199991/50000000000000) (2199186400141/100000000000000) (19990327157081/20000000000000) (1249395447437/1250000000000) (9990327157081/10000000000000) (624395447437/625000000000) (43973090521/1000000000000) (4397309052629/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(11531/524288) = (11531/262144) by norm_num] at h6
  have h7 := trig_dbl (11531/262144) (9990327157081/10000000000000) (624395447437/625000000000) (43973090521/1000000000000) (4397309052629/100000000000000) (9980663670551/10000000000000) (49903318371847/50000000000000) (4980663670551/5000000000000) (24903318371847/25000000000000) (4393055604127/50000000000000) (8786111210993/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(11531/262144) = (11531/131072) by norm_num] at h7
  have h8 := trig_dbl (11531/131072) (4980663670551/5000000000000) (24903318371847/25000000000000) (4393055604127/50000000000000) (8786111210993/100000000000000) (49614021198293/50000000000000) (24807010637183/25000000000000) (24614021198293/25000000000000) (12307010637183/12500000000000) (4376066490037/25000000000000) (8752132989513/50000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(11531/131072) = (11531/65536) by norm_num] at h8
  have h9 := trig_dbl (11531/65536) (24614021198293/25000000000000) (12307010637183/12500000000000) (4376066490037/25000000000000) (8752132989513/50000000000000) (48468003164001/50000000000000) (96936006927191/100000000000000) (23468003164001/25000000000000) (46936006927191/50000000000000) (34468029872291/100000000000000) (34468030015993/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(11531/65536) = (11531/32768) by norm_num] at h9
  have h10 := trig_dbl (11531/32768) (23468003164001/25000000000000) (46936006927191/50000000000000) (34468029872291/100000000000000) (34468030015993/100000000000000) (88119547600889/100000000000000) (88119549850773/100000000000000) (38119547600889/50000000000000) (38119549850773/50000000000000) (4044479170499/6250000000000) (64711667823891/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(11531/32768) = (11531/16384) by norm_num] at h10
  have h11 := trig_dbl (11531/16384) (38119547600889/50000000000000) (38119549850773/50000000000000) (4044479170499/6250000000000) (64711667823891/100000000000000) (58123996371857/100000000000000) (58124003233023/100000000000000) (8123996371857/50000000000000) (8124003233023/50000000000000) (9867117840681/10000000000000) (4933559295079/5000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(11531/16384) = (11531/8192) by norm_num] at h11
  have h12 := trig_dbl (11531/8192) (8123996371857/50000000000000) (8124003233023/50000000000000) (9867117840681/10000000000000) (4933559295079/5000000000000) (2639972681997/100000000000000) (2639977141207/100000000000000) (-47360027318003/50000000000000) (-47360022858793/50000000000000) (32064171815351/100000000000000) (16032100665413/50000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(11531/8192) = (11531/4096) by norm_num] at h12
  have h13 := trig_dbl (11531/4096) (-47360027318003/50000000000000) (-47360022858793/50000000000000) (32064171815351/100000000000000) (16032100665413/50000000000000) (17943774121483/20000000000000) (1121486093781/1250000000000) (7943774121483/10000000000000) (496486093781/625000000000) (-12148491607663/20000000000000) (-60742396404931/100000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(11531/4096) = (11531/2048) by norm_num] at h13
  have h14 := trig_dbl (11531/2048) (7943774121483/10000000000000) (496486093781/625000000000) (-12148491607663/20000000000000) (-60742396404931/100000000000000) (63103547293143/100000000000000) (63103600977387/100000000000000) (13103547293143/50000000000000) (13103600977387/50000000000000) (-48252457148959/50000000000000) (-9650477532767/10000000000000) h13.1 h13.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(11531/2048) = (11531/1024) by norm_num] at h14
  exact h14

theorem cs8_0_12 : ((-112880874001/1562500000000) ≤ Real.cos (29101/2048) ∧ Real.cos (29101/2048) ≤ (-112878911149/1562500000000)) ∧ ((49869308967101/50000000000000) ≤ Real.sin (29101/2048) ∧ Real.sin (29101/2048) ≤ (12467348329579/12500000000000)) := by
  have h := trig_dbl (29101/4096) (34054299299783/50000000000000) (34054322355331/50000000000000) (73220283477421/100000000000000) (3661017887683/5000000000000) (1449619125999/3125000000000) (1449621088851/3125000000000) (-112880874001/1562500000000) (-112878911149/1562500000000) (49869308967101/50000000000000) (12467348329579/12500000000000) cs8_0_10.1 cs8_0_10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(29101/4096) = (29101/2048) by norm_num] at h
  exact h

theorem cs8_0_13 : ((-1761632485607/2500000000000) ≤ Real.cos (67571/4096) ∧ Real.cos (67571/4096) ≤ (-8808147033509/12500000000000)) ∧ ((-35477693671353/50000000000000) ≤ Real.sin (67571/4096) ∧ Real.sin (67571/4096) ≤ (-17738787190481/25000000000000)) := by
  have h0 := trig_base (67571/134217728) (99999987327247/100000000000000) (99999987327249/100000000000000) (6293039503/12500000000000) (25172158013/50000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (67571/134217728) (99999987327247/100000000000000) (99999987327249/100000000000000) (6293039503/12500000000000) (25172158013/50000000000000) (19999994930899/20000000000000) (199999949309/200000000000) (9999994930899/10000000000000) (99999949309/100000000000) (100688619287/100000000000000) (25172154823/25000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(67571/134217728) = (67571/67108864) by norm_num] at h1
  have h2 := trig_dbl (67571/67108864) (9999994930899/10000000000000) (99999949309/100000000000) (100688619287/100000000000000) (25172154823/25000000000000) (19999979723601/20000000000000) (49999949309013/50000000000000) (9999979723601/10000000000000) (24999949309013/25000000000000) (201377136493/100000000000000) (25172142063/12500000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(67571/67108864) = (67571/33554432) by norm_num] at h2
  have h3 := trig_dbl (67571/33554432) (9999979723601/10000000000000) (24999949309013/25000000000000) (201377136493/100000000000000) (25172142063/12500000000000) (99999594472431/100000000000000) (24999898618129/25000000000000) (49999594472431/50000000000000) (12499898618129/12500000000000) (80550691269/20000000000000) (25172091023/6250000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(67571/33554432) = (67571/16777216) by norm_num] at h3
  have h4 := trig_dbl (67571/16777216) (49999594472431/50000000000000) (12499898618129/12500000000000) (80550691269/20000000000000) (25172091023/6250000000000) (49999188948151/50000000000000) (99998377896643/100000000000000) (24999188948151/25000000000000) (49998377896643/50000000000000) (12585943431/1562500000000) (805500379633/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(67571/16777216) = (67571/8388608) by norm_num] at h4
  have h5 := trig_dbl (67571/8388608) (24999188948151/25000000000000) (49998377896643/50000000000000) (12585943431/1562500000000) (805500379633/100000000000000) (12499188961307/12500000000000) (99993511691821/100000000000000) (6249188961307/6250000000000) (49993511691821/50000000000000) (805474247481/50000000000000) (50342140471/3125000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(67571/8388608) = (67571/4194304) by norm_num] at h5
  have h6 := trig_dbl (67571/4194304) (6249188961307/6250000000000) (49993511691821/50000000000000) (805474247481/50000000000000) (50342140471/3125000000000) (399896193783/400000000000) (9997404845121/10000000000000) (199896193783/200000000000) (4997404845121/5000000000000) (201342431039/6250000000000) (3221478896933/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(67571/4194304) = (67571/2097152) by norm_num] at h6
  have h7 := trig_dbl (67571/2097152) (199896193783/200000000000) (4997404845121/5000000000000) (201342431039/6250000000000) (3221478896933/100000000000000) (49948110361163/50000000000000) (24974055186039/25000000000000) (24948110361163/25000000000000) (12474055186039/12500000000000) (6439613697873/100000000000000) (1609903424799/25000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(67571/2097152) = (67571/1048576) by norm_num] at h7
  have h8 := trig_dbl (67571/1048576) (24948110361163/25000000000000) (12474055186039/12500000000000) (6439613697873/100000000000000) (1609903424799/25000000000000) (49792656847421/50000000000000) (49792656890991/50000000000000) (24792656847421/25000000000000) (24792656890991/25000000000000) (12852495457423/100000000000000) (12852495465687/100000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(67571/1048576) = (67571/524288) by norm_num] at h8
  have h9 := trig_dbl (67571/524288) (24792656847421/25000000000000) (24792656890991/25000000000000) (12852495457423/100000000000000) (12852495465687/100000000000000) (19669626673727/20000000000000) (19669626742861/20000000000000) (9669626673727/10000000000000) (9669626742861/10000000000000) (12745900380357/50000000000000) (1593237551369/6250000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(67571/524288) = (67571/262144) by norm_num] at h9
  have h10 := trig_dbl (67571/262144) (9669626673727/10000000000000) (9669626742861/10000000000000) (12745900380357/50000000000000) (1593237551369/6250000000000) (23375420002313/25000000000000) (93501681346253/100000000000000) (10875420002313/12500000000000) (43501681346253/50000000000000) (24649619659713/50000000000000) (24649619895117/50000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(67571/262144) = (67571/131072) by norm_num] at h10
  have h11 := trig_dbl (67571/131072) (10875420002313/12500000000000) (43501681346253/50000000000000) (24649619659713/50000000000000) (24649619895117/50000000000000) (37847923272547/50000000000000) (37847925599019/50000000000000) (12847923272547/25000000000000) (12847925599019/25000000000000) (5361499333933/6250000000000) (21445998199673/25000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(67571/131072) = (67571/65536) by norm_num] at h11
  have h12 := trig_dbl (67571/65536) (12847923272547/25000000000000) (12847925599019/25000000000000) (5361499333933/6250000000000) (21445998199673/25000000000000) (660276529669/2500000000000) (26411070751669/100000000000000) (-589723470331/1250000000000) (-23588929248331/50000000000000) (44085844523637/50000000000000) (88171708565151/100000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(67571/65536) = (67571/32768) by norm_num] at h12
  have h13 := trig_dbl (67571/32768) (-589723470331/1250000000000) (-23588929248331/50000000000000) (44085844523637/50000000000000) (88171708565151/100000000000000) (2225750332331/10000000000000) (1391095085837/6250000000000) (-2774249667669/5000000000000) (-1733904914163/3125000000000) (-10399385192011/12500000000000) (-83195029385679/100000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(67571/32768) = (67571/16384) by norm_num] at h13
  have h14 := trig_dbl (67571/16384) (-2774249667669/5000000000000) (-1733904914163/3125000000000) (-10399385192011/12500000000000) (-83195029385679/100000000000000) (3848225601739/12500000000000) (30785844874247/100000000000000) (-2401774398261/6250000000000) (-19214155125753/50000000000000) (11540181622861/12500000000000) (3692862836851/4000000000000) h13.1 h13.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(67571/16384) = (67571/8192) by norm_num] at h14
  have h15 := trig_dbl (67571/8192) (-2401774398261/6250000000000) (-19214155125753/50000000000000) (11540181622861/12500000000000) (3692862836851/4000000000000) (738367514393/5000000000000) (3691852966491/25000000000000) (-1761632485607/2500000000000) (-8808147033509/12500000000000) (-35477693671353/50000000000000) (-17738787190481/25000000000000) h14.1 h14.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(67571/8192) = (67571/4096) by norm_num] at h15
  exact h15

theorem cs8_0_14 : ((44255223706903/50000000000000) ≤ Real.cos (75225/4096) ∧ Real.cos (75225/4096) ≤ (22127629992851/25000000000000)) ∧ ((-4653925866091/10000000000000) ≤ Real.sin (75225/4096) ∧ Real.sin (75225/4096) ≤ (-46539078322189/100000000000000)) := by
  have h0 := trig_base (75225/134217728) (12499998036709/12500000000000) (49999992146837/50000000000000) (11209397921/20000000000000) (56046989607/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (75225/134217728) (12499998036709/12500000000000) (49999992146837/50000000000000) (11209397921/20000000000000) (56046989607/100000000000000) (49999984293673/50000000000000) (99999968587351/100000000000000) (24999984293673/25000000000000) (49999968587351/50000000000000) (28023490401/25000000000000) (112093961609/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(75225/134217728) = (75225/67108864) by norm_num] at h1
  have h2 := trig_dbl (75225/67108864) (24999984293673/25000000000000) (49999968587351/50000000000000) (28023490401/25000000000000) (112093961609/100000000000000) (99999874349423/100000000000000) (24999968587361/25000000000000) (49999874349423/50000000000000) (12499968587361/12500000000000) (224187782361/100000000000000) (56046945593/25000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(75225/67108864) = (75225/33554432) by norm_num] at h2
  have h3 := trig_dbl (75225/33554432) (49999874349423/50000000000000) (12499968587361/12500000000000) (224187782361/100000000000000) (56046945593/25000000000000) (99999497398323/100000000000000) (12499937174801/12500000000000) (49999497398323/50000000000000) (6249937174801/6250000000000) (448374437949/100000000000000) (112093609493/25000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(75225/33554432) = (75225/16777216) by norm_num] at h3
  have h4 := trig_dbl (75225/16777216) (49999497398323/50000000000000) (6249937174801/6250000000000) (448374437949/100000000000000) (112093609493/25000000000000) (24999497400849/25000000000000) (99997989603737/100000000000000) (12499497400849/12500000000000) (49997989603737/50000000000000) (224184965437/25000000000000) (224184965449/25000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(75225/16777216) = (75225/8388608) by norm_num] at h4
  have h5 := trig_dbl (75225/8388608) (12499497400849/12500000000000) (49997989603737/50000000000000) (224184965437/25000000000000) (224184965449/25000000000000) (99991958575251/100000000000000) (12498994822077/12500000000000) (49991958575251/50000000000000) (6248994822077/6250000000000) (358681522277/20000000000000) (896703805747/50000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(75225/8388608) = (75225/4194304) by norm_num] at h5
  have h6 := trig_dbl (75225/4194304) (49991958575251/50000000000000) (6248994822077/6250000000000) (358681522277/20000000000000) (896703805747/50000000000000) (3123994902737/3125000000000) (24991959223261/25000000000000) (1561494902737/1562500000000) (12491959223261/12500000000000) (143449534427/4000000000000) (112069948781/3125000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(75225/4194304) = (75225/2097152) by norm_num] at h6
  have h7 := trig_dbl (75225/2097152) (1561494902737/1562500000000) (12491959223261/12500000000000) (143449534427/4000000000000) (112069948781/3125000000000) (12483923616121/12500000000000) (49935694475397/50000000000000) (6233923616121/6250000000000) (24935694475397/25000000000000) (895982867231/12500000000000) (3583931469633/50000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(75225/2097152) = (75225/1048576) by norm_num] at h7
  have h8 := trig_dbl (75225/1048576) (6233923616121/6250000000000) (24935694475397/25000000000000) (895982867231/12500000000000) (3583931469633/50000000000000) (3979448693927/4000000000000) (12435777179407/12500000000000) (1979448693927/2000000000000) (6185777179407/6250000000000) (7149425607259/50000000000000) (2859770244721/20000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(75225/1048576) = (75225/524288) by norm_num] at h8
  have h9 := trig_dbl (75225/524288) (1979448693927/2000000000000) (6185777179407/6250000000000) (7149425607259/50000000000000) (2859770244721/20000000000000) (6122214268577/6250000000000) (48977714320989/50000000000000) (2997214268577/3125000000000) (23977714320989/25000000000000) (14151921180617/50000000000000) (7075960607257/25000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(75225/524288) = (75225/262144) by norm_num] at h9
  have h10 := trig_dbl (75225/262144) (2997214268577/3125000000000) (23977714320989/25000000000000) (14151921180617/50000000000000) (7075960607257/25000000000000) (45994462063419/50000000000000) (45994462724717/50000000000000) (20994462063419/25000000000000) (20994462724717/25000000000000) (13573228828903/25000000000000) (27146457917981/50000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(75225/262144) = (75225/131072) by norm_num] at h10
  have h11 := trig_dbl (75225/131072) (20994462063419/25000000000000) (20994462724717/25000000000000) (13573228828903/25000000000000) (27146457917981/50000000000000) (35261394986587/50000000000000) (35261397207963/50000000000000) (10261394986587/25000000000000) (10261397207963/25000000000000) (45594022036241/50000000000000) (18237609563749/20000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(75225/131072) = (75225/65536) by norm_num] at h11
  have h12 := trig_dbl (75225/65536) (10261394986587/25000000000000) (10261397207963/25000000000000) (45594022036241/50000000000000) (18237609563749/20000000000000) (421184908283/2500000000000) (3369480725107/20000000000000) (-828815091717/1250000000000) (-6630519274893/10000000000000) (74857323062563/100000000000000) (1497146846859/2000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(75225/65536) = (75225/32768) by norm_num] at h12
  have h13 := trig_dbl (75225/32768) (-828815091717/1250000000000) (-6630519274893/10000000000000) (74857323062563/100000000000000) (1497146846859/2000000000000) (43963785854727/100000000000000) (43963805200503/100000000000000) (-6036214145273/50000000000000) (-6036194799497/50000000000000) (-99268632095461/100000000000000) (-99268584686643/100000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(75225/32768) = (75225/16384) by norm_num] at h13
  have h14 := trig_dbl (75225/16384) (-6036214145273/50000000000000) (-6036194799497/50000000000000) (-99268632095461/100000000000000) (-99268584686643/100000000000000) (728712953149/50000000000000) (91089703019/6250000000000) (-24271287046851/25000000000000) (-3033910296981/3125000000000) (23968180585557/100000000000000) (23968268849461/100000000000000) h13.1 h13.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(75225/16384) = (75225/8192) by norm_num] at h14
  have h15 := trig_dbl (75225/8192) (-24271287046851/25000000000000) (-3033910296981/3125000000000) (23968180585557/100000000000000) (23968268849461/100000000000000) (94255223706903/100000000000000) (47127629992851/50000000000000) (44255223706903/50000000000000) (22127629992851/25000000000000) (-4653925866091/10000000000000) (-46539078322189/100000000000000) h14.1 h14.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(75225/8192) = (75225/4096) by norm_num] at h15
  exact h15

theorem cs8_0_15 : ((23497536093503/50000000000000) ≤ Real.cos (15083/2048) ∧ Real.cos (15083/2048) ≤ (2349756689181/5000000000000)) ∧ ((88269202630107/100000000000000) ≤ Real.sin (15083/2048) ∧ Real.sin (15083/2048) ≤ (88269289320887/100000000000000)) := by
  have h0 := trig_base (15083/16777216) (99999959588431/100000000000000) (49999979794219/50000000000000) (89901673601/100000000000000) (11237709201/12500000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (15083/16777216) (99999959588431/100000000000000) (49999979794219/50000000000000) (89901673601/100000000000000) (11237709201/12500000000000) (49999959588439/50000000000000) (99999919176893/100000000000000) (24999959588439/25000000000000) (49999919176893/50000000000000) (8990163727/5000000000000) (35960654911/20000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(15083/16777216) = (15083/8388608) by norm_num] at h1
  have h2 := trig_dbl (15083/8388608) (24999959588439/25000000000000) (49999919176893/50000000000000) (8990163727/5000000000000) (35960654911/20000000000000) (99999676707773/100000000000000) (49999838353917/50000000000000) (49999676707773/50000000000000) (24999838353917/25000000000000) (359605967789/100000000000000) (17980298391/5000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(15083/8388608) = (15083/4194304) by norm_num] at h2
  have h3 := trig_dbl (15083/4194304) (49999676707773/50000000000000) (24999838353917/25000000000000) (359605967789/100000000000000) (17980298391/5000000000000) (12499838354409/12500000000000) (99998706835517/100000000000000) (6249838354409/6250000000000) (49998706835517/50000000000000) (143841457053/20000000000000) (719207285329/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(15083/4194304) = (15083/2097152) by norm_num] at h3
  have h4 := trig_dbl (15083/2097152) (6249838354409/6250000000000) (49998706835517/50000000000000) (143841457053/20000000000000) (719207285329/100000000000000) (99994827407979/100000000000000) (99994827408959/100000000000000) (49994827407979/50000000000000) (49994827408959/50000000000000) (143837736839/10000000000000) (719188684263/50000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(15083/2097152) = (15083/1048576) by norm_num] at h4
  have h5 := trig_dbl (15083/1048576) (49994827407979/50000000000000) (49994827408959/50000000000000) (143837736839/10000000000000) (719188684263/50000000000000) (1562176729721/1562500000000) (6248706919129/6250000000000) (780926729721/781250000000) (3123706919129/3125000000000) (359557141401/12500000000000) (2876457131537/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(15083/1048576) = (15083/524288) by norm_num] at h5
  have h6 := trig_dbl (15083/524288) (780926729721/781250000000) (3123706919129/3125000000000) (359557141401/12500000000000) (2876457131537/100000000000000) (99917259930457/100000000000000) (24979314986533/25000000000000) (49917259930457/50000000000000) (12479314986533/12500000000000) (5750533787281/100000000000000) (5750533788391/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(15083/524288) = (15083/262144) by norm_num] at h6
  have h7 := trig_dbl (15083/262144) (49917259930457/50000000000000) (12479314986533/12500000000000) (5750533787281/100000000000000) (5750533788391/100000000000000) (1557333024353/1562500000000) (99669313621189/100000000000000) (776083024353/781250000000) (49669313621189/50000000000000) (11482035591943/100000000000000) (5741017798883/50000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(15083/262144) = (15083/131072) by norm_num] at h7
  have h8 := trig_dbl (15083/131072) (776083024353/781250000000) (49669313621189/50000000000000) (11482035591943/100000000000000) (5741017798883/50000000000000) (98681628375269/100000000000000) (49340814312001/50000000000000) (48681628375269/50000000000000) (24340814312001/25000000000000) (4562438608857/20000000000000) (5703048271151/25000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(15083/131072) = (15083/65536) by norm_num] at h8
  have h9 := trig_dbl (15083/65536) (48681628375269/50000000000000) (24340814312001/25000000000000) (4562438608857/20000000000000) (5703048271151/25000000000000) (94796037650711/100000000000000) (94796038619411/100000000000000) (44796037650711/50000000000000) (44796038619411/50000000000000) (44421388168271/100000000000000) (44421388473749/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(15083/65536) = (15083/32768) by norm_num] at h9
  have h10 := trig_dbl (15083/32768) (44796037650711/50000000000000) (44796038619411/50000000000000) (44421388168271/100000000000000) (44421388473749/100000000000000) (20066849892039/25000000000000) (80267403039671/100000000000000) (7566849892039/12500000000000) (30267403039671/50000000000000) (19899021768827/25000000000000) (79596089343917/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(15083/32768) = (15083/16384) by norm_num] at h10
  have h11 := trig_dbl (15083/16384) (7566849892039/12500000000000) (30267403039671/50000000000000) (19899021768827/25000000000000) (79596089343917/100000000000000) (1145144345773/3125000000000) (9161156867659/25000000000000) (-417355654227/1562500000000) (-3338843132341/12500000000000) (96366662862803/100000000000000) (1204583458277/1250000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(15083/16384) = (15083/8192) by norm_num] at h11
  have h12 := trig_dbl (15083/8192) (-417355654227/1562500000000) (-3338843132341/12500000000000) (96366662862803/100000000000000) (1204583458277/1250000000000) (7134639015923/100000000000000) (7134647997041/100000000000000) (-42865360984077/50000000000000) (-42865352002959/50000000000000) (-51480547051543/100000000000000) (-25740253638887/50000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(15083/8192) = (15083/4096) by norm_num] at h12
  have h13 := trig_dbl (15083/4096) (-42865360984077/50000000000000) (-42865352002959/50000000000000) (-51480547051543/100000000000000) (-25740253638887/50000000000000) (73497536093503/100000000000000) (7349756689181/10000000000000) (23497536093503/50000000000000) (2349756689181/5000000000000) (88269202630107/100000000000000) (88269289320887/100000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(15083/4096) = (15083/2048) by norm_num] at h13
  exact h13

theorem cs8_0_16 : ((31333668509593/50000000000000) ≤ Real.cos (11953/1024) ∧ Real.cos (11953/1024) ≤ (31333710325791/50000000000000)) ∧ ((-77928229884693/100000000000000) ≤ Real.sin (11953/1024) ∧ Real.sin (11953/1024) ≤ (-4870506618457/6250000000000)) := by
  have h0 := trig_base (11953/16777216) (2499999365511/2500000000000) (24999993655111/25000000000000) (71245425871/100000000000000) (569963407/800000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (11953/16777216) (2499999365511/2500000000000) (24999993655111/25000000000000) (71245425871/100000000000000) (569963407/800000000000) (49999974620443/50000000000000) (19999989848179/20000000000000) (24999974620443/25000000000000) (9999989848179/10000000000000) (71245407789/50000000000000) (142490815587/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(11953/16777216) = (11953/8388608) by norm_num] at h1
  have h2 := trig_dbl (11953/8388608) (24999974620443/25000000000000) (9999989848179/10000000000000) (71245407789/50000000000000) (142490815587/100000000000000) (99999796963647/100000000000000) (24999949240921/25000000000000) (49999796963647/50000000000000) (12499949240921/12500000000000) (284981341847/100000000000000) (142490670933/50000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(11953/8388608) = (11953/4194304) by norm_num] at h2
  have h3 := trig_dbl (11953/4194304) (49999796963647/50000000000000) (12499949240921/12500000000000) (284981341847/100000000000000) (142490670933/50000000000000) (24999796964059/25000000000000) (19999837571277/20000000000000) (12499796964059/12500000000000) (9999837571277/10000000000000) (569960369231/100000000000000) (56996036927/10000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(11953/4194304) = (11953/2097152) by norm_num] at h3
  have h4 := trig_dbl (11953/2097152) (12499796964059/12500000000000) (9999837571277/10000000000000) (569960369231/100000000000000) (56996036927/10000000000000) (99996751451327/100000000000000) (24999187862981/25000000000000) (49996751451327/50000000000000) (12499187862981/12500000000000) (1139902222871/100000000000000) (569951111477/50000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(11953/2097152) = (11953/1048576) by norm_num] at h4
  have h5 := trig_dbl (11953/1048576) (49996751451327/50000000000000) (12499187862981/12500000000000) (1139902222871/100000000000000) (569951111477/50000000000000) (9998700622743/10000000000000) (99987006229819/100000000000000) (4998700622743/5000000000000) (49987006229819/50000000000000) (2279656324627/100000000000000) (1139828162411/50000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(11953/1048576) = (11953/524288) by norm_num] at h5
  have h6 := trig_dbl (11953/524288) (4998700622743/5000000000000) (49987006229819/50000000000000) (2279656324627/100000000000000) (1139828162411/50000000000000) (19989606332649/20000000000000) (99948031672799/100000000000000) (9989606332649/10000000000000) (49948031672799/50000000000000) (4558127795821/100000000000000) (4558127796429/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(11953/524288) = (11953/262144) by norm_num] at h6
  have h7 := trig_dbl (11953/262144) (9989606332649/10000000000000) (49948031672799/50000000000000) (4558127795821/100000000000000) (4558127796429/100000000000000) (99792234681301/100000000000000) (49896117359739/50000000000000) (49792234681301/50000000000000) (24896117359739/25000000000000) (9106780458831/100000000000000) (9106780461789/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(11953/262144) = (11953/131072) by norm_num] at h7
  have h8 := trig_dbl (11953/131072) (49792234681301/50000000000000) (24896117359739/25000000000000) (9106780458831/100000000000000) (9106780461789/100000000000000) (9917066538231/10000000000000) (6198166595899/6250000000000) (4917066538231/5000000000000) (3073166595899/3125000000000) (18137877991887/100000000000000) (18137878011687/100000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(11953/131072) = (11953/65536) by norm_num] at h8
  have h9 := trig_dbl (11953/65536) (4917066538231/5000000000000) (3073166595899/3125000000000) (18137877991887/100000000000000) (18137878011687/100000000000000) (96710173365563/100000000000000) (96710173963771/100000000000000) (46710173365563/50000000000000) (46710173963771/50000000000000) (35674061179369/100000000000000) (7134812265729/20000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(11953/65536) = (11953/32768) by norm_num] at h9
  have h10 := trig_dbl (11953/32768) (46710173365563/50000000000000) (46710173963771/50000000000000) (35674061179369/100000000000000) (7134812265729/20000000000000) (43636805916819/50000000000000) (87273614069031/100000000000000) (18636805916819/25000000000000) (37273614069031/50000000000000) (66653663293681/100000000000000) (6665366442621/10000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(11953/32768) = (11953/16384) by norm_num] at h10
  have h11 := trig_dbl (11953/16384) (18636805916819/25000000000000) (37273614069031/50000000000000) (66653663293681/100000000000000) (6665366442621/10000000000000) (13893221391247/25000000000000) (55572892230683/100000000000000) (1393221391247/12500000000000) (5572892230683/50000000000000) (49688455457973/50000000000000) (99376918564371/100000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(11953/16384) = (11953/8192) by norm_num] at h11
  have h12 := trig_dbl (11953/8192) (1393221391247/12500000000000) (5572892230683/50000000000000) (49688455457973/50000000000000) (99376918564371/100000000000000) (621141070409/50000000000000) (1242285112593/100000000000000) (-24378858929591/25000000000000) (-48757714887407/50000000000000) (11076323046731/50000000000000) (4430534859013/20000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(11953/8192) = (11953/4096) by norm_num] at h12
  have h13 := trig_dbl (11953/4096) (-24378858929591/25000000000000) (-48757714887407/50000000000000) (11076323046731/50000000000000) (4430534859013/20000000000000) (47546295220833/50000000000000) (5943287627089/6250000000000) (22546295220833/25000000000000) (2818287627089/3125000000000) (-21602276862103/50000000000000) (-21602248044533/50000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(11953/4096) = (11953/2048) by norm_num] at h13
  have h14 := trig_dbl (11953/2048) (22546295220833/25000000000000) (2818287627089/3125000000000) (-21602276862103/50000000000000) (-21602248044533/50000000000000) (81333668509593/100000000000000) (81333710325791/100000000000000) (31333668509593/50000000000000) (31333710325791/50000000000000) (-77928229884693/100000000000000) (-4870506618457/6250000000000) h13.1 h13.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(11953/2048) = (11953/1024) by norm_num] at h14
  exact h14

theorem cs8_0_17 : ((-27914631901381/50000000000000) ≤ Real.cos (15083/1024) ∧ Real.cos (15083/1024) ≤ (-6978643501649/12500000000000)) ∧ ((41482175494913/50000000000000) ≤ Real.sin (15083/1024) ∧ Real.sin (15083/1024) ≤ (82964541212403/100000000000000)) := by
  have h := trig_dbl (15083/2048) (23497536093503/50000000000000) (2349756689181/5000000000000) (88269202630107/100000000000000) (88269289320887/100000000000000) (22085368098619/100000000000000) (5521356498351/25000000000000) (-27914631901381/50000000000000) (-6978643501649/12500000000000) (41482175494913/50000000000000) (82964541212403/100000000000000) cs8_0_15.1 cs8_0_15.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(15083/2048) = (15083/1024) by norm_num] at h
  exact h

theorem cs8_0_18 : ((-554603878251/3125000000000) ≤ Real.cos (70043/4096) ∧ Real.cos (70043/4096) ≤ (-8873579658469/50000000000000)) ∧ ((-1968253934059/2000000000000) ≤ Real.sin (70043/4096) ∧ Real.sin (70043/4096) ≤ (-98412454880337/100000000000000)) := by
  have h0 := trig_base (70043/134217728) (99999986383053/100000000000000) (19999997276611/20000000000000) (10437219861/20000000000000) (52186099307/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (70043/134217728) (99999986383053/100000000000000) (19999997276611/20000000000000) (10437219861/20000000000000) (52186099307/100000000000000) (99999972766107/100000000000000) (3124999148941/3125000000000) (49999972766107/50000000000000) (1562499148941/1562500000000) (104372184397/100000000000000) (52186092201/50000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(70043/134217728) = (70043/67108864) by norm_num] at h1
  have h2 := trig_dbl (70043/67108864) (49999972766107/50000000000000) (1562499148941/1562500000000) (104372184397/100000000000000) (52186092201/50000000000000) (99999891064457/100000000000000) (49999945532239/50000000000000) (49999891064457/50000000000000) (24999945532239/25000000000000) (41748851019/20000000000000) (104372127553/50000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(70043/67108864) = (70043/33554432) by norm_num] at h2
  have h3 := trig_dbl (70043/33554432) (49999891064457/50000000000000) (24999945532239/25000000000000) (41748851019/20000000000000) (104372127553/50000000000000) (49999782129151/50000000000000) (99999564258387/100000000000000) (24999782129151/25000000000000) (49999564258387/50000000000000) (417487600603/100000000000000) (208743800313/50000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(70043/33554432) = (70043/16777216) by norm_num] at h3
  have h4 := trig_dbl (70043/16777216) (24999782129151/25000000000000) (49999564258387/50000000000000) (417487600603/100000000000000) (208743800313/50000000000000) (49999128520401/50000000000000) (99998257041143/100000000000000) (24999128520401/25000000000000) (49998257041143/50000000000000) (166993584907/20000000000000) (104370990573/12500000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(70043/16777216) = (70043/8388608) by norm_num] at h4
  have h5 := trig_dbl (70043/8388608) (24999128520401/25000000000000) (49998257041143/50000000000000) (166993584907/20000000000000) (104370990573/12500000000000) (24998257071181/25000000000000) (99993028286089/100000000000000) (12498257071181/12500000000000) (49993028286089/50000000000000) (1669877636469/100000000000000) (1669877636579/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(70043/8388608) = (70043/4194304) by norm_num] at h5
  have h6 := trig_dbl (70043/4194304) (12498257071181/12500000000000) (49993028286089/50000000000000) (1669877636469/100000000000000) (1669877636579/100000000000000) (6248257192693/6250000000000) (24993028772137/25000000000000) (3123257192693/3125000000000) (12493028772137/12500000000000) (10435279989/312500000000) (3339289596793/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(70043/4194304) = (70043/2097152) by norm_num] at h6
  have h7 := trig_dbl (70043/2097152) (3123257192693/3125000000000) (12493028772137/12500000000000) (10435279989/312500000000) (3339289596793/100000000000000) (19977698287019/20000000000000) (24972122864231/25000000000000) (9977698287019/10000000000000) (12472122864231/12500000000000) (3337427280221/50000000000000) (3337427280899/50000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(70043/2097152) = (70043/1048576) by norm_num] at h7
  have h8 := trig_dbl (70043/1048576) (9977698287019/10000000000000) (12472122864231/12500000000000) (3337427280221/50000000000000) (3337427280899/50000000000000) (99554463106781/100000000000000) (6222153949619/6250000000000) (49554463106781/50000000000000) (3097153949619/3125000000000) (3329984245691/25000000000000) (13319936991299/100000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(70043/1048576) = (70043/524288) by norm_num] at h8
  have h9 := trig_dbl (70043/524288) (49554463106781/50000000000000) (3097153949619/3125000000000) (3329984245691/25000000000000) (13319936991299/100000000000000) (24556448138013/25000000000000) (613911205609/625000000000) (12056448138013/12500000000000) (301411205609/312500000000) (26402493031881/100000000000000) (13201246547609/50000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(70043/524288) = (70043/262144) by norm_num] at h9
  have h10 := trig_dbl (70043/262144) (12056448138013/12500000000000) (301411205609/312500000000) (26402493031881/100000000000000) (13201246547609/50000000000000) (46514541345471/50000000000000) (93029084023471/100000000000000) (21514541345471/25000000000000) (43029084023471/50000000000000) (50931246072499/100000000000000) (50931246559443/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(70043/262144) = (70043/131072) by norm_num] at h10
  have h11 := trig_dbl (70043/131072) (21514541345471/25000000000000) (43029084023471/50000000000000) (50931246072499/100000000000000) (50931246559443/100000000000000) (18515019572239/25000000000000) (37030041437979/50000000000000) (6015019572239/12500000000000) (12030041437979/25000000000000) (350643967809/400000000000) (2739406109533/3125000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(70043/131072) = (70043/65536) by norm_num] at h11
  have h12 := trig_dbl (70043/65536) (6015019572239/12500000000000) (12030041437979/25000000000000) (350643967809/400000000000) (2739406109533/3125000000000) (23155494690827/100000000000000) (23155503519919/100000000000000) (-26844505309173/50000000000000) (-26844496480081/50000000000000) (84365213170347/100000000000000) (42182616336813/50000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(70043/65536) = (70043/32768) by norm_num] at h12
  have h13 := trig_dbl (70043/32768) (-26844505309173/50000000000000) (-26844496480081/50000000000000) (84365213170347/100000000000000) (42182616336813/50000000000000) (28825079650763/100000000000000) (28825098611769/100000000000000) (-21174920349237/50000000000000) (-21174901388231/50000000000000) (-90589717456671/100000000000000) (-45294833359853/50000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(70043/32768) = (70043/16384) by norm_num] at h13
  have h14 := trig_dbl (70043/16384) (-21174920349237/50000000000000) (-21174901388231/50000000000000) (-90589717456671/100000000000000) (-45294833359853/50000000000000) (4483764488013/25000000000000) (8967545035931/50000000000000) (-8016235511987/12500000000000) (-16032454964069/25000000000000) (76729090383299/100000000000000) (19182300516049/25000000000000) h13.1 h13.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(70043/16384) = (70043/8192) by norm_num] at h14
  have h15 := trig_dbl (70043/8192) (-8016235511987/12500000000000) (-16032454964069/25000000000000) (76729090383299/100000000000000) (19182300516049/25000000000000) (2570396121749/6250000000000) (41126420341531/100000000000000) (-554603878251/3125000000000) (-8873579658469/50000000000000) (-1968253934059/2000000000000) (-98412454880337/100000000000000) h14.1 h14.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(70043/8192) = (70043/4096) by norm_num] at h15
  exact h15

theorem cs8_0_19 : ((49120879303943/50000000000000) ≤ Real.cos (77977/4096) ∧ Real.cos (77977/4096) ≤ (9824178668941/10000000000000)) ∧ ((18669523826913/100000000000000) ≤ Real.sin (77977/4096) ∧ Real.sin (77977/4096) ≤ (1866968307393/10000000000000)) := by
  have h0 := trig_base (77977/134217728) (12499997890433/12500000000000) (49999991561733/50000000000000) (58097389051/100000000000000) (58097389053/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (77977/134217728) (12499997890433/12500000000000) (49999991561733/50000000000000) (58097389051/100000000000000) (58097389053/100000000000000) (9999996624693/10000000000000) (19999993249387/20000000000000) (4999996624693/5000000000000) (9999993249387/10000000000000) (29048689623/25000000000000) (116194758497/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(77977/134217728) = (77977/67108864) by norm_num] at h1
  have h2 := trig_dbl (77977/67108864) (4999996624693/5000000000000) (9999993249387/10000000000000) (29048689623/25000000000000) (116194758497/100000000000000) (19999972997553/20000000000000) (49999932493893/50000000000000) (9999972997553/10000000000000) (24999932493893/25000000000000) (116194680053/50000000000000) (232389360117/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(77977/67108864) = (77977/33554432) by norm_num] at h2
  have h3 := trig_dbl (77977/33554432) (9999972997553/10000000000000) (24999932493893/25000000000000) (116194680053/50000000000000) (232389360117/100000000000000) (99999459951789/100000000000000) (49999729975937/50000000000000) (49999459951789/50000000000000) (24999729975937/25000000000000) (92955493039/20000000000000) (232388732609/50000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(77977/33554432) = (77977/16777216) by norm_num] at h3
  have h4 := trig_dbl (77977/16777216) (49999459951789/50000000000000) (24999729975937/25000000000000) (92955493039/20000000000000) (232388732609/50000000000000) (49998919909411/50000000000000) (99997839819163/100000000000000) (24998919909411/25000000000000) (49997839819163/50000000000000) (9295448903/1000000000000) (929544890349/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(77977/16777216) = (77977/8388608) by norm_num] at h4
  have h5 := trig_dbl (77977/8388608) (24998919909411/25000000000000) (49997839819163/50000000000000) (9295448903/1000000000000) (929544890349/100000000000000) (99991359461943/100000000000000) (24997839865827/25000000000000) (49991359461943/50000000000000) (12497839865827/12500000000000) (29047022831/1562500000000) (116188091331/6250000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(77977/8388608) = (77977/4194304) by norm_num] at h5
  have h6 := trig_dbl (77977/4194304) (49991359461943/50000000000000) (12497839865827/12500000000000) (29047022831/1562500000000) (116188091331/6250000000000) (99965440834127/100000000000000) (99965440839587/100000000000000) (49965440834127/50000000000000) (49965440839587/50000000000000) (232336025543/6250000000000) (1858688204507/50000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(77977/4194304) = (77977/2097152) by norm_num] at h6
  have h7 := trig_dbl (77977/2097152) (49965440834127/50000000000000) (49965440839587/50000000000000) (232336025543/6250000000000) (1858688204507/50000000000000) (19972362221989/20000000000000) (99861811131771/100000000000000) (9972362221989/10000000000000) (49861811131771/50000000000000) (7429614040259/100000000000000) (7429614041723/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(77977/2097152) = (77977/1048576) by norm_num] at h7
  have h8 := trig_dbl (77977/1048576) (9972362221989/10000000000000) (49861811131771/50000000000000) (7429614040259/100000000000000) (7429614041723/100000000000000) (99448008286553/100000000000000) (99448008373617/100000000000000) (49448008286553/50000000000000) (49448008373617/50000000000000) (14818160475807/100000000000000) (7409080242607/50000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(77977/1048576) = (77977/524288) by norm_num] at h8
  have h9 := trig_dbl (77977/524288) (49448008286553/50000000000000) (49448008373617/50000000000000) (14818160475807/100000000000000) (7409080242607/50000000000000) (2445105523507/2500000000000) (24451055321173/25000000000000) (1195105523507/1250000000000) (11951055321173/12500000000000) (29309140879967/100000000000000) (29309140950179/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(77977/524288) = (77977/262144) by norm_num] at h9
  have h10 := trig_dbl (77977/262144) (1195105523507/1250000000000) (11951055321173/12500000000000) (29309140879967/100000000000000) (29309140950179/100000000000000) (22852435397071/25000000000000) (11426217863179/12500000000000) (10352435397071/12500000000000) (5176217863179/6250000000000) (56044025847829/100000000000000) (7005503298233/12500000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(77977/262144) = (77977/131072) by norm_num] at h10
  have h11 := trig_dbl (77977/131072) (10352435397071/12500000000000) (5176217863179/6250000000000) (56044025847829/100000000000000) (7005503298233/12500000000000) (34295333968169/50000000000000) (857383403747/1250000000000) (9295333968169/25000000000000) (232383403747/625000000000) (23207686279257/25000000000000) (23207687240239/25000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(77977/131072) = (77977/65536) by norm_num] at h11
  have h12 := trig_dbl (77977/65536) (9295333968169/25000000000000) (232383403747/625000000000) (23207686279257/25000000000000) (23207687240239/25000000000000) (13824517372767/100000000000000) (13824523862283/100000000000000) (-36175482627233/50000000000000) (-36175476137717/50000000000000) (69031422270139/100000000000000) (69031441330977/100000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(77977/65536) = (77977/32768) by norm_num] at h12
  have h13 := trig_dbl (77977/32768) (-36175482627233/50000000000000) (-36175476137717/50000000000000) (69031422270139/100000000000000) (69031441330977/100000000000000) (52346602951621/100000000000000) (5234662173253/10000000000000) (2346602951621/50000000000000) (234662173253/5000000000000) (-19977965652813/20000000000000) (-99889782763443/100000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(77977/32768) = (77977/16384) by norm_num] at h13
  have h14 := trig_dbl (77977/16384) (2346602951621/50000000000000) (234662173253/5000000000000) (-19977965652813/20000000000000) (-99889782763443/100000000000000) (110130908251/50000000000000) (13766583889/6250000000000) (-24889869091749/25000000000000) (-3111233416111/3125000000000) (-4688072837263/50000000000000) (-9376066362779/100000000000000) h13.1 h13.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(77977/16384) = (77977/8192) by norm_num] at h14
  have h15 := trig_dbl (77977/8192) (-24889869091749/25000000000000) (-3111233416111/3125000000000) (-4688072837263/50000000000000) (-9376066362779/100000000000000) (99120879303943/100000000000000) (19824178668941/20000000000000) (49120879303943/50000000000000) (9824178668941/10000000000000) (18669523826913/100000000000000) (1866968307393/10000000000000) h14.1 h14.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(77977/8192) = (77977/4096) by norm_num] at h15
  exact h15

theorem cs8_0_20 : ((7766683536247/25000000000000) ≤ Real.cos (7719/1024) ∧ Real.cos (7719/1024) ≤ (3883350934551/12500000000000)) ∧ ((9505180533191/10000000000000) ≤ Real.sin (7719/1024) ∧ Real.sin (7719/1024) ≤ (47525952057477/50000000000000)) := by
  have h0 := trig_base (7719/8388608) (24999989415939/25000000000000) (24999989415941/25000000000000) (46008818807/50000000000000) (92017637623/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (7719/8388608) (24999989415939/25000000000000) (24999989415941/25000000000000) (46008818807/50000000000000) (92017637623/100000000000000) (99999915327529/100000000000000) (49999957663773/50000000000000) (49999915327529/50000000000000) (24999957663773/25000000000000) (92017598657/50000000000000) (184035197333/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7719/8388608) = (7719/4194304) by norm_num] at h1
  have h2 := trig_dbl (7719/4194304) (49999915327529/50000000000000) (24999957663773/25000000000000) (92017598657/50000000000000) (184035197333/100000000000000) (49999830655201/50000000000000) (99999661310471/100000000000000) (24999830655201/25000000000000) (49999661310471/50000000000000) (368069771319/100000000000000) (184034885679/50000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7719/4194304) = (7719/2097152) by norm_num] at h2
  have h3 := trig_dbl (7719/2097152) (24999830655201/25000000000000) (49999661310471/50000000000000) (368069771319/100000000000000) (184034885679/50000000000000) (24999661311549/25000000000000) (99998645246473/100000000000000) (12499661311549/12500000000000) (49998645246473/50000000000000) (736134556181/100000000000000) (736134556261/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7719/2097152) = (7719/1048576) by norm_num] at h3
  have h4 := trig_dbl (7719/1048576) (12499661311549/12500000000000) (49998645246473/50000000000000) (736134556181/100000000000000) (736134556261/100000000000000) (49997290529099/50000000000000) (99994581059307/100000000000000) (24997290529099/25000000000000) (49994581059307/50000000000000) (736114610559/50000000000000) (1472229221287/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7719/1048576) = (7719/524288) by norm_num] at h4
  have h5 := trig_dbl (7719/524288) (24997290529099/25000000000000) (49994581059307/50000000000000) (736114610559/50000000000000) (1472229221287/100000000000000) (99978325407389/100000000000000) (3999133016473/4000000000000) (49978325407389/50000000000000) (1999133016473/2000000000000) (2944139325257/100000000000000) (2944139325661/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7719/524288) = (7719/262144) by norm_num] at h5
  have h6 := trig_dbl (7719/262144) (49978325407389/50000000000000) (1999133016473/2000000000000) (2944139325257/100000000000000) (2944139325661/100000000000000) (49956660210537/50000000000000) (99913320438811/100000000000000) (24956660210537/25000000000000) (49913320438811/50000000000000) (1177145225939/20000000000000) (2942863065513/50000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7719/262144) = (7719/131072) by norm_num] at h6
  have h7 := trig_dbl (7719/131072) (24956660210537/25000000000000) (49913320438811/50000000000000) (1177145225939/20000000000000) (2942863065513/50000000000000) (3114174444321/3125000000000) (49826791144549/50000000000000) (1551674444321/1562500000000) (24826791144549/25000000000000) (5875522684443/50000000000000) (293776134393/2500000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7719/131072) = (7719/65536) by norm_num] at h7
  have h8 := trig_dbl (7719/65536) (1551674444321/1562500000000) (24826791144549/25000000000000) (5875522684443/50000000000000) (293776134393/2500000000000) (98619129084267/100000000000000) (9861912936561/10000000000000) (48619129084267/50000000000000) (4861912936561/5000000000000) (4667851978997/20000000000000) (466785198837/2000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7719/65536) = (7719/32768) by norm_num] at h8
  have h9 := trig_dbl (7719/32768) (48619129084267/50000000000000) (4861912936561/5000000000000) (4667851978997/20000000000000) (466785198837/2000000000000) (11819098564563/12500000000000) (94552789610797/100000000000000) (5569098564563/6250000000000) (44552789610797/50000000000000) (45389379582621/100000000000000) (45389379936417/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7719/32768) = (7719/16384) by norm_num] at h9
  have h10 := trig_dbl (7719/16384) (5569098564563/6250000000000) (44552789610797/50000000000000) (45389379582621/100000000000000) (45389379936417/100000000000000) (79398038583853/100000000000000) (39699021242079/50000000000000) (29398038583853/50000000000000) (14699021242079/25000000000000) (80888937177593/100000000000000) (80888939794869/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7719/16384) = (7719/8192) by norm_num] at h10
  have h11 := trig_dbl (7719/8192) (29398038583853/50000000000000) (14699021242079/25000000000000) (80888937177593/100000000000000) (80888939794869/100000000000000) (8642446725777/25000000000000) (6913959215203/20000000000000) (-3857553274223/12500000000000) (-3086040784797/10000000000000) (95119043846149/100000000000000) (95119059543523/100000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7719/8192) = (7719/4096) by norm_num] at h11
  have h12 := trig_dbl (7719/4096) (-3857553274223/12500000000000) (-3086040784797/10000000000000) (95119043846149/100000000000000) (95119059543523/100000000000000) (952364772543/10000000000000) (476182952431/5000000000000) (-4047635227457/5000000000000) (-2023817047569/2500000000000) (-58708294333301/100000000000000) (-58708249744021/100000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7719/4096) = (7719/2048) by norm_num] at h12
  have h13 := trig_dbl (7719/2048) (-4047635227457/5000000000000) (-2023817047569/2500000000000) (-58708294333301/100000000000000) (-58708249744021/100000000000000) (32766683536247/50000000000000) (16383350934551/25000000000000) (7766683536247/25000000000000) (3883350934551/12500000000000) (9505180533191/10000000000000) (47525952057477/50000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7719/2048) = (7719/1024) by norm_num] at h13
  exact h13

theorem cs8_0_21 : ((40726983390579/50000000000000) ≤ Real.cos (48937/4096) ∧ Real.cos (48937/4096) ≤ (10181753451031/12500000000000)) ∧ ((-5801079935993/10000000000000) ≤ Real.sin (48937/4096) ∧ Real.sin (48937/4096) ≤ (-58010684667471/100000000000000)) := by
  have h0 := trig_base (48937/67108864) (24999993353011/25000000000000) (6249998338253/6250000000000) (7292180607/10000000000000) (72921806073/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (48937/67108864) (24999993353011/25000000000000) (6249998338253/6250000000000) (7292180607/10000000000000) (72921806073/100000000000000) (19999989364819/20000000000000) (12499993353013/12500000000000) (9999989364819/10000000000000) (6249993353013/6250000000000) (145843573363/100000000000000) (14584357337/10000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(48937/67108864) = (48937/33554432) by norm_num] at h1
  have h2 := trig_dbl (48937/33554432) (9999989364819/10000000000000) (6249993353013/6250000000000) (145843573363/100000000000000) (14584357337/10000000000000) (99999787296493/100000000000000) (9999978729653/10000000000000) (49999787296493/50000000000000) (4999978729653/5000000000000) (291686836511/100000000000000) (145843418263/50000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(48937/33554432) = (48937/16777216) by norm_num] at h2
  have h3 := trig_dbl (48937/16777216) (49999787296493/50000000000000) (4999978729653/5000000000000) (291686836511/100000000000000) (145843418263/50000000000000) (99999149187781/100000000000000) (9999914918793/10000000000000) (49999149187781/50000000000000) (4999914918793/5000000000000) (583371191309/100000000000000) (29168559567/5000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(48937/16777216) = (48937/8388608) by norm_num] at h3
  have h4 := trig_dbl (48937/8388608) (49999149187781/50000000000000) (4999914918793/5000000000000) (583371191309/100000000000000) (29168559567/5000000000000) (99996596780079/100000000000000) (24999149195169/25000000000000) (49996596780079/50000000000000) (12499149195169/12500000000000) (291680632261/25000000000000) (116672252911/10000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(48937/8388608) = (48937/4194304) by norm_num] at h4
  have h5 := trig_dbl (48937/4194304) (49996596780079/50000000000000) (12499149195169/12500000000000) (291680632261/25000000000000) (116672252911/10000000000000) (12498298447949/12500000000000) (99986387585981/100000000000000) (6248298447949/6250000000000) (49986387585981/50000000000000) (2333286233553/100000000000000) (1166643116857/50000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(48937/4194304) = (48937/2097152) by norm_num] at h5
  have h6 := trig_dbl (48937/2097152) (6248298447949/6250000000000) (49986387585981/50000000000000) (2333286233553/100000000000000) (1166643116857/50000000000000) (99945557746283/100000000000000) (99945557755837/100000000000000) (49945557746283/50000000000000) (49945557755837/50000000000000) (4665302000553/100000000000000) (4665302001099/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(48937/2097152) = (48937/1048576) by norm_num] at h6
  have h7 := trig_dbl (48937/1048576) (49945557746283/50000000000000) (49945557755837/50000000000000) (4665302000553/100000000000000) (4665302001099/100000000000000) (99782349543491/100000000000000) (49891174790833/50000000000000) (49782349543491/50000000000000) (24891174790833/25000000000000) (4660222209449/50000000000000) (9320444421773/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(48937/1048576) = (48937/524288) by norm_num] at h7
  have h8 := trig_dbl (48937/524288) (49782349543491/50000000000000) (24891174790833/25000000000000) (4660222209449/50000000000000) (9320444421773/100000000000000) (24782823260703/25000000000000) (99131293194849/100000000000000) (12282823260703/12500000000000) (49131293194849/50000000000000) (1855974487849/10000000000000) (1159984056153/6250000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(48937/524288) = (48937/262144) by norm_num] at h8
  have h9 := trig_dbl (48937/262144) (12282823260703/12500000000000) (49131293194849/50000000000000) (1855974487849/10000000000000) (1159984056153/6250000000000) (48277679121173/50000000000000) (96555358839929/100000000000000) (23277679121173/25000000000000) (46555358839929/50000000000000) (9118642644249/25000000000000) (36474570729091/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(48937/262144) = (48937/131072) by norm_num] at h9
  have h10 := trig_dbl (48937/131072) (23277679121173/25000000000000) (46555358839929/50000000000000) (9118642644249/25000000000000) (36474570729091/100000000000000) (43348027621463/50000000000000) (86696057468583/100000000000000) (18348027621463/25000000000000) (36696057468583/50000000000000) (67923467997911/100000000000000) (67923469153009/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(48937/131072) = (48937/65536) by norm_num] at h10
  have h11 := trig_dbl (48937/65536) (18348027621463/25000000000000) (36696057468583/50000000000000) (67923467997911/100000000000000) (67923469153009/100000000000000) (2154560752627/4000000000000) (26932012674751/50000000000000) (154560752627/2000000000000) (1932012674751/25000000000000) (49850466678849/50000000000000) (49850470550087/50000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(48937/65536) = (48937/32768) by norm_num] at h11
  have h12 := trig_dbl (48937/32768) (154560752627/2000000000000) (1932012674751/25000000000000) (49850466678849/50000000000000) (49850470550087/50000000000000) (119445131263/20000000000000) (18663364877/3125000000000) (-9880554868737/10000000000000) (-1543836635123/1562500000000) (770492564869/5000000000000) (3852469637803/25000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(48937/32768) = (48937/16384) by norm_num] at h12
  have h13 := trig_dbl (48937/16384) (-9880554868737/10000000000000) (-1543836635123/1562500000000) (770492564869/5000000000000) (3852469637803/25000000000000) (48812678265813/50000000000000) (97625364514123/100000000000000) (23812678265813/25000000000000) (47625364514123/50000000000000) (-6090326021833/20000000000000) (-15225787503803/50000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(48937/16384) = (48937/8192) by norm_num] at h13
  have h14 := trig_dbl (48937/8192) (23812678265813/25000000000000) (47625364514123/50000000000000) (-6090326021833/20000000000000) (-15225787503803/50000000000000) (90726983390579/100000000000000) (22681753451031/25000000000000) (40726983390579/50000000000000) (10181753451031/12500000000000) (-5801079935993/10000000000000) (-58010684667471/100000000000000) h13.1 h13.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(48937/8192) = (48937/4096) by norm_num] at h14
  exact h14

theorem cs8_0_22 : ((-40348580295647/50000000000000) ≤ Real.cos (7719/512) ∧ Real.cos (7719/512) ≤ (-40348534732237/50000000000000)) ∧ ((7382372915619/12500000000000) ≤ Real.sin (7719/512) ∧ Real.sin (7719/512) ≤ (29529592054053/50000000000000)) := by
  have h := trig_dbl (7719/1024) (7766683536247/25000000000000) (3883350934551/12500000000000) (9505180533191/10000000000000) (47525952057477/50000000000000) (9651419704353/100000000000000) (9651465267763/100000000000000) (-40348580295647/50000000000000) (-40348534732237/50000000000000) (7382372915619/12500000000000) (29529592054053/50000000000000) cs8_0_20.1 cs8_0_20.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7719/1024) = (7719/512) by norm_num] at h
  exact h

theorem cs8_0_23 : ((1110292072973/5000000000000) ≤ Real.cos (71691/4096) ∧ Real.cos (71691/4096) ≤ (2775750120961/12500000000000)) ∧ ((-24375858234241/25000000000000) ≤ Real.sin (71691/4096) ∧ Real.sin (71691/4096) ≤ (-2437580100471/2500000000000)) := by
  have h0 := trig_base (71691/134217728) (19999997146949/20000000000000) (99999985734747/100000000000000) (53413954817/100000000000000) (26706977409/50000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (71691/134217728) (19999997146949/20000000000000) (99999985734747/100000000000000) (53413954817/100000000000000) (26706977409/50000000000000) (24999992867373/25000000000000) (99999971469497/100000000000000) (12499992867373/12500000000000) (49999971469497/50000000000000) (53413947197/50000000000000) (106827894397/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(71691/134217728) = (71691/67108864) by norm_num] at h1
  have h2 := trig_dbl (71691/67108864) (12499992867373/12500000000000) (49999971469497/50000000000000) (53413947197/50000000000000) (106827894397/100000000000000) (49999942939/50000000000) (99999885878021/100000000000000) (24999942939/25000000000) (49999885878021/50000000000000) (213655666873/100000000000000) (667673959/312500000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(71691/67108864) = (71691/33554432) by norm_num] at h2
  have h3 := trig_dbl (71691/33554432) (24999942939/25000000000) (49999885878021/50000000000000) (213655666873/100000000000000) (667673959/312500000000) (2499988587813/2500000000000) (19999908702521/20000000000000) (1249988587813/1250000000000) (9999908702521/10000000000000) (427310358433/100000000000000) (26706897403/6250000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(71691/33554432) = (71691/16777216) by norm_num] at h3
  have h4 := trig_dbl (71691/16777216) (1249988587813/1250000000000) (9999908702521/10000000000000) (427310358433/100000000000000) (26706897403/6250000000000) (19999634811683/20000000000000) (24999543514689/25000000000000) (9999634811683/10000000000000) (12499543514689/12500000000000) (106826614299/12500000000000) (34184516577/4000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(71691/16777216) = (71691/8388608) by norm_num] at h4
  have h5 := trig_dbl (71691/8388608) (9999634811683/10000000000000) (12499543514689/12500000000000) (106826614299/12500000000000) (34184516577/4000000000000) (49996348183511/50000000000000) (99992696368387/100000000000000) (24996348183511/25000000000000) (49992696368387/50000000000000) (1709163409853/100000000000000) (427290852483/25000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(71691/8388608) = (71691/4194304) by norm_num] at h5
  have h6 := trig_dbl (71691/4194304) (24996348183511/25000000000000) (49992696368387/50000000000000) (1709163409853/100000000000000) (427290852483/25000000000000) (9997078760181/10000000000000) (9997078760727/10000000000000) (4997078760181/5000000000000) (4997078760727/5000000000000) (53403554619/1562500000000) (854456873967/25000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(71691/4194304) = (71691/2097152) by norm_num] at h6
  have h7 := trig_dbl (71691/2097152) (4997078760181/5000000000000) (4997078760727/5000000000000) (53403554619/1562500000000) (854456873967/25000000000000) (6242699033863/6250000000000) (24970796140909/25000000000000) (3117699033863/3125000000000) (12470796140909/12500000000000) (3415830636861/50000000000000) (6831661274973/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(71691/2097152) = (71691/1048576) by norm_num] at h7
  have h8 := trig_dbl (71691/1048576) (3117699033863/3125000000000) (12470796140909/12500000000000) (3415830636861/50000000000000) (6831661274973/100000000000000) (49766642000641/50000000000000) (99533284088391/100000000000000) (24766642000641/25000000000000) (49533284088391/50000000000000) (13631400801767/100000000000000) (13631400810229/100000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(71691/1048576) = (71691/524288) by norm_num] at h8
  have h9 := trig_dbl (71691/524288) (24766642000641/25000000000000) (49533284088391/50000000000000) (13631400801767/100000000000000) (13631400810229/100000000000000) (49070924479033/50000000000000) (392567397213/400000000000) (24070924479033/25000000000000) (192567397213/200000000000) (27008321889969/100000000000000) (3376040244279/12500000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(71691/524288) = (71691/262144) by norm_num] at h9
  have h10 := trig_dbl (71691/262144) (24070924479033/25000000000000) (192567397213/200000000000) (27008321889969/100000000000000) (3376040244279/12500000000000) (92705504844049/100000000000000) (46352753086737/50000000000000) (42705504844049/50000000000000) (21352753086737/25000000000000) (13002305530377/25000000000000) (13002305654543/25000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(71691/262144) = (71691/131072) by norm_num] at h10
  have h11 := trig_dbl (71691/131072) (42705504844049/50000000000000) (21352753086737/25000000000000) (13002305530377/25000000000000) (13002305654543/25000000000000) (72950405759403/100000000000000) (36475205150653/50000000000000) (22950405759403/50000000000000) (11475205150653/25000000000000) (88843203489811/100000000000000) (44421603551959/50000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(71691/131072) = (71691/65536) by norm_num] at h11
  have h12 := trig_dbl (71691/65536) (22950405759403/50000000000000) (11475205150653/25000000000000) (88843203489811/100000000000000) (44421603551959/50000000000000) (21068844980849/100000000000000) (5267213329983/25000000000000) (-28931155019151/50000000000000) (-7232786670017/12500000000000) (40779751381127/50000000000000) (81559522220753/100000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(71691/65536) = (71691/32768) by norm_num] at h12
  have h13 := trig_dbl (71691/32768) (-28931155019151/50000000000000) (-7232786670017/12500000000000) (40779751381127/50000000000000) (81559522220753/100000000000000) (2092528120559/6250000000000) (16740234614843/50000000000000) (-1032471879441/3125000000000) (-8259765385157/25000000000000) (-4719222361313/5000000000000) (-94384397502727/100000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(71691/32768) = (71691/16384) by norm_num] at h13
  have h14 := trig_dbl (71691/16384) (-1032471879441/3125000000000) (-8259765385157/25000000000000) (-4719222361313/5000000000000) (-94384397502727/100000000000000) (5457897937427/50000000000000) (5457910691003/50000000000000) (-19542102062573/25000000000000) (-19542089308997/25000000000000) (62367438351353/100000000000000) (31183772037663/50000000000000) h13.1 h13.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(71691/16384) = (71691/8192) by norm_num] at h14
  have h15 := trig_dbl (71691/8192) (-19542102062573/25000000000000) (-19542089308997/25000000000000) (62367438351353/100000000000000) (31183772037663/50000000000000) (6110292072973/10000000000000) (15275750120961/25000000000000) (1110292072973/5000000000000) (2775750120961/12500000000000) (-24375858234241/25000000000000) (-2437580100471/2500000000000) h14.1 h14.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(71691/8192) = (71691/4096) by norm_num] at h15
  exact h15

theorem cs8_0_24 : ((40229943572719/50000000000000) ≤ Real.cos (19953/1024) ∧ Real.cos (19953/1024) ≤ (4022998720461/5000000000000)) ∧ ((59381722094863/100000000000000) ≤ Real.sin (19953/1024) ∧ Real.sin (19953/1024) ≤ (14845474780389/25000000000000)) := by
  have h0 := trig_base (19953/33554432) (99999982319821/100000000000000) (99999982319823/100000000000000) (11892914071/20000000000000) (59464570357/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (19953/33554432) (99999982319821/100000000000000) (99999982319823/100000000000000) (11892914071/20000000000000) (59464570357/100000000000000) (19999992927929/20000000000000) (1999999292793/2000000000000) (9999992927929/10000000000000) (999999292793/1000000000000) (118929119683/100000000000000) (14866139961/12500000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(19953/33554432) = (19953/16777216) by norm_num] at h1
  have h2 := trig_dbl (19953/16777216) (9999992927929/10000000000000) (999999292793/1000000000000) (118929119683/100000000000000) (14866139961/12500000000000) (9999985855863/10000000000000) (99999858558651/100000000000000) (4999985855863/5000000000000) (49999858558651/50000000000000) (4757161423/2000000000000) (237858071161/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(19953/16777216) = (19953/8388608) by norm_num] at h2
  have h3 := trig_dbl (19953/8388608) (4999985855863/5000000000000) (49999858558651/50000000000000) (4757161423/2000000000000) (237858071161/100000000000000) (2499985855883/2500000000000) (19999886847081/20000000000000) (1249985855883/1250000000000) (9999886847081/10000000000000) (475714796581/100000000000000) (118928699151/25000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(19953/8388608) = (19953/4194304) by norm_num] at h3
  have h4 := trig_dbl (19953/4194304) (1249985855883/1250000000000) (9999886847081/10000000000000) (475714796581/100000000000000) (118928699151/25000000000000) (99997736954083/100000000000000) (12499717119303/12500000000000) (49997736954083/50000000000000) (6249717119303/6250000000000) (14865919179/1562500000000) (190283765501/20000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(19953/4194304) = (19953/2097152) by norm_num] at h4
  have h5 := trig_dbl (19953/2097152) (49997736954083/50000000000000) (6249717119303/6250000000000) (14865919179/1562500000000) (190283765501/20000000000000) (99990948021187/100000000000000) (12498868502819/12500000000000) (49990948021187/50000000000000) (6248868502819/6250000000000) (475687882683/25000000000000) (475687882711/25000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(19953/2097152) = (19953/1048576) by norm_num] at h5
  have h6 := trig_dbl (19953/1048576) (49990948021187/50000000000000) (6248868502819/6250000000000) (475687882683/25000000000000) (475687882711/25000000000000) (2499094884057/2500000000000) (4998189768387/5000000000000) (1249094884057/1250000000000) (2498189768387/2500000000000) (1902407057401/50000000000000) (3804814115131/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(19953/1048576) = (19953/524288) by norm_num] at h6
  have h7 := trig_dbl (19953/524288) (1249094884057/1250000000000) (2498189768387/2500000000000) (1902407057401/50000000000000) (3804814115131/100000000000000) (99855233880151/100000000000000) (12481904237747/12500000000000) (49855233880151/50000000000000) (6231904237747/6250000000000) (7604118152939/100000000000000) (1901029538607/25000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(19953/524288) = (19953/262144) by norm_num] at h7
  have h8 := trig_dbl (19953/262144) (49855233880151/50000000000000) (6231904237747/6250000000000) (7604118152939/100000000000000) (1901029538607/25000000000000) (49710886904891/50000000000000) (9942177389683/10000000000000) (24710886904891/25000000000000) (4942177389683/5000000000000) (15164203558683/100000000000000) (15164203568291/100000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(19953/262144) = (19953/131072) by norm_num] at h8
  have h9 := trig_dbl (19953/131072) (24710886904891/25000000000000) (4942177389683/5000000000000) (15164203558683/100000000000000) (15164203568291/100000000000000) (9770046906021/10000000000000) (12212558675547/12500000000000) (4770046906021/5000000000000) (5962558675547/6250000000000) (7494418382827/25000000000000) (936802300097/3125000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(19953/131072) = (19953/65536) by norm_num] at h9
  have h10 := trig_dbl (19953/65536) (4770046906021/5000000000000) (5962558675547/6250000000000) (7494418382827/25000000000000) (936802300097/3125000000000) (45506694971281/50000000000000) (91013391255913/100000000000000) (20506694971281/25000000000000) (41013391255913/50000000000000) (57197963551089/100000000000000) (5719796410077/10000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(19953/65536) = (19953/32768) by norm_num] at h10
  have h11 := trig_dbl (19953/32768) (20506694971281/25000000000000) (41013391255913/50000000000000) (57197963551089/100000000000000) (5719796410077/10000000000000) (2691357047329/4000000000000) (2691357219697/4000000000000) (691357047329/2000000000000) (691357219697/2000000000000) (1876705906433/2000000000000) (46917649614131/50000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(19953/32768) = (19953/16384) by norm_num] at h11
  have h12 := trig_dbl (19953/16384) (691357047329/2000000000000) (691357219697/2000000000000) (1876705906433/2000000000000) (46917649614131/50000000000000) (5974682086143/50000000000000) (298734253267/2500000000000) (-19025317913857/25000000000000) (-951265746733/1250000000000) (3243684635441/5000000000000) (4054606973993/6250000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(19953/16384) = (19953/8192) by norm_num] at h12
  have h13 := trig_dbl (19953/8192) (-19025317913857/25000000000000) (-951265746733/1250000000000) (3243684635441/5000000000000) (4054606973993/6250000000000) (57914017338079/100000000000000) (57914035475733/100000000000000) (7914017338079/50000000000000) (7914035475733/50000000000000) (-98739438970827/100000000000000) (-24684848695193/25000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(19953/8192) = (19953/4096) by norm_num] at h13
  have h14 := trig_dbl (19953/4096) (7914017338079/50000000000000) (7914035475733/50000000000000) (-98739438970827/100000000000000) (-24684848695193/25000000000000) (313158352137/12500000000000) (2505278300447/100000000000000) (-5936841647863/6250000000000) (-47494721699553/50000000000000) (-7814274228691/25000000000000) (-15628505644929/50000000000000) h13.1 h13.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(19953/4096) = (19953/2048) by norm_num] at h14
  have h15 := trig_dbl (19953/2048) (-5936841647863/6250000000000) (-47494721699553/50000000000000) (-7814274228691/25000000000000) (-15628505644929/50000000000000) (90229943572719/100000000000000) (9022998720461/10000000000000) (40229943572719/50000000000000) (4022998720461/5000000000000) (59381722094863/100000000000000) (14845474780389/25000000000000) h14.1 h14.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(19953/2048) = (19953/1024) by norm_num] at h15
  exact h15

theorem cs8_0_25 : ((19588979031397/50000000000000) ≤ Real.cos (30521/4096) ∧ Real.cos (30521/4096) ≤ (9794507468201/25000000000000)) ∧ ((92005843347019/100000000000000) ≤ Real.sin (30521/4096) ∧ Real.sin (30521/4096) ≤ (23001485459387/25000000000000)) := by
  have h0 := trig_base (30521/33554432) (9999995863169/10000000000000) (49999979315849/50000000000000) (90959655613/100000000000000) (90959655621/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (30521/33554432) (9999995863169/10000000000000) (49999979315849/50000000000000) (90959655613/100000000000000) (90959655621/100000000000000) (99999917263397/100000000000000) (49999958631707/50000000000000) (49999917263397/50000000000000) (24999958631707/25000000000000) (181919235969/100000000000000) (90959617993/50000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(30521/33554432) = (30521/16777216) by norm_num] at h1
  have h2 := trig_dbl (30521/16777216) (49999917263397/50000000000000) (24999958631707/25000000000000) (181919235969/100000000000000) (90959617993/50000000000000) (99999669053861/100000000000000) (9999966905393/10000000000000) (49999669053861/50000000000000) (4999966905393/5000000000000) (181918934941/50000000000000) (363837869917/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(30521/16777216) = (30521/8388608) by norm_num] at h2
  have h3 := trig_dbl (30521/8388608) (49999669053861/50000000000000) (4999966905393/5000000000000) (181918934941/50000000000000) (363837869917/100000000000000) (3999947048793/4000000000000) (49999338110051/50000000000000) (1999947048793/2000000000000) (24999338110051/25000000000000) (363835461667/50000000000000) (363835461703/50000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(30521/8388608) = (30521/4194304) by norm_num] at h3
  have h4 := trig_dbl (30521/4194304) (1999947048793/2000000000000) (24999338110051/25000000000000) (363835461667/50000000000000) (363835461703/50000000000000) (19998940989879/20000000000000) (12499338118813/12500000000000) (9998940989879/10000000000000) (6249338118813/6250000000000) (727651657807/50000000000000) (1455303315767/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(30521/4194304) = (30521/2097152) by norm_num] at h4
  have h5 := trig_dbl (30521/2097152) (9998940989879/10000000000000) (6249338118813/6250000000000) (727651657807/50000000000000) (1455303315767/100000000000000) (49989410459541/50000000000000) (49989410461759/50000000000000) (24989410459541/25000000000000) (24989410461759/25000000000000) (2910298395039/100000000000000) (2910298395411/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(30521/2097152) = (30521/1048576) by norm_num] at h5
  have h6 := trig_dbl (30521/1048576) (24989410459541/25000000000000) (24989410461759/25000000000000) (2910298395039/100000000000000) (2910298395411/100000000000000) (49957650809233/50000000000000) (24978825409051/25000000000000) (24957650809233/25000000000000) (12478825409051/12500000000000) (5818131292269/100000000000000) (581813129353/10000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(30521/1048576) = (30521/524288) by norm_num] at h6
  have h7 := trig_dbl (30521/524288) (24957650809233/25000000000000) (12478825409051/12500000000000) (5818131292269/100000000000000) (581813129353/10000000000000) (99661493426497/100000000000000) (9966149349733/10000000000000) (49661493426497/50000000000000) (4966149349733/5000000000000) (11616551132377/100000000000000) (726034446189/6250000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(30521/524288) = (30521/262144) by norm_num] at h7
  have h8 := trig_dbl (30521/262144) (49661493426497/50000000000000) (4966149349733/5000000000000) (11616551132377/100000000000000) (726034446189/6250000000000) (49325278587/50000000000) (49325278727707/50000000000000) (24325278587/25000000000) (24325278727707/25000000000000) (5768952776991/25000000000000) (11537905577041/50000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(30521/262144) = (30521/131072) by norm_num] at h8
  have h9 := trig_dbl (30521/131072) (24325278587/25000000000) (24325278727707/25000000000000) (5768952776991/25000000000000) (11537905577041/50000000000000) (757400548269/800000000000) (47337534814451/50000000000000) (357400548269/400000000000) (22337534814451/25000000000000) (44906042705777/100000000000000) (22453021527639/50000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(30521/131072) = (30521/65536) by norm_num] at h9
  have h10 := trig_dbl (30521/65536) (357400548269/400000000000) (22337534814451/25000000000000) (44906042705777/100000000000000) (22453021527639/50000000000000) (79834469939363/100000000000000) (7983447385389/10000000000000) (29834469939363/50000000000000) (2983447385389/5000000000000) (80247221418179/100000000000000) (80247224010121/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(30521/65536) = (30521/32768) by norm_num] at h10
  have h11 := trig_dbl (30521/32768) (29834469939363/50000000000000) (2983447385389/5000000000000) (80247221418179/100000000000000) (80247224010121/100000000000000) (3560382386251/10000000000000) (17801916602769/50000000000000) (-1439617613749/5000000000000) (-7198083397231/25000000000000) (47882666302361/50000000000000) (95765348263089/100000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(30521/32768) = (30521/16384) by norm_num] at h11
  have h12 := trig_dbl (30521/16384) (-1439617613749/5000000000000) (-7198083397231/25000000000000) (47882666302361/50000000000000) (95765348263089/100000000000000) (4144992367479/50000000000000) (4144997747633/50000000000000) (-20855007632521/25000000000000) (-20855002252367/25000000000000) (-55146192858541/100000000000000) (-13786537013047/25000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(30521/16384) = (30521/8192) by norm_num] at h12
  have h13 := trig_dbl (30521/8192) (-20855007632521/25000000000000) (-20855002252367/25000000000000) (-55146192858541/100000000000000) (-13786537013047/25000000000000) (69588979031397/100000000000000) (34794507468201/50000000000000) (19588979031397/50000000000000) (9794507468201/25000000000000) (92005843347019/100000000000000) (23001485459387/25000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(30521/8192) = (30521/4096) by norm_num] at h13
  exact h13

theorem cs8_0_26 : ((36368583101511/50000000000000) ≤ Real.cos (24187/2048) ∧ Real.cos (24187/2048) ≤ (9092154874421/12500000000000)) ∧ ((-13724878550029/20000000000000) ≤ Real.sin (24187/2048) ∧ Real.sin (24187/2048) ≤ (-68624273543231/100000000000000)) := by
  have h0 := trig_base (24187/33554432) (24999993505073/25000000000000) (12499996752537/12500000000000) (14416574183/20000000000000) (72082870919/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (24187/33554432) (24999993505073/25000000000000) (12499996752537/12500000000000) (14416574183/20000000000000) (72082870919/100000000000000) (9999994804059/10000000000000) (99999948040599/100000000000000) (4999994804059/5000000000000) (49999948040599/50000000000000) (18020713047/12500000000000) (28833140877/20000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(24187/33554432) = (24187/16777216) by norm_num] at h1
  have h2 := trig_dbl (24187/16777216) (4999994804059/5000000000000) (49999948040599/50000000000000) (18020713047/12500000000000) (28833140877/20000000000000) (99999792162467/100000000000000) (12499974020313/12500000000000) (49999792162467/50000000000000) (6249974020313/6250000000000) (288331109121/100000000000000) (14416555457/5000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(24187/16777216) = (24187/8388608) by norm_num] at h2
  have h3 := trig_dbl (24187/8388608) (49999792162467/50000000000000) (6249974020313/6250000000000) (288331109121/100000000000000) (14416555457/5000000000000) (19999833730319/20000000000000) (3124974020367/3125000000000) (9999833730319/10000000000000) (1562474020367/1562500000000) (1441649553/250000000000) (14416495531/2500000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(24187/8388608) = (24187/4194304) by norm_num] at h3
  have h4 := trig_dbl (24187/4194304) (9999833730319/10000000000000) (1562474020367/1562500000000) (1441649553/250000000000) (14416495531/2500000000000) (3999866985361/4000000000000) (49998337317311/50000000000000) (1999866985361/2000000000000) (24998337317311/25000000000000) (1153300466191/100000000000000) (46132018651/4000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(24187/4194304) = (24187/2097152) by norm_num] at h4
  have h5 := trig_dbl (24187/2097152) (1999866985361/2000000000000) (24998337317311/25000000000000) (1153300466191/100000000000000) (46132018651/4000000000000) (49993349489211/50000000000000) (99986698980811/100000000000000) (24993349489211/25000000000000) (49986698980811/50000000000000) (288305940817/12500000000000) (2306447526733/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(24187/2097152) = (24187/1048576) by norm_num] at h5
  have h6 := trig_dbl (24187/1048576) (24993349489211/25000000000000) (49986698980811/50000000000000) (288305940817/12500000000000) (2306447526733/100000000000000) (799574423923/800000000000) (99946802999929/100000000000000) (399574423923/400000000000) (49946802999929/50000000000000) (4611667928739/100000000000000) (2305833964677/50000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(24187/1048576) = (24187/524288) by norm_num] at h6
  have h7 := trig_dbl (24187/524288) (399574423923/400000000000) (49946802999929/50000000000000) (4611667928739/100000000000000) (2305833964677/50000000000000) (99787325158373/100000000000000) (99787325196549/100000000000000) (49787325158373/50000000000000) (49787325196549/50000000000000) (36854091119/400000000000) (4606761391371/50000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(24187/524288) = (24187/262144) by norm_num] at h7
  have h8 := trig_dbl (24187/262144) (49787325158373/50000000000000) (49787325196549/50000000000000) (36854091119/400000000000) (4606761391371/50000000000000) (49575554928511/50000000000000) (99151110009077/100000000000000) (24575554928511/25000000000000) (49151110009077/50000000000000) (18348666179579/100000000000000) (2293583274951/12500000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(24187/262144) = (24187/131072) by norm_num] at h8
  have h9 := trig_dbl (24187/131072) (24575554928511/25000000000000) (49151110009077/50000000000000) (18348666179579/100000000000000) (2293583274951/12500000000000) (96633264007081/100000000000000) (6039579037811/6250000000000) (46633264007081/50000000000000) (2914579037811/3125000000000) (9018573071223/25000000000000) (36074292435871/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(24187/131072) = (24187/65536) by norm_num] at h9
  have h10 := trig_dbl (24187/65536) (46633264007081/50000000000000) (2914579037811/3125000000000) (9018573071223/25000000000000) (36074292435871/100000000000000) (21746613119541/25000000000000) (86986454708709/100000000000000) (9246613119541/12500000000000) (36986454708709/50000000000000) (33645239919799/50000000000000) (67290480983971/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(24187/65536) = (24187/32768) by norm_num] at h10
  have h11 := trig_dbl (24187/32768) (9246613119541/12500000000000) (36986454708709/50000000000000) (33645239919799/50000000000000) (67290480983971/100000000000000) (54719906676779/100000000000000) (6839989159597/12500000000000) (4719906676779/50000000000000) (589989159597/6250000000000) (19910689078561/20000000000000) (24888363272409/25000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(24187/32768) = (24187/16384) by norm_num] at h11
  have h12 := trig_dbl (24187/16384) (4719906676779/50000000000000) (589989159597/6250000000000) (19910689078561/20000000000000) (24888363272409/25000000000000) (1782201523/200000000000) (222775813403/25000000000000) (-98217798477/100000000000) (-12277224186597/12500000000000) (9397659432117/50000000000000) (18795346599467/100000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(24187/16384) = (24187/8192) by norm_num] at h12
  have h13 := trig_dbl (24187/8192) (-98217798477/100000000000) (-12277224186597/12500000000000) (9397659432117/50000000000000) (18795346599467/100000000000000) (19293469917179/20000000000000) (48233679688343/50000000000000) (9293469917179/10000000000000) (23233679688343/25000000000000) (-36920751292237/100000000000000) (-9230173734191/25000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(24187/8192) = (24187/4096) by norm_num] at h13
  have h14 := trig_dbl (24187/4096) (9293469917179/10000000000000) (23233679688343/25000000000000) (-36920751292237/100000000000000) (-9230173734191/25000000000000) (86368583101511/100000000000000) (21592154874421/25000000000000) (36368583101511/50000000000000) (9092154874421/12500000000000) (-13724878550029/20000000000000) (-68624273543231/100000000000000) h13.1 h13.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(24187/4096) = (24187/2048) by norm_num] at h14
  exact h14

theorem cs8_0_27 : ((-346508760203/500000000000) ≤ Real.cos (30521/2048) ∧ Real.cos (30521/2048) ≤ (-4331352469107/6250000000000)) ∧ ((7209202144363/10000000000000) ≤ Real.sin (30521/2048) ∧ Real.sin (30521/2048) ≤ (72092230755739/100000000000000)) := by
  have h := trig_dbl (30521/4096) (19588979031397/50000000000000) (9794507468201/25000000000000) (92005843347019/100000000000000) (23001485459387/25000000000000) (153491239797/1000000000000) (1918647530893/12500000000000) (-346508760203/500000000000) (-4331352469107/6250000000000) (7209202144363/10000000000000) (72092230755739/100000000000000) cs8_0_25.1 cs8_0_25.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(30521/4096) = (30521/2048) by norm_num] at h
  exact h

theorem cs8_0_28 : ((1137592433863/50000000000000) ≤ Real.cos (70867/4096) ∧ Real.cos (70867/4096) ≤ (45505765889/2000000000000)) ∧ ((-12496773204219/12500000000000) ≤ Real.sin (70867/4096) ∧ Real.sin (70867/4096) ≤ (-19994807547347/20000000000000)) := by
  have h0 := trig_base (70867/134217728) (6249999128799/6250000000000) (19999997212157/20000000000000) (26400013531/50000000000000) (6600003383/12500000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (70867/134217728) (6249999128799/6250000000000) (19999997212157/20000000000000) (26400013531/50000000000000) (6600003383/12500000000000) (99999972121569/100000000000000) (24999993030393/25000000000000) (49999972121569/50000000000000) (12499993030393/12500000000000) (26400009851/25000000000000) (105600039409/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(70867/134217728) = (70867/67108864) by norm_num] at h1
  have h2 := trig_dbl (70867/67108864) (49999972121569/50000000000000) (12499993030393/12500000000000) (26400009851/25000000000000) (105600039409/100000000000000) (99999888486307/100000000000000) (1249998606079/1250000000000) (49999888486307/50000000000000) (624998606079/625000000000) (211199961049/100000000000000) (10559998053/5000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(70867/67108864) = (70867/33554432) by norm_num] at h2
  have h3 := trig_dbl (70867/33554432) (49999888486307/50000000000000) (624998606079/625000000000) (211199961049/100000000000000) (10559998053/5000000000000) (3999982157829/4000000000000) (49999776972889/50000000000000) (1999982157829/2000000000000) (24999776972889/25000000000000) (42239898003/10000000000000) (422398980053/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(70867/33554432) = (70867/16777216) by norm_num] at h3
  have h4 := trig_dbl (70867/16777216) (1999982157829/2000000000000) (24999776972889/25000000000000) (42239898003/10000000000000) (422398980053/100000000000000) (49999107895429/50000000000000) (99998215791071/100000000000000) (24999107895429/25000000000000) (49998215791071/50000000000000) (168958084709/20000000000000) (844790423593/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(70867/16777216) = (70867/8388608) by norm_num] at h4
  have h5 := trig_dbl (70867/8388608) (24999107895429/25000000000000) (49998215791071/50000000000000) (168958084709/20000000000000) (844790423593/100000000000000) (6249553955673/6250000000000) (99992863291621/100000000000000) (3124553955673/3125000000000) (49992863291621/50000000000000) (844760277889/50000000000000) (844760277941/50000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(70867/8388608) = (70867/4194304) by norm_num] at h5
  have h6 := trig_dbl (70867/4194304) (3124553955673/3125000000000) (49992863291621/50000000000000) (844760277889/50000000000000) (844760277941/50000000000000) (12496431900047/12500000000000) (99971455203789/100000000000000) (6246431900047/6250000000000) (49971455203789/50000000000000) (1689279403439/50000000000000) (422319850893/12500000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(70867/4194304) = (70867/2097152) by norm_num] at h6
  have h7 := trig_dbl (70867/2097152) (6246431900047/6250000000000) (49971455203789/50000000000000) (1689279403439/50000000000000) (422319850893/12500000000000) (99885853393727/100000000000000) (24971463351843/25000000000000) (49885853393727/50000000000000) (12471463351843/12500000000000) (6753260002389/100000000000000) (6753260003383/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(70867/2097152) = (70867/1048576) by norm_num] at h7
  have h8 := trig_dbl (70867/1048576) (49885853393727/50000000000000) (12471463351843/12500000000000) (6753260002389/100000000000000) (6753260003383/100000000000000) (6221495922051/6250000000000) (99543934807273/100000000000000) (3096495922051/3125000000000) (49543934807273/50000000000000) (2695137107271/20000000000000) (6737842771013/50000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(70867/1048576) = (70867/524288) by norm_num] at h8
  have h9 := trig_dbl (70867/524288) (3096495922051/3125000000000) (49543934807273/50000000000000) (2695137107271/20000000000000) (6737842771013/50000000000000) (98184058831651/100000000000000) (98184059047493/100000000000000) (48184058831651/50000000000000) (48184059047493/50000000000000) (5341107879701/20000000000000) (13352769719549/50000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(70867/524288) = (70867/262144) by norm_num] at h9
  have h10 := trig_dbl (70867/262144) (48184058831651/50000000000000) (48184059047493/50000000000000) (5341107879701/20000000000000) (13352769719549/50000000000000) (580425881373/625000000000) (23217035462923/25000000000000) (267925881373/312500000000) (10717035462923/12500000000000) (51471251260341/100000000000000) (51471251569147/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(70867/262144) = (70867/131072) by norm_num] at h10
  have h11 := trig_dbl (70867/131072) (267925881373/312500000000) (10717035462923/12500000000000) (51471251260341/100000000000000) (51471251569147/100000000000000) (36753550289663/50000000000000) (2297096982271/3125000000000) (11753550289663/25000000000000) (734596982271/1562500000000) (88259074299507/100000000000000) (88259076542013/100000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(70867/131072) = (70867/65536) by norm_num] at h11
  have h12 := trig_dbl (70867/65536) (11753550289663/25000000000000) (734596982271/1562500000000) (88259074299507/100000000000000) (88259076542013/100000000000000) (22103351105861/100000000000000) (11051678235887/50000000000000) (-27896648894139/50000000000000) (-13948321764113/25000000000000) (20747149365967/25000000000000) (82988609645809/100000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(70867/65536) = (70867/32768) by norm_num] at h12
  have h13 := trig_dbl (70867/32768) (-27896648894139/50000000000000) (-13948321764113/25000000000000) (20747149365967/25000000000000) (82988609645809/100000000000000) (7782227201409/25000000000000) (6225784156183/20000000000000) (-4717772798591/12500000000000) (-3774215843817/10000000000000) (-23151041055019/25000000000000) (-46302066407139/50000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(70867/32768) = (70867/16384) by norm_num] at h13
  have h14 := trig_dbl (70867/16384) (-4717772798591/12500000000000) (-3774215843817/10000000000000) (-23151041055019/25000000000000) (-46302066407139/50000000000000) (14244705235719/100000000000000) (14244723314641/100000000000000) (-35755294764281/50000000000000) (-35755276685359/50000000000000) (17475399263529/25000000000000) (69901665118997/100000000000000) h13.1 h13.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(70867/16384) = (70867/8192) by norm_num] at h14
  have h15 := trig_dbl (70867/8192) (-35755294764281/50000000000000) (-35755276685359/50000000000000) (17475399263529/25000000000000) (69901665118997/100000000000000) (51137592433863/100000000000000) (2045505765889/4000000000000) (1137592433863/50000000000000) (45505765889/2000000000000) (-12496773204219/12500000000000) (-19994807547347/20000000000000) h14.1 h14.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(70867/8192) = (70867/4096) by norm_num] at h15
  exact h15

theorem cs8_0_29 : ((11454422833953/12500000000000) ≤ Real.cos (78895/4096) ∧ Real.cos (78895/4096) ≤ (2290886054821/2500000000000)) ∧ ((20018393836267/50000000000000) ≤ Real.sin (78895/4096) ∧ Real.sin (78895/4096) ≤ (40036955928073/100000000000000)) := by
  have h0 := trig_base (78895/134217728) (1249999784047/1250000000000) (49999991361881/50000000000000) (58781352233/100000000000000) (11756270447/20000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (78895/134217728) (1249999784047/1250000000000) (49999991361881/50000000000000) (58781352233/100000000000000) (11756270447/20000000000000) (49999982723761/50000000000000) (99999965447527/100000000000000) (24999982723761/25000000000000) (49999965447527/50000000000000) (23512536831/20000000000000) (91845847/78125000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(78895/134217728) = (78895/67108864) by norm_num] at h1
  have h2 := trig_dbl (78895/67108864) (24999982723761/25000000000000) (49999965447527/50000000000000) (23512536831/20000000000000) (91845847/78125000000) (19999972358027/20000000000000) (24999965447539/25000000000000) (9999972358027/10000000000000) (12499965447539/12500000000000) (117562602913/50000000000000) (235125205837/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(78895/67108864) = (78895/33554432) by norm_num] at h2
  have h3 := trig_dbl (78895/33554432) (9999972358027/10000000000000) (12499965447539/12500000000000) (117562602913/50000000000000) (235125205837/100000000000000) (12499930895163/12500000000000) (99999447161389/100000000000000) (6249930895163/6250000000000) (49999447161389/50000000000000) (470249111787/100000000000000) (47024911181/10000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(78895/33554432) = (78895/16777216) by norm_num] at h3
  have h4 := trig_dbl (78895/16777216) (6249930895163/6250000000000) (49999447161389/50000000000000) (470249111787/100000000000000) (47024911181/10000000000000) (99997788657441/100000000000000) (49998894328891/50000000000000) (49997788657441/50000000000000) (24998894328891/25000000000000) (940487824697/100000000000000) (470243912373/50000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(78895/16777216) = (78895/8388608) by norm_num] at h4
  have h5 := trig_dbl (78895/8388608) (49997788657441/50000000000000) (24998894328891/25000000000000) (940487824697/100000000000000) (470243912373/50000000000000) (19998230965073/20000000000000) (9999115482673/10000000000000) (9998230965073/10000000000000) (4999115482673/5000000000000) (1880892459763/100000000000000) (15047139679/800000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(78895/8388608) = (78895/4194304) by norm_num] at h5
  have h6 := trig_dbl (78895/4194304) (9998230965073/10000000000000) (4999115482673/5000000000000) (1880892459763/100000000000000) (15047139679/800000000000) (3123894450967/3125000000000) (24991155609101/25000000000000) (1561394450967/1562500000000) (12491155609101/12500000000000) (1880559723317/50000000000000) (1880559723481/50000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(78895/4194304) = (78895/2097152) by norm_num] at h6
  have h7 := trig_dbl (78895/2097152) (1561394450967/1562500000000) (12491155609101/12500000000000) (1880559723317/50000000000000) (1880559723481/50000000000000) (99858539786671/100000000000000) (99858539808497/100000000000000) (49858539786671/50000000000000) (49858539808497/50000000000000) (7516916522749/100000000000000) (7516916524227/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(78895/2097152) = (78895/1048576) by norm_num] at h7
  have h8 := trig_dbl (78895/1048576) (49858539786671/50000000000000) (49858539808497/50000000000000) (7516916522749/100000000000000) (7516916524227/100000000000000) (49717479793181/50000000000000) (4971747983671/5000000000000) (24717479793181/25000000000000) (2471747983671/2500000000000) (7495649630451/50000000000000) (14991299270413/100000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(78895/1048576) = (78895/524288) by norm_num] at h8
  have h9 := trig_dbl (78895/524288) (24717479793181/25000000000000) (2471747983671/2500000000000) (7495649630451/50000000000000) (14991299270413/100000000000000) (97752609172209/100000000000000) (97752609516507/100000000000000) (47752609172209/50000000000000) (47752609516507/50000000000000) (29643770924389/100000000000000) (14821885497701/50000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(78895/524288) = (78895/262144) by norm_num] at h9
  have h10 := trig_dbl (78895/262144) (47752609172209/50000000000000) (47752609516507/50000000000000) (29643770924389/100000000000000) (14821885497701/50000000000000) (91212467310149/100000000000000) (570077928909/625000000000) (41212467310149/50000000000000) (257577928909/312500000000) (56622696293713/100000000000000) (7077837104701/12500000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(78895/262144) = (78895/131072) by norm_num] at h10
  have h11 := trig_dbl (78895/131072) (41212467310149/50000000000000) (257577928909/312500000000) (56622696293713/100000000000000) (7077837104701/12500000000000) (67938698471603/100000000000000) (16984675702029/25000000000000) (17938698471603/50000000000000) (4484675702029/12500000000000) (18668488160137/20000000000000) (93342444676309/100000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(78895/131072) = (78895/65536) by norm_num] at h11
  have h12 := trig_dbl (78895/65536) (17938698471603/50000000000000) (4484675702029/12500000000000) (18668488160137/20000000000000) (93342444676309/100000000000000) (12871876114203/100000000000000) (12871882337517/100000000000000) (-37128123885797/50000000000000) (-37128117662483/50000000000000) (66977676005077/100000000000000) (66977694977253/100000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(78895/65536) = (78895/32768) by norm_num] at h12
  have h13 := trig_dbl (78895/32768) (-37128123885797/50000000000000) (-37128117662483/50000000000000) (66977676005077/100000000000000) (66977694977253/100000000000000) (55139884846367/100000000000000) (13784975832791/25000000000000) (5139884846367/50000000000000) (1284975832791/12500000000000) (-99470246268023/100000000000000) (-49735100709523/50000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(78895/32768) = (78895/16384) by norm_num] at h13
  have h14 := trig_dbl (78895/16384) (5139884846367/50000000000000) (1284975832791/12500000000000) (-99470246268023/100000000000000) (-49735100709523/50000000000000) (264184162339/25000000000000) (1056744250149/100000000000000) (-12235815837661/12500000000000) (-48943255749851/50000000000000) (-20450698005789/100000000000000) (-20450615237553/100000000000000) h13.1 h13.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(78895/16384) = (78895/8192) by norm_num] at h14
  have h15 := trig_dbl (78895/8192) (-12235815837661/12500000000000) (-48943255749851/50000000000000) (-20450698005789/100000000000000) (-20450615237553/100000000000000) (23954422833953/25000000000000) (4790886054821/5000000000000) (11454422833953/12500000000000) (2290886054821/2500000000000) (20018393836267/50000000000000) (40036955928073/100000000000000) h14.1 h14.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(78895/8192) = (78895/4096) by norm_num] at h15
  exact h15

theorem cs8_0_30 : ((711572305229/5000000000000) ≤ Real.cos (31585/4096) ∧ Real.cos (31585/4096) ≤ (7115764693773/50000000000000)) ∧ ((49491042345409/50000000000000) ≤ Real.sin (31585/4096) ∧ Real.sin (31585/4096) ≤ (1979643903449/2000000000000)) := by
  have h0 := trig_base (31585/33554432) (99999955697113/100000000000000) (49999977848561/50000000000000) (23532655339/25000000000000) (18826124273/20000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (31585/33554432) (99999955697113/100000000000000) (49999977848561/50000000000000) (23532655339/25000000000000) (18826124273/20000000000000) (19999982278849/20000000000000) (12499988924283/12500000000000) (9999982278849/10000000000000) (6249988924283/6250000000000) (94130579653/50000000000000) (7530446373/4000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(31585/33554432) = (31585/16777216) by norm_num] at h1
  have h2 := trig_dbl (31585/16777216) (9999982278849/10000000000000) (6249988924283/6250000000000) (94130579653/50000000000000) (7530446373/4000000000000) (49999822788647/50000000000000) (99999645577371/100000000000000) (24999822788647/25000000000000) (49999645577371/50000000000000) (376521651371/100000000000000) (37652165141/10000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(31585/16777216) = (31585/8388608) by norm_num] at h2
  have h3 := trig_dbl (31585/8388608) (24999822788647/25000000000000) (49999645577371/50000000000000) (376521651371/100000000000000) (37652165141/10000000000000) (499992911571/500000000000) (99998582314509/100000000000000) (249992911571/250000000000) (49998582314509/50000000000000) (753037964829/100000000000000) (753037964909/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(31585/8388608) = (31585/4194304) by norm_num] at h3
  have h4 := trig_dbl (31585/4194304) (249992911571/250000000000) (49998582314509/50000000000000) (753037964829/100000000000000) (753037964909/100000000000000) (99994329337193/100000000000000) (9999432933843/10000000000000) (49994329337193/50000000000000) (4999432933843/5000000000000) (188254153351/12500000000000) (1506033226979/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(31585/4194304) = (31585/2097152) by norm_num] at h4
  have h5 := trig_dbl (31585/2097152) (49994329337193/50000000000000) (4999432933843/5000000000000) (188254153351/12500000000000) (1506033226979/100000000000000) (24994329658757/25000000000000) (99977318639977/100000000000000) (12494329658757/12500000000000) (49977318639977/50000000000000) (3011724845351/100000000000000) (3011724845769/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(31585/2097152) = (31585/1048576) by norm_num] at h5
  have h6 := trig_dbl (31585/1048576) (12494329658757/12500000000000) (49977318639977/50000000000000) (3011724845351/100000000000000) (3011724845769/100000000000000) (24977323779471/25000000000000) (12488661892209/12500000000000) (12477323779471/12500000000000) (6238661892209/6250000000000) (1204143457897/20000000000000) (3010358645459/50000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(31585/1048576) = (31585/524288) by norm_num] at h6
  have h7 := trig_dbl (31585/524288) (12477323779471/12500000000000) (6238661892209/6250000000000) (1204143457897/20000000000000) (3010358645459/50000000000000) (99637509566561/100000000000000) (9963750964557/10000000000000) (49637509566561/50000000000000) (4963750964557/5000000000000) (1201959024089/10000000000000) (12019590248517/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(31585/524288) = (31585/262144) by norm_num] at h7
  have h8 := trig_dbl (31585/262144) (49637509566561/50000000000000) (4963750964557/5000000000000) (1201959024089/10000000000000) (12019590248517/100000000000000) (98555294238817/100000000000000) (98555294552563/100000000000000) (48555294238817/50000000000000) (48555294552563/50000000000000) (5966225255683/25000000000000) (23864901075863/100000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(31585/262144) = (31585/131072) by norm_num] at h8
  have h9 := trig_dbl (31585/131072) (48555294238817/50000000000000) (48555294552563/50000000000000) (5966225255683/25000000000000) (23864901075863/100000000000000) (94304663944723/100000000000000) (94304665163447/100000000000000) (44304663944723/50000000000000) (44304665163447/50000000000000) (46350691645559/100000000000000) (46350692048253/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(31585/131072) = (31585/65536) by norm_num] at h9
  have h10 := trig_dbl (31585/65536) (44304663944723/50000000000000) (44304665163447/50000000000000) (46350691645559/100000000000000) (46350692048253/100000000000000) (78516129890193/100000000000000) (78516134209807/100000000000000) (28516129890193/50000000000000) (28516134209807/50000000000000) (41071036339239/50000000000000) (20535518912919/25000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(31585/65536) = (31585/32768) by norm_num] at h10
  have h11 := trig_dbl (31585/32768) (28516129890193/50000000000000) (28516134209807/50000000000000) (41071036339239/50000000000000) (20535518912919/25000000000000) (16263393278287/50000000000000) (3252679641087/10000000000000) (-8736606721713/25000000000000) (-1747320358913/5000000000000) (46847480278983/50000000000000) (93694978142213/100000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(31585/32768) = (31585/16384) by norm_num] at h11
  have h12 := trig_dbl (31585/16384) (-8736606721713/25000000000000) (-1747320358913/5000000000000) (46847480278983/50000000000000) (93694978142213/100000000000000) (12212513746687/100000000000000) (12212527521581/100000000000000) (-37787486253313/50000000000000) (-37787472478419/50000000000000) (-65486094066241/100000000000000) (-65486044844193/100000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(31585/16384) = (31585/8192) by norm_num] at h12
  have h13 := trig_dbl (31585/8192) (-37787486253313/50000000000000) (-37787472478419/50000000000000) (-65486094066241/100000000000000) (-65486044844193/100000000000000) (5711572305229/10000000000000) (57115764693773/100000000000000) (711572305229/5000000000000) (7115764693773/50000000000000) (49491042345409/50000000000000) (1979643903449/2000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(31585/8192) = (31585/4096) by norm_num] at h13
  exact h13

theorem cs8_0_31 : ((4706723715217/5000000000000) ≤ Real.cos (25031/2048) ∧ Real.cos (25031/2048) ≤ (47067254447991/50000000000000)) ∧ ((-33744644627961/100000000000000) ≤ Real.sin (25031/2048) ∧ Real.sin (25031/2048) ≤ (-33744537793367/100000000000000)) := by
  have h0 := trig_base (25031/33554432) (49999986087773/50000000000000) (1999999443511/2000000000000) (9324773281/12500000000000) (18649546563/25000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (25031/33554432) (49999986087773/50000000000000) (1999999443511/2000000000000) (9324773281/12500000000000) (18649546563/25000000000000) (99999944351099/100000000000000) (24999986087777/25000000000000) (49999944351099/50000000000000) (12499986087777/12500000000000) (74598165491/50000000000000) (149196330991/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(25031/33554432) = (25031/16777216) by norm_num] at h1
  have h2 := trig_dbl (25031/16777216) (49999944351099/50000000000000) (12499986087777/12500000000000) (74598165491/50000000000000) (149196330991/100000000000000) (99999777404519/100000000000000) (24999944351139/25000000000000) (49999777404519/50000000000000) (12499944351139/12500000000000) (298392329859/100000000000000) (149196164939/50000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(25031/16777216) = (25031/8388608) by norm_num] at h2
  have h3 := trig_dbl (25031/8388608) (49999777404519/50000000000000) (12499944351139/12500000000000) (298392329859/100000000000000) (149196164939/50000000000000) (99999109620057/100000000000000) (49999554810103/50000000000000) (49999109620057/50000000000000) (24999554810103/25000000000000) (298391001443/50000000000000) (298391001463/50000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(25031/8388608) = (25031/4194304) by norm_num] at h3
  have h4 := trig_dbl (25031/4194304) (49999109620057/50000000000000) (24999554810103/25000000000000) (298391001443/50000000000000) (298391001463/50000000000000) (99996438511939/100000000000000) (12499554814067/12500000000000) (49996438511939/50000000000000) (6249554814067/6250000000000) (596771375631/50000000000000) (1193542751347/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(25031/4194304) = (25031/2097152) by norm_num] at h4
  have h5 := trig_dbl (25031/2097152) (49996438511939/50000000000000) (6249554814067/6250000000000) (596771375631/50000000000000) (1193542751347/100000000000000) (99985754555123/100000000000000) (12498219319689/12500000000000) (49985754555123/50000000000000) (6248219319689/6250000000000) (2386915470993/100000000000000) (2386915471193/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(25031/2097152) = (25031/1048576) by norm_num] at h5
  have h6 := trig_dbl (25031/1048576) (49985754555123/50000000000000) (6248219319689/6250000000000) (2386915470993/100000000000000) (2386915471193/100000000000000) (99943026337799/100000000000000) (49971513173677/50000000000000) (49943026337799/50000000000000) (24971513173677/25000000000000) (190898833403/4000000000000) (596558854463/12500000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(25031/1048576) = (25031/524288) by norm_num] at h6
  have h7 := trig_dbl (25031/524288) (49943026337799/50000000000000) (24971513173677/25000000000000) (190898833403/4000000000000) (596558854463/12500000000000) (99772235191123/100000000000000) (997722352293/1000000000000) (49772235191123/50000000000000) (497722352293/500000000000) (9534065464501/100000000000000) (4767032733791/50000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(25031/524288) = (25031/262144) by norm_num] at h7
  have h8 := trig_dbl (25031/262144) (49772235191123/50000000000000) (497722352293/500000000000) (9534065464501/100000000000000) (4767032733791/50000000000000) (49545507918409/50000000000000) (99091015988831/100000000000000) (24545507918409/25000000000000) (49091015988831/50000000000000) (4745317486267/25000000000000) (9490634982881/50000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(25031/262144) = (25031/131072) by norm_num] at h8
  have h9 := trig_dbl (25031/131072) (24545507918409/25000000000000) (49091015988831/50000000000000) (4745317486267/25000000000000) (9490634982881/50000000000000) (24099278358907/25000000000000) (96397114032627/100000000000000) (11599278358907/12500000000000) (46397114032627/50000000000000) (745447858781/2000000000000) (18636196547551/50000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(25031/131072) = (25031/65536) by norm_num] at h9
  have h10 := trig_dbl (25031/65536) (11599278358907/12500000000000) (46397114032627/50000000000000) (745447858781/2000000000000) (18636196547551/50000000000000) (86107685406341/100000000000000) (10763460952783/12500000000000) (36107685406341/50000000000000) (4513460952783/6250000000000) (2161664304013/3125000000000) (34586629454047/50000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(25031/65536) = (25031/32768) by norm_num] at h10
  have h11 := trig_dbl (25031/32768) (36107685406341/50000000000000) (4513460952783/6250000000000) (2161664304013/3125000000000) (34586629454047/50000000000000) (52150597816131/100000000000000) (1303765105427/2500000000000) (2150597816131/50000000000000) (53765105427/1250000000000) (3996297965743/4000000000000) (49953728489349/50000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(25031/32768) = (25031/16384) by norm_num] at h11
  have h12 := trig_dbl (25031/16384) (2150597816131/50000000000000) (53765105427/1250000000000) (3996297965743/4000000000000) (49953728489349/50000000000000) (185002838669/100000000000000) (185003939941/100000000000000) (-49814997161331/50000000000000) (-49814996060059/50000000000000) (1718885935547/20000000000000) (4297227965923/50000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(25031/16384) = (25031/8192) by norm_num] at h12
  have h13 := trig_dbl (25031/8192) (-49814997161331/50000000000000) (-49814996060059/50000000000000) (1718885935547/20000000000000) (4297227965923/50000000000000) (99261353298547/100000000000000) (99261357687337/100000000000000) (49261353298547/50000000000000) (49261357687337/50000000000000) (-4281327978481/25000000000000) (-1070328701337/6250000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(25031/8192) = (25031/4096) by norm_num] at h13
  have h14 := trig_dbl (25031/4096) (49261353298547/50000000000000) (49261357687337/50000000000000) (-4281327978481/25000000000000) (-1070328701337/6250000000000) (9706723715217/10000000000000) (97067254447991/100000000000000) (4706723715217/5000000000000) (47067254447991/50000000000000) (-33744644627961/100000000000000) (-33744537793367/100000000000000) h13.1 h13.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(25031/4096) = (25031/2048) by norm_num] at h14
  exact h14

theorem cs8_0_32 : ((-1918986376709/2000000000000) ≤ Real.cos (31585/2048) ∧ Real.cos (31585/2048) ≤ (-23987317856457/25000000000000)) ∧ ((14086582035963/50000000000000) ≤ Real.sin (31585/2048) ∧ Real.sin (31585/2048) ≤ (28173360388811/100000000000000)) := by
  have h := trig_dbl (31585/4096) (711572305229/5000000000000) (7115764693773/50000000000000) (49491042345409/50000000000000) (1979643903449/2000000000000) (81013623291/4000000000000) (1012682143543/50000000000000) (-1918986376709/2000000000000) (-23987317856457/25000000000000) (14086582035963/50000000000000) (28173360388811/100000000000000) cs8_0_30.1 cs8_0_30.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(31585/4096) = (31585/2048) by norm_num] at h
  exact h

theorem cs8_0_33 : ((3663288274799/6250000000000) ≤ Real.cos (73339/4096) ∧ Real.cos (73339/4096) ≤ (29306370981177/50000000000000)) ∧ ((-16204407655019/20000000000000) ≤ Real.sin (73339/4096) ∧ Real.sin (73339/4096) ≤ (-40510915005187/50000000000000)) := by
  have h0 := trig_base (73339/134217728) (78124988337/78125000000) (49999992535681/50000000000000) (683022629/1250000000000) (27320905161/50000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (73339/134217728) (78124988337/78125000000) (49999992535681/50000000000000) (683022629/1250000000000) (27320905161/50000000000000) (49999985071361/50000000000000) (99999970142727/100000000000000) (24999985071361/25000000000000) (49999970142727/50000000000000) (4371344173/4000000000000) (10928360433/10000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(73339/134217728) = (73339/67108864) by norm_num] at h1
  have h2 := trig_dbl (73339/67108864) (24999985071361/25000000000000) (49999970142727/50000000000000) (4371344173/4000000000000) (10928360433/10000000000000) (99999880570923/100000000000000) (1562498133921/1562500000000) (49999880570923/50000000000000) (781248133921/781250000000) (218567078133/100000000000000) (853777649/390625000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(73339/67108864) = (73339/33554432) by norm_num] at h2
  have h3 := trig_dbl (73339/33554432) (49999880570923/50000000000000) (781248133921/781250000000) (218567078133/100000000000000) (853777649/390625000000) (49999761142131/50000000000000) (99999522284347/100000000000000) (24999761142131/25000000000000) (49999522284347/50000000000000) (87426622427/20000000000000) (218566556079/50000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(73339/33554432) = (73339/16777216) by norm_num] at h3
  have h4 := trig_dbl (73339/16777216) (24999761142131/25000000000000) (49999522284347/50000000000000) (87426622427/20000000000000) (218566556079/50000000000000) (1562470142909/1562500000000) (99998089146517/100000000000000) (781220142909/781250000000) (49998089146517/50000000000000) (174851574251/20000000000000) (874257871303/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(73339/16777216) = (73339/8388608) by norm_num] at h4
  have h5 := trig_dbl (73339/8388608) (781220142909/781250000000) (49998089146517/50000000000000) (174851574251/20000000000000) (874257871303/100000000000000) (49996178365379/50000000000000) (99992356732123/100000000000000) (24996178365379/25000000000000) (49992356732123/50000000000000) (34968978387/2000000000000) (1748448919459/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(73339/8388608) = (73339/4194304) by norm_num] at h5
  have h6 := trig_dbl (73339/4194304) (24996178365379/25000000000000) (49992356732123/50000000000000) (34968978387/2000000000000) (1748448919459/100000000000000) (49984714629907/50000000000000) (49984714632637/50000000000000) (24984714629907/25000000000000) (24984714632637/25000000000000) (1748181642033/50000000000000) (174818164219/5000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(73339/4194304) = (73339/2097152) by norm_num] at h6
  have h7 := trig_dbl (73339/2097152) (24984714629907/25000000000000) (24984714632637/25000000000000) (1748181642033/50000000000000) (174818164219/5000000000000) (49938877211031/50000000000000) (99877754443889/100000000000000) (24938877211031/25000000000000) (49877754443889/50000000000000) (6988451111589/100000000000000) (3494225556491/50000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(73339/2097152) = (73339/1048576) by norm_num] at h7
  have h8 := trig_dbl (73339/1048576) (24938877211031/25000000000000) (49877754443889/50000000000000) (6988451111589/100000000000000) (3494225556491/50000000000000) (99511615447501/100000000000000) (24877903883649/25000000000000) (49511615447501/50000000000000) (12377903883649/12500000000000) (217855155209/1562500000000) (6971364971129/50000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(73339/1048576) = (73339/524288) by norm_num] at h8
  have h9 := trig_dbl (73339/524288) (49511615447501/50000000000000) (12377903883649/12500000000000) (217855155209/1562500000000) (6971364971129/50000000000000) (6128500160553/6250000000000) (49028001456913/50000000000000) (3003500160553/3125000000000) (24028001456913/25000000000000) (13806541654993/50000000000000) (3451635422019/12500000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(73339/524288) = (73339/262144) by norm_num] at h9
  have h10 := trig_dbl (73339/262144) (3003500160553/3125000000000) (24028001456913/25000000000000) (13806541654993/50000000000000) (3451635422019/12500000000000) (18475035063177/20000000000000) (92375176642147/100000000000000) (8475035063177/10000000000000) (42375176642147/50000000000000) (2653948804957/5000000000000) (13269744151841/25000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(73339/262144) = (73339/131072) by norm_num] at h10
  have h11 := trig_dbl (73339/131072) (8475035063177/10000000000000) (42375176642147/50000000000000) (2653948804957/5000000000000) (13269744151841/25000000000000) (71826219322079/100000000000000) (71826223818127/100000000000000) (21826219322079/50000000000000) (21826223818127/50000000000000) (89969236711549/100000000000000) (44984620194429/50000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(73339/131072) = (73339/65536) by norm_num] at h11
  have h12 := trig_dbl (73339/65536) (21826219322079/50000000000000) (21826223818127/50000000000000) (89969236711549/100000000000000) (44984620194429/50000000000000) (19055353995819/100000000000000) (19055361846359/100000000000000) (-30944646004181/50000000000000) (-30944638153641/50000000000000) (19636882927063/25000000000000) (19636887774741/25000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(73339/65536) = (73339/32768) by norm_num] at h12
  have h13 := trig_dbl (73339/32768) (-30944646004181/50000000000000) (-30944638153641/50000000000000) (19636882927063/25000000000000) (19636887774741/25000000000000) (3830282521839/10000000000000) (9575711163241/25000000000000) (-1169717478161/5000000000000) (-2924288836759/12500000000000) (-97225046530111/100000000000000) (-4861249893147/5000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(73339/32768) = (73339/16384) by norm_num] at h13
  have h14 := trig_dbl (73339/16384) (-1169717478161/5000000000000) (-2924288836759/12500000000000) (-97225046530111/100000000000000) (-4861249893147/5000000000000) (5472937728507/100000000000000) (2736477957431/50000000000000) (-44527062271493/50000000000000) (-22263522042569/25000000000000) (22745118072361/50000000000000) (9098066899303/20000000000000) h13.1 h13.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(73339/16384) = (73339/8192) by norm_num] at h14
  have h15 := trig_dbl (73339/8192) (-44527062271493/50000000000000) (-22263522042569/25000000000000) (22745118072361/50000000000000) (9098066899303/20000000000000) (9913288274799/12500000000000) (79306370981177/100000000000000) (3663288274799/6250000000000) (29306370981177/50000000000000) (-16204407655019/20000000000000) (-40510915005187/50000000000000) h14.1 h14.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(73339/8192) = (73339/4096) by norm_num] at h15
  exact h15

theorem cs8_0_34 : ((731215444451/1562500000000) ≤ Real.cos (81647/4096) ∧ Real.cos (81647/4096) ≤ (23398981506773/50000000000000)) ∧ ((44186918909953/50000000000000) ≤ Real.sin (81647/4096) ∧ Real.sin (81647/4096) ≤ (4418705076671/5000000000000)) := by
  have h0 := trig_base (81647/134217728) (49999990748743/50000000000000) (99999981497489/100000000000000) (60831751647/100000000000000) (60831751649/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (81647/134217728) (49999990748743/50000000000000) (99999981497489/100000000000000) (60831751647/100000000000000) (60831751649/100000000000000) (3999998519799/4000000000000) (49999981497491/50000000000000) (1999998519799/2000000000000) (24999981497491/25000000000000) (121663480783/100000000000000) (30415870197/25000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(81647/134217728) = (81647/67108864) by norm_num] at h1
  have h2 := trig_dbl (81647/67108864) (1999998519799/2000000000000) (24999981497491/25000000000000) (121663480783/100000000000000) (30415870197/25000000000000) (49999925989977/50000000000000) (99999851979983/100000000000000) (24999925989977/25000000000000) (49999851979983/50000000000000) (243326781479/100000000000000) (24332678149/10000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(81647/67108864) = (81647/33554432) by norm_num] at h2
  have h3 := trig_dbl (81647/33554432) (24999925989977/25000000000000) (49999851979983/50000000000000) (243326781479/100000000000000) (24332678149/10000000000000) (24999851980173/25000000000000) (99999407920809/100000000000000) (12499851980173/12500000000000) (49999407920809/50000000000000) (121663030567/25000000000000) (486652122291/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(81647/33554432) = (81647/16777216) by norm_num] at h3
  have h4 := trig_dbl (81647/16777216) (12499851980173/12500000000000) (49999407920809/50000000000000) (121663030567/25000000000000) (486652122291/100000000000000) (9999763169679/10000000000000) (99997631697259/100000000000000) (4999763169679/5000000000000) (49997631697259/50000000000000) (973292719069/100000000000000) (973292719119/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(81647/16777216) = (81647/8388608) by norm_num] at h4
  have h5 := trig_dbl (81647/8388608) (4999763169679/5000000000000) (49997631697259/50000000000000) (973292719069/100000000000000) (973292719119/100000000000000) (49995263505757/50000000000000) (99990527013391/100000000000000) (24995263505757/25000000000000) (49990527013391/50000000000000) (1946493236047/100000000000000) (973246618083/50000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(81647/8388608) = (81647/4194304) by norm_num] at h5
  have h6 := trig_dbl (81647/4194304) (24995263505757/25000000000000) (49990527013391/50000000000000) (1946493236047/100000000000000) (973246618083/50000000000000) (24990527908889/25000000000000) (12495263955383/12500000000000) (12490527908889/12500000000000) (6245263955383/6250000000000) (3892248907773/100000000000000) (1946124454079/50000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(81647/4194304) = (81647/2097152) by norm_num] at h6
  have h7 := trig_dbl (81647/2097152) (12490527908889/12500000000000) (6245263955383/6250000000000) (3892248907773/100000000000000) (1946124454079/50000000000000) (1996970079267/2000000000000) (1248106299917/1250000000000) (996970079267/1000000000000) (623106299917/625000000000) (7778598977741/100000000000000) (48616243623/625000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(81647/2097152) = (81647/1048576) by norm_num] at h7
  have h8 := trig_dbl (81647/1048576) (996970079267/1000000000000) (623106299917/625000000000) (7778598977741/100000000000000) (48616243623/625000000000) (24848733473841/25000000000000) (49697467007521/50000000000000) (12348733473841/12500000000000) (24697467007521/25000000000000) (15510060878849/100000000000000) (15510060892053/100000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(81647/1048576) = (81647/524288) by norm_num] at h8
  have h9 := trig_dbl (81647/524288) (12348733473841/12500000000000) (24697467007521/25000000000000) (15510060878849/100000000000000) (15510060892053/100000000000000) (19518875956219/20000000000000) (19518876050803/20000000000000) (9518875956219/10000000000000) (9518876050803/10000000000000) (3830592159119/12500000000000) (3064473737329/10000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(81647/524288) = (81647/262144) by norm_num] at h9
  have h10 := trig_dbl (81647/262144) (9518875956219/10000000000000) (9518876050803/10000000000000) (3830592159119/12500000000000) (3064473737329/10000000000000) (22652249867471/25000000000000) (90609001270551/100000000000000) (10152249867471/12500000000000) (40609001270551/50000000000000) (5834069056243/10000000000000) (1823146604161/3125000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(81647/262144) = (81647/131072) by norm_num] at h10
  have h11 := trig_dbl (81647/131072) (10152249867471/12500000000000) (40609001270551/50000000000000) (5834069056243/10000000000000) (1823146604161/3125000000000) (65963633517801/100000000000000) (13192727873533/20000000000000) (15963633517801/50000000000000) (3192727873533/10000000000000) (18953256576979/20000000000000) (2961446510591/3125000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(81647/131072) = (81647/65536) by norm_num] at h11
  have h12 := trig_dbl (81647/65536) (15963633517801/50000000000000) (3192727873533/10000000000000) (18953256576979/20000000000000) (2961446510591/3125000000000) (5096751901813/50000000000000) (2038702254887/20000000000000) (-19903248098187/25000000000000) (-7961297745113/10000000000000) (15128142098187/25000000000000) (30256297025091/50000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(81647/65536) = (81647/32768) by norm_num] at h12
  have h13 := trig_dbl (81647/32768) (-19903248098187/25000000000000) (-7961297745113/10000000000000) (15128142098187/25000000000000) (30256297025091/50000000000000) (63382261786341/100000000000000) (31691142788639/50000000000000) (13382261786341/50000000000000) (6691142788639/25000000000000) (-24087943448913/25000000000000) (-24087928714809/25000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(81647/32768) = (81647/16384) by norm_num] at h13
  have h14 := trig_dbl (81647/16384) (13382261786341/50000000000000) (6691142788639/25000000000000) (-24087943448913/25000000000000) (-24087928714809/25000000000000) (3581698610363/50000000000000) (7163422690873/100000000000000) (-21418301389637/25000000000000) (-42836577309127/50000000000000) (-51576278112429/100000000000000) (-51576154872367/100000000000000) h13.1 h13.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(81647/16384) = (81647/8192) by norm_num] at h14
  have h15 := trig_dbl (81647/8192) (-21418301389637/25000000000000) (-42836577309127/50000000000000) (-51576278112429/100000000000000) (-51576154872367/100000000000000) (2293715444451/3125000000000) (73398981506773/100000000000000) (731215444451/1562500000000) (23398981506773/50000000000000) (44186918909953/50000000000000) (4418705076671/5000000000000) h14.1 h14.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(81647/8192) = (81647/4096) by norm_num] at h15
  exact h15

theorem cs8_0_35 : ((-76339600403/2500000000000) ≤ Real.cos (32295/4096) ∧ Real.cos (32295/4096) ≤ (-763373313513/25000000000000)) ∧ ((99953304280967/100000000000000) ≤ Real.sin (32295/4096) ∧ Real.sin (32295/4096) ≤ (99953425812813/100000000000000)) := by
  have h0 := trig_base (32295/33554432) (19999990736591/20000000000000) (19999990736593/20000000000000) (96246585287/100000000000000) (96246585297/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (32295/33554432) (19999990736591/20000000000000) (19999990736593/20000000000000) (96246585287/100000000000000) (96246585297/100000000000000) (99999907365931/100000000000000) (1562498552593/1562500000000) (49999907365931/50000000000000) (781248552593/781250000000) (24061635177/12500000000000) (192493081437/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(32295/33554432) = (32295/16777216) by norm_num] at h1
  have h2 := trig_dbl (32295/16777216) (49999907365931/50000000000000) (781248552593/781250000000) (24061635177/12500000000000) (192493081437/100000000000000) (99999629464067/100000000000000) (12499953683019/12500000000000) (49999629464067/50000000000000) (6249953683019/6250000000000) (15399417983/4000000000000) (192492724809/50000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(32295/16777216) = (32295/8388608) by norm_num] at h2
  have h3 := trig_dbl (32295/8388608) (49999629464067/50000000000000) (6249953683019/6250000000000) (15399417983/4000000000000) (192492724809/50000000000000) (99998517861759/100000000000000) (999985178621/1000000000000) (49998517861759/50000000000000) (499985178621/500000000000) (96245649139/12500000000000) (1924912983/250000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(32295/8388608) = (32295/4194304) by norm_num] at h3
  have h4 := trig_dbl (32295/4194304) (49998517861759/50000000000000) (499985178621/500000000000) (96245649139/12500000000000) (1924912983/250000000000) (19998814306981/20000000000000) (9999407153627/10000000000000) (9998814306981/10000000000000) (4999407153627/5000000000000) (1539884738429/100000000000000) (1539884738617/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(32295/4194304) = (32295/2097152) by norm_num] at h4
  have h5 := trig_dbl (32295/2097152) (9998814306981/10000000000000) (4999407153627/5000000000000) (1539884738429/100000000000000) (1539884738617/100000000000000) (99976287545487/100000000000000) (24994071887737/25000000000000) (49976287545487/50000000000000) (12494071887737/12500000000000) (3079404310741/100000000000000) (1539702155601/50000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(32295/2097152) = (32295/1048576) by norm_num] at h5
  have h6 := trig_dbl (32295/1048576) (49976287545487/50000000000000) (12494071887737/12500000000000) (3079404310741/100000000000000) (1539702155601/50000000000000) (99905172673167/100000000000000) (49952586347501/50000000000000) (49905172673167/50000000000000) (24952586347501/25000000000000) (12023218383/195312500000) (6155887813691/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(32295/1048576) = (32295/524288) by norm_num] at h6
  have h7 := trig_dbl (32295/524288) (49905172673167/50000000000000) (24952586347501/25000000000000) (12023218383/195312500000) (6155887813691/100000000000000) (12452631297693/12500000000000) (99621050468719/100000000000000) (6202631297693/6250000000000) (49621050468719/50000000000000) (12288425768771/100000000000000) (12288425777333/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(32295/524288) = (32295/262144) by norm_num] at h7
  have h8 := trig_dbl (32295/262144) (6202631297693/6250000000000) (49621050468719/50000000000000) (12288425768771/100000000000000) (12288425777333/100000000000000) (98489945638709/100000000000000) (98489945984767/100000000000000) (48489945638709/50000000000000) (48489945984767/50000000000000) (24390583767281/100000000000000) (12195291913563/50000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(32295/262144) = (32295/131072) by norm_num] at h8
  have h9 := trig_dbl (32295/131072) (48489945638709/50000000000000) (48489945984767/50000000000000) (24390583767281/100000000000000) (12195291913563/50000000000000) (47025496560899/50000000000000) (3762039778569/4000000000000) (22025496560899/25000000000000) (1762039778569/2000000000000) (47307923238873/100000000000000) (47307923692571/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(32295/131072) = (32295/65536) by norm_num] at h9
  have h10 := trig_dbl (32295/65536) (22025496560899/25000000000000) (1762039778569/2000000000000) (47307923238873/100000000000000) (47307923692571/100000000000000) (77619599800667/100000000000000) (2425612641609/3125000000000) (27619599800667/50000000000000) (863112641609/1562500000000) (16671688009617/20000000000000) (83358443387817/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(32295/65536) = (32295/32768) by norm_num] at h10
  have h11 := trig_dbl (32295/32768) (27619599800667/50000000000000) (863112641609/1562500000000) (16671688009617/20000000000000) (83358443387817/100000000000000) (762842293149/2500000000000) (3814212772379/12500000000000) (-487157706851/1250000000000) (-2435787227621/6250000000000) (287790844267/312500000000) (46046544814639/50000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(32295/32768) = (32295/16384) by norm_num] at h11
  have h12 := trig_dbl (32295/16384) (-487157706851/1250000000000) (-2435787227621/6250000000000) (287790844267/312500000000) (46046544814639/50000000000000) (7594316055349/50000000000000) (15188648406037/100000000000000) (-17405683944651/25000000000000) (-34811351593963/50000000000000) (-71782173376997/100000000000000) (-35891059849821/50000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(32295/16384) = (32295/8192) by norm_num] at h12
  have h13 := trig_dbl (32295/8192) (-17405683944651/25000000000000) (-34811351593963/50000000000000) (-71782173376997/100000000000000) (-35891059849821/50000000000000) (2423660399597/5000000000000) (24236626686487/50000000000000) (-76339600403/2500000000000) (-763373313513/25000000000000) (99953304280967/100000000000000) (99953425812813/100000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(32295/8192) = (32295/4096) by norm_num] at h13
  exact h13

theorem cs8_0_36 : ((49879137229621/50000000000000) ≤ Real.cos (51187/4096) ∧ Real.cos (51187/4096) ≤ (49879140712771/50000000000000)) ∧ ((-3474430913919/50000000000000) ≤ Real.sin (51187/4096) ∧ Real.sin (51187/4096) ≤ (-694876095819/10000000000000)) := by
  have h0 := trig_base (51187/67108864) (19999994182189/20000000000000) (99999970910949/100000000000000) (15254913281/20000000000000) (76274566409/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (51187/67108864) (19999994182189/20000000000000) (99999970910949/100000000000000) (15254913281/20000000000000) (76274566409/100000000000000) (49999970910949/50000000000000) (99999941821907/100000000000000) (24999970910949/25000000000000) (49999941821907/50000000000000) (76274544217/50000000000000) (152549088443/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(51187/67108864) = (51187/33554432) by norm_num] at h1
  have h2 := trig_dbl (51187/33554432) (24999970910949/25000000000000) (49999941821907/50000000000000) (76274544217/50000000000000) (152549088443/100000000000000) (99999767287727/100000000000000) (24999941821941/25000000000000) (49999767287727/50000000000000) (12499941821941/12500000000000) (305097821867/100000000000000) (152548910943/50000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(51187/33554432) = (51187/16777216) by norm_num] at h2
  have h3 := trig_dbl (51187/16777216) (49999767287727/50000000000000) (12499941821941/12500000000000) (305097821867/100000000000000) (152548910943/50000000000000) (49999534576537/50000000000000) (99999069153223/100000000000000) (24999534576537/25000000000000) (49999069153223/50000000000000) (610192803733/100000000000000) (610192803773/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(51187/16777216) = (51187/8388608) by norm_num] at h3
  have h4 := trig_dbl (51187/8388608) (24999534576537/25000000000000) (49999069153223/50000000000000) (610192803733/100000000000000) (610192803773/100000000000000) (19999255329391/20000000000000) (781220911309/781250000000) (9999255329391/10000000000000) (390595911309/390625000000) (610181443811/50000000000000) (610181443853/50000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(51187/8388608) = (51187/4194304) by norm_num] at h4
  have h5 := trig_dbl (51187/4194304) (9999255329391/10000000000000) (390595911309/390625000000) (610181443811/50000000000000) (610181443853/50000000000000) (49992553571177/50000000000000) (99985107144743/100000000000000) (24992553571177/25000000000000) (49985107144743/50000000000000) (2440544021569/100000000000000) (2440544021767/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(51187/4194304) = (51187/2097152) by norm_num] at h5
  have h6 := trig_dbl (51187/2097152) (24992553571177/25000000000000) (49985107144743/50000000000000) (2440544021569/100000000000000) (2440544021767/100000000000000) (12492554680163/12500000000000) (49970218725429/50000000000000) (6242554680163/6250000000000) (24970218725429/25000000000000) (97592683523/2000000000000) (243981708839/5000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(51187/2097152) = (51187/1048576) by norm_num] at h6
  have h7 := trig_dbl (51187/1048576) (6242554680163/6250000000000) (24970218725429/25000000000000) (97592683523/2000000000000) (243981708839/5000000000000) (99761891673151/100000000000000) (99761891711323/100000000000000) (49761891673151/50000000000000) (49761891711323/50000000000000) (4873821306209/50000000000000) (9747642615543/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(51187/1048576) = (51187/524288) by norm_num] at h7
  have h8 := trig_dbl (51187/524288) (49761891673151/50000000000000) (49761891711323/50000000000000) (4873821306209/50000000000000) (9747642615543/100000000000000) (3095307328613/3125000000000) (49524917333789/50000000000000) (1532807328613/1562500000000) (24524917333789/25000000000000) (19402445429909/100000000000000) (9701222725507/50000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(51187/524288) = (51187/262144) by norm_num] at h8
  have h9 := trig_dbl (51187/262144) (1532807328613/1562500000000) (24524917333789/25000000000000) (19402445429909/100000000000000) (9701222725507/50000000000000) (24058862660093/25000000000000) (9623545123667/10000000000000) (11558862660093/12500000000000) (4623545123667/5000000000000) (9516867375353/25000000000000) (19033734830379/50000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(51187/262144) = (51187/131072) by norm_num] at h9
  have h10 := trig_dbl (51187/131072) (11558862660093/12500000000000) (4623545123667/5000000000000) (9516867375353/25000000000000) (19033734830379/50000000000000) (85508675836731/100000000000000) (4275433902117/5000000000000) (35508675836731/50000000000000) (1775433902117/2500000000000) (4400166517841/6250000000000) (8800333186017/12500000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(51187/131072) = (51187/65536) by norm_num] at h10
  have h11 := trig_dbl (51187/65536) (35508675836731/50000000000000) (1775433902117/2500000000000) (4400166517841/6250000000000) (8800333186017/12500000000000) (50434642387121/100000000000000) (50434648652583/100000000000000) (434642387121/50000000000000) (434648652583/50000000000000) (49998107683089/50000000000000) (781220494419/781250000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(51187/65536) = (51187/32768) by norm_num] at h11
  have h12 := trig_dbl (51187/32768) (434642387121/50000000000000) (434648652583/50000000000000) (49998107683089/50000000000000) (781220494419/781250000000) (7556560187/100000000000000) (118074657/1562500000000) (-49992443439813/50000000000000) (-781131925343/781250000000) (217312968749/12500000000000) (86926447429/5000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(51187/32768) = (51187/16384) by norm_num] at h12
  have h13 := trig_dbl (51187/16384) (-49992443439813/50000000000000) (-781131925343/781250000000) (217312968749/12500000000000) (86926447429/5000000000000) (99969775172003/100000000000000) (99969776043317/100000000000000) (49969775172003/50000000000000) (49969776043317/50000000000000) (-695306481043/20000000000000) (-695296400101/20000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(51187/16384) = (51187/8192) by norm_num] at h13
  have h14 := trig_dbl (51187/8192) (49969775172003/50000000000000) (49969776043317/50000000000000) (-695306481043/20000000000000) (-695296400101/20000000000000) (99879137229621/100000000000000) (99879140712771/100000000000000) (49879137229621/50000000000000) (49879140712771/50000000000000) (-3474430913919/50000000000000) (-694876095819/10000000000000) h13.1 h13.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(51187/8192) = (51187/4096) by norm_num] at h14
  exact h14

theorem cs8_0_37 : ((-1996270471579/2000000000000) ≤ Real.cos (32295/2048) ∧ Real.cos (32295/2048) ≤ (-12476689061641/12500000000000)) ∧ ((-6104323668369/100000000000000) ≤ Real.sin (32295/2048) ∧ Real.sin (32295/2048) ≤ (-3052067403421/50000000000000)) := by
  have h := trig_dbl (32295/4096) (-76339600403/2500000000000) (-763373313513/25000000000000) (99953304280967/100000000000000) (99953425812813/100000000000000) (3729528421/4000000000000) (23310938359/25000000000000) (-1996270471579/2000000000000) (-12476689061641/12500000000000) (-6104323668369/100000000000000) (-3052067403421/50000000000000) cs8_0_35.1 cs8_0_35.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(32295/4096) = (32295/2048) by norm_num] at h
  exact h

theorem cs8_0_38 : ((42829197282887/50000000000000) ≤ Real.cos (74987/4096) ∧ Real.cos (74987/4096) ≤ (5353654704547/6250000000000)) ∧ ((-5160079471837/10000000000000) ≤ Real.sin (74987/4096) ∧ Real.sin (74987/4096) ≤ (-25800305392591/50000000000000)) := by
  have h0 := trig_base (74987/134217728) (999999843929/1000000000000) (49999992196451/50000000000000) (11173933163/20000000000000) (55869665817/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (74987/134217728) (999999843929/1000000000000) (49999992196451/50000000000000) (11173933163/20000000000000) (55869665817/100000000000000) (49999984392901/50000000000000) (99999968785807/100000000000000) (24999984392901/25000000000000) (49999968785807/50000000000000) (11173931419/10000000000000) (22347862839/20000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(74987/134217728) = (74987/67108864) by norm_num] at h1
  have h2 := trig_dbl (74987/67108864) (24999984392901/25000000000000) (49999968785807/50000000000000) (11173931419/10000000000000) (22347862839/20000000000000) (49999937571623/50000000000000) (99999875143267/100000000000000) (24999937571623/25000000000000) (49999875143267/50000000000000) (44695697773/20000000000000) (55869622219/25000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(74987/67108864) = (74987/33554432) by norm_num] at h2
  have h3 := trig_dbl (74987/33554432) (24999937571623/25000000000000) (49999875143267/50000000000000) (44695697773/20000000000000) (55869622219/25000000000000) (99999500573607/100000000000000) (24999875143423/25000000000000) (49999500573607/50000000000000) (12499875143423/12500000000000) (223477930809/50000000000000) (446955861641/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(74987/33554432) = (74987/16777216) by norm_num] at h3
  have h4 := trig_dbl (74987/16777216) (49999500573607/50000000000000) (12499875143423/12500000000000) (223477930809/50000000000000) (446955861641/100000000000000) (19999600460881/20000000000000) (49999001152373/50000000000000) (9999600460881/10000000000000) (24999001152373/25000000000000) (893902794373/100000000000000) (446951397211/50000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(74987/16777216) = (74987/8388608) by norm_num] at h4
  have h5 := trig_dbl (74987/8388608) (9999600460881/10000000000000) (24999001152373/25000000000000) (893902794373/100000000000000) (446951397211/50000000000000) (99992009377251/100000000000000) (12499001172327/12500000000000) (49992009377251/50000000000000) (6249001172327/6250000000000) (1787734158919/100000000000000) (178773415903/10000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(74987/8388608) = (74987/4194304) by norm_num] at h5
  have h6 := trig_dbl (74987/4194304) (49992009377251/50000000000000) (6249001172327/6250000000000) (1787734158919/100000000000000) (178773415903/10000000000000) (49984020031503/50000000000000) (49984020034233/50000000000000) (24984020031503/25000000000000) (24984020034233/25000000000000) (893724228367/25000000000000) (893724228447/25000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(74987/4194304) = (74987/2097152) by norm_num] at h6
  have h7 := trig_dbl (74987/2097152) (24984020031503/25000000000000) (24984020034233/25000000000000) (893724228367/25000000000000) (893724228447/25000000000000) (49936100554763/50000000000000) (99872201131353/100000000000000) (24936100554763/25000000000000) (49872201131353/50000000000000) (7145223687731/100000000000000) (111644120143/1562500000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(74987/2097152) = (74987/1048576) by norm_num] at h7
  have h8 := trig_dbl (74987/1048576) (24936100554763/25000000000000) (49872201131353/50000000000000) (7145223687731/100000000000000) (111644120143/1562500000000) (2487236443509/2500000000000) (49744728913723/50000000000000) (1237236443509/1250000000000) (24744728913723/25000000000000) (7126960654541/50000000000000) (3563480329539/25000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(74987/1048576) = (74987/524288) by norm_num] at h8
  have h9 := trig_dbl (74987/524288) (1237236443509/1250000000000) (24744728913723/25000000000000) (7126960654541/50000000000000) (3563480329539/25000000000000) (19593651419479/20000000000000) (97968257442183/100000000000000) (9593651419479/10000000000000) (47968257442183/50000000000000) (28216753450409/100000000000000) (1128670140721/4000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(74987/524288) = (74987/262144) by norm_num] at h9
  have h10 := trig_dbl (74987/262144) (9593651419479/10000000000000) (47968257442183/50000000000000) (28216753450409/100000000000000) (1128670140721/4000000000000) (92038147558471/100000000000000) (46019074440791/50000000000000) (42038147558471/50000000000000) (21019074440791/25000000000000) (54140339358521/100000000000000) (5414033987741/10000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(74987/262144) = (74987/131072) by norm_num] at h10
  have h11 := trig_dbl (74987/131072) (42038147558471/50000000000000) (21019074440791/25000000000000) (54140339358521/100000000000000) (5414033987741/10000000000000) (70688234005911/100000000000000) (70688238455603/100000000000000) (20688234005911/50000000000000) (20688238455603/50000000000000) (711237367131/781250000000) (91038386730641/100000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(74987/131072) = (74987/65536) by norm_num] at h11
  have h12 := trig_dbl (74987/65536) (20688234005911/50000000000000) (20688238455603/50000000000000) (711237367131/781250000000) (91038386730641/100000000000000) (17120121051333/100000000000000) (4280032103959/25000000000000) (-32879878948667/50000000000000) (-8219967896041/12500000000000) (15067386966993/20000000000000) (75336954131877/100000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(74987/65536) = (74987/32768) by norm_num] at h12
  have h13 := trig_dbl (74987/32768) (-32879878948667/50000000000000) (-8219967896041/12500000000000) (15067386966993/20000000000000) (75336954131877/100000000000000) (10810859553911/25000000000000) (1081086439679/2500000000000) (-1689140446089/12500000000000) (-168913560321/1250000000000) (-12385349661087/12500000000000) (-99082749716727/100000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(74987/32768) = (74987/16384) by norm_num] at h13
  have h14 := trig_dbl (74987/16384) (-1689140446089/12500000000000) (-168913560321/1250000000000) (-12385349661087/12500000000000) (-99082749716727/100000000000000) (91301730753/5000000000000) (1826045085833/100000000000000) (-2408698269247/2500000000000) (-48173954914167/50000000000000) (1071130881347/4000000000000) (6694590416479/25000000000000) h13.1 h13.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(74987/16384) = (74987/8192) by norm_num] at h14
  have h15 := trig_dbl (74987/8192) (-2408698269247/2500000000000) (-48173954914167/50000000000000) (1071130881347/4000000000000) (6694590416479/25000000000000) (92829197282887/100000000000000) (11603654704547/12500000000000) (42829197282887/50000000000000) (5353654704547/6250000000000) (-5160079471837/10000000000000) (-25800305392591/50000000000000) h14.1 h14.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(74987/8192) = (74987/4096) by norm_num] at h15
  exact h15

theorem cs8_0_39 : ((194967326677/5000000000000) ≤ Real.cos (41741/2048) ∧ Real.cos (41741/2048) ≤ (1949743459827/50000000000000)) ∧ ((49961920757089/50000000000000) ≤ Real.sin (41741/2048) ∧ Real.sin (41741/2048) ≤ (99924040876757/100000000000000)) := by
  have h0 := trig_base (41741/67108864) (4999999032823/5000000000000) (49999990328231/50000000000000) (62198932927/100000000000000) (6219893293/10000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (41741/67108864) (4999999032823/5000000000000) (49999990328231/50000000000000) (62198932927/100000000000000) (6219893293/10000000000000) (99999961312923/100000000000000) (3124998791029/3125000000000) (49999961312923/50000000000000) (1562498791029/1562500000000) (124397841791/100000000000000) (62198920899/50000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(41741/67108864) = (41741/33554432) by norm_num] at h1
  have h2 := trig_dbl (41741/33554432) (49999961312923/50000000000000) (1562498791029/1562500000000) (124397841791/100000000000000) (62198920899/50000000000000) (99999845251751/100000000000000) (24999961312943/25000000000000) (49999845251751/50000000000000) (12499961312943/12500000000000) (124397745539/50000000000000) (248795491093/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(41741/33554432) = (41741/16777216) by norm_num] at h2
  have h3 := trig_dbl (41741/16777216) (49999845251751/50000000000000) (12499961312943/12500000000000) (124397745539/50000000000000) (248795491093/100000000000000) (99999381007961/100000000000000) (49999690504023/50000000000000) (49999381007961/50000000000000) (24999690504023/25000000000000) (497589442129/100000000000000) (6219868027/1250000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(41741/16777216) = (41741/8388608) by norm_num] at h3
  have h4 := trig_dbl (41741/8388608) (49999381007961/50000000000000) (24999690504023/25000000000000) (497589442129/100000000000000) (6219868027/1250000000000) (9999752404717/10000000000000) (99997524047511/100000000000000) (4999752404717/5000000000000) (49997524047511/50000000000000) (995166564101/100000000000000) (497583282083/50000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(41741/8388608) = (41741/4194304) by norm_num] at h4
  have h5 := trig_dbl (41741/4194304) (4999752404717/5000000000000) (49997524047511/50000000000000) (995166564101/100000000000000) (497583282083/50000000000000) (99990096433893/100000000000000) (49995048217629/50000000000000) (49990096433893/50000000000000) (24995048217629/25000000000000) (1990234568783/100000000000000) (1990234568927/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(41741/4194304) = (41741/2097152) by norm_num] at h5
  have h6 := trig_dbl (41741/2097152) (49990096433893/50000000000000) (24995048217629/25000000000000) (1990234568783/100000000000000) (1990234568927/100000000000000) (24990097414699/25000000000000) (195235136063/195312500000) (12490097414699/12500000000000) (97578886063/97656250000) (3979680720781/100000000000000) (1989840360589/50000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(41741/2097152) = (41741/1048576) by norm_num] at h6
  have h7 := trig_dbl (41741/1048576) (12490097414699/12500000000000) (97578886063/97656250000) (3979680720781/100000000000000) (1989840360589/50000000000000) (99841621394349/100000000000000) (24960405354043/25000000000000) (49841621394349/50000000000000) (12460405354043/12500000000000) (994131997639/12500000000000) (994131997847/12500000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(41741/1048576) = (41741/524288) by norm_num] at h7
  have h8 := trig_dbl (41741/524288) (49841621394349/50000000000000) (12460405354043/12500000000000) (994131997639/12500000000000) (994131997847/12500000000000) (19873497785741/20000000000000) (99367489015721/100000000000000) (9873497785741/10000000000000) (49367489015721/50000000000000) (3171145641109/20000000000000) (7927864107903/50000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(41741/524288) = (41741/262144) by norm_num] at h8
  have h9 := trig_dbl (41741/262144) (9873497785741/10000000000000) (49367489015721/50000000000000) (3171145641109/20000000000000) (7927864107903/50000000000000) (12185744815629/12500000000000) (48742979434347/50000000000000) (5935744815629/6250000000000) (23742979434347/25000000000000) (31310299465751/100000000000000) (31310299541203/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(41741/262144) = (41741/131072) by norm_num] at h9
  have h10 := trig_dbl (41741/131072) (5935744815629/6250000000000) (23742979434347/25000000000000) (31310299465751/100000000000000) (31310299541203/100000000000000) (45098325140821/50000000000000) (22549162896793/25000000000000) (20098325140821/25000000000000) (10049162896793/12500000000000) (59471983273479/100000000000000) (59471983847203/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(41741/131072) = (41741/65536) by norm_num] at h10
  have h11 := trig_dbl (41741/65536) (20098325140821/25000000000000) (10049162896793/12500000000000) (59471983273479/100000000000000) (59471983847203/100000000000000) (12926165550917/20000000000000) (3231541597641/5000000000000) (2926165550917/10000000000000) (731541597641/2500000000000) (95622980527987/100000000000000) (47811492278079/50000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(41741/65536) = (41741/32768) by norm_num] at h11
  have h12 := trig_dbl (41741/32768) (2926165550917/10000000000000) (731541597641/2500000000000) (95622980527987/100000000000000) (47811492278079/50000000000000) (8562444831373/100000000000000) (8562449745267/100000000000000) (-41437555168627/50000000000000) (-41437550254733/50000000000000) (279808671497/500000000000) (5596175271473/10000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(41741/32768) = (41741/16384) by norm_num] at h12
  have h13 := trig_dbl (41741/16384) (-41437555168627/50000000000000) (-41437550254733/50000000000000) (279808671497/500000000000) (5596175271473/10000000000000) (3434141142227/5000000000000) (68682839134121/100000000000000) (934141142227/2500000000000) (18682839134121/50000000000000) (-23189182154497/25000000000000) (-11594585886867/12500000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(41741/16384) = (41741/8192) by norm_num] at h13
  have h14 := trig_dbl (41741/8192) (934141142227/2500000000000) (18682839134121/50000000000000) (-23189182154497/25000000000000) (-11594585886867/12500000000000) (6980957388809/50000000000000) (6980969562229/50000000000000) (-18019042611191/25000000000000) (-18019030437771/25000000000000) (-4332397598443/6250000000000) (-17329567526411/25000000000000) h13.1 h13.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(41741/8192) = (41741/4096) by norm_num] at h14
  have h15 := trig_dbl (41741/4096) (-18019042611191/25000000000000) (-18019030437771/25000000000000) (-4332397598443/6250000000000) (-17329567526411/25000000000000) (5194967326677/10000000000000) (51949743459827/100000000000000) (194967326677/5000000000000) (1949743459827/50000000000000) (49961920757089/50000000000000) (99924040876757/100000000000000) h14.1 h14.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(41741/4096) = (41741/2048) by norm_num] at h15
  exact h15

theorem cs8_0_40 : ((-2530884629479/12500000000000) ≤ Real.cos (33005/4096) ∧ Real.cos (33005/4096) ≤ (-5061747510513/25000000000000)) ∧ ((12241097201799/12500000000000) ≤ Real.sin (33005/4096) ∧ Real.sin (33005/4096) ≤ (97928897920881/100000000000000)) := by
  have h0 := trig_base (33005/67108864) (49999993953003/50000000000000) (12499998488251/12500000000000) (49181280537/100000000000000) (24590640269/50000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (33005/67108864) (49999993953003/50000000000000) (12499998488251/12500000000000) (49181280537/100000000000000) (24590640269/50000000000000) (99999975812013/100000000000000) (49999987906009/50000000000000) (49999975812013/50000000000000) (24999987906009/25000000000000) (49181274589/50000000000000) (98362549181/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(33005/67108864) = (33005/33554432) by norm_num] at h1
  have h2 := trig_dbl (33005/33554432) (49999975812013/50000000000000) (24999987906009/25000000000000) (49181274589/50000000000000) (98362549181/100000000000000) (3999996129923/4000000000000) (3124996976503/3125000000000) (1999996129923/2000000000000) (1562496976503/1562500000000) (49181250797/25000000000000) (39345000639/20000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(33005/33554432) = (33005/16777216) by norm_num] at h2
  have h3 := trig_dbl (33005/16777216) (1999996129923/2000000000000) (1562496976503/1562500000000) (49181250797/25000000000000) (39345000639/20000000000000) (49999806496337/50000000000000) (99999612992759/100000000000000) (24999806496337/25000000000000) (49999612992759/50000000000000) (78689849007/20000000000000) (7868984901/2000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(33005/16777216) = (33005/8388608) by norm_num] at h3
  have h4 := trig_dbl (33005/8388608) (24999806496337/25000000000000) (49999612992759/50000000000000) (78689849007/20000000000000) (7868984901/2000000000000) (49999225988343/50000000000000) (99998451977027/100000000000000) (24999225988343/25000000000000) (49998451977027/50000000000000) (614759687/78125000000) (24590387481/3125000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(33005/8388608) = (33005/4194304) by norm_num] at h4
  have h5 := trig_dbl (33005/4194304) (24999225988343/25000000000000) (49998451977027/50000000000000) (614759687/78125000000) (24590387481/3125000000000) (99993808002599/100000000000000) (24998452000991/25000000000000) (49993808002599/50000000000000) (12498452000991/12500000000000) (196717009201/12500000000000) (393434018421/25000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(33005/4194304) = (33005/2097152) by norm_num] at h5
  have h6 := trig_dbl (33005/2097152) (49993808002599/50000000000000) (12498452000991/12500000000000) (196717009201/12500000000000) (393434018421/25000000000000) (99975233544029/100000000000000) (99975233549489/100000000000000) (49975233544029/50000000000000) (49975233549489/50000000000000) (786770591107/25000000000000) (3147082364667/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(33005/2097152) = (33005/1048576) by norm_num] at h6
  have h7 := trig_dbl (33005/1048576) (49975233544029/50000000000000) (49975233549489/50000000000000) (786770591107/25000000000000) (3147082364667/100000000000000) (99900958711209/100000000000000) (99900958733039/100000000000000) (49900958711209/50000000000000) (49900958733039/50000000000000) (6291047045783/100000000000000) (6291047046949/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(33005/1048576) = (33005/524288) by norm_num] at h7
  have h8 := trig_dbl (33005/524288) (49900958711209/50000000000000) (49900958733039/50000000000000) (6291047045783/100000000000000) (6291047046949/100000000000000) (99604227211911/100000000000000) (99604227299059/100000000000000) (49604227211911/50000000000000) (49604227299059/50000000000000) (502286846211/4000000000000) (12557171163097/100000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(33005/524288) = (33005/262144) by norm_num] at h8
  have h9 := trig_dbl (33005/262144) (49604227211911/50000000000000) (49604227299059/50000000000000) (502286846211/4000000000000) (12557171163097/100000000000000) (19684634858327/20000000000000) (98423174637469/100000000000000) (9684634858327/10000000000000) (48423174637469/50000000000000) (6228887711251/25000000000000) (24915550904299/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(33005/262144) = (33005/131072) by norm_num] at h9
  have h10 := trig_dbl (33005/131072) (9684634858327/10000000000000) (48423174637469/50000000000000) (6228887711251/25000000000000) (24915550904299/100000000000000) (46896076169561/50000000000000) (93792153678833/100000000000000) (21896076169561/25000000000000) (43792153678833/50000000000000) (12064900611397/25000000000000) (9651920581021/20000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(33005/131072) = (33005/65536) by norm_num] at h10
  have h11 := trig_dbl (33005/65536) (21896076169561/25000000000000) (43792153678833/50000000000000) (12064900611397/25000000000000) (9651920581021/20000000000000) (38355052129857/50000000000000) (38355054476611/50000000000000) (13355052129857/25000000000000) (13355054476611/25000000000000) (42267837242453/50000000000000) (84535677875993/100000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(33005/65536) = (33005/32768) by norm_num] at h11
  have h12 := trig_dbl (33005/32768) (13355052129857/25000000000000) (13355054476611/25000000000000) (42267837242453/50000000000000) (84535677875993/100000000000000) (28537186782591/100000000000000) (713429920293/2500000000000) (-21462813217409/50000000000000) (-536570079707/1250000000000) (90318267166283/100000000000000) (90318286660091/100000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(33005/32768) = (33005/16384) by norm_num] at h12
  have h13 := trig_dbl (33005/16384) (-21462813217409/50000000000000) (-536570079707/1250000000000) (90318267166283/100000000000000) (90318286660091/100000000000000) (18426076827953/100000000000000) (2303261756027/12500000000000) (-31573923172047/50000000000000) (-3946738243973/6250000000000) (-38769690334039/50000000000000) (-4846207981241/6250000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(33005/16384) = (33005/8192) by norm_num] at h13
  have h14 := trig_dbl (33005/8192) (-31573923172047/50000000000000) (-3946738243973/6250000000000) (-38769690334039/50000000000000) (-4846207981241/6250000000000) (9969115370521/25000000000000) (19938252489487/50000000000000) (-2530884629479/12500000000000) (-5061747510513/25000000000000) (12241097201799/12500000000000) (97928897920881/100000000000000) h13.1 h13.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(33005/8192) = (33005/4096) by norm_num] at h14
  exact h14

theorem cs8_0_41 : ((9790376378937/10000000000000) ≤ Real.cos (6539/512) ∧ Real.cos (6539/512) ≤ (9790378805203/10000000000000)) ∧ ((50919554211/250000000000) ≤ Real.sin (6539/512) ∧ Real.sin (6539/512) ≤ (20367943485667/100000000000000)) := by
  have h0 := trig_base (6539/8388608) (99999969618241/100000000000000) (49999984809123/50000000000000) (77950946541/100000000000000) (15590189309/20000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (6539/8388608) (99999969618241/100000000000000) (49999984809123/50000000000000) (77950946541/100000000000000) (15590189309/20000000000000) (99999939236491/100000000000000) (49999969618251/50000000000000) (49999939236491/50000000000000) (24999969618251/25000000000000) (38975461429/25000000000000) (6236073829/4000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6539/8388608) = (6539/4194304) by norm_num] at h1
  have h2 := trig_dbl (6539/4194304) (49999939236491/50000000000000) (24999969618251/25000000000000) (38975461429/25000000000000) (6236073829/4000000000000) (99999756946111/100000000000000) (24999939236539/25000000000000) (49999756946111/50000000000000) (12499939236539/12500000000000) (155901656253/50000000000000) (12472132501/4000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6539/4194304) = (6539/2097152) by norm_num] at h2
  have h3 := trig_dbl (6539/2097152) (49999756946111/50000000000000) (12499939236539/12500000000000) (155901656253/50000000000000) (12472132501/4000000000000) (99999027786807/100000000000000) (24999756946747/25000000000000) (49999027786807/50000000000000) (12499756946747/12500000000000) (623603593611/100000000000000) (623603593651/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6539/2097152) = (6539/1048576) by norm_num] at h3
  have h4 := trig_dbl (6539/1048576) (49999027786807/50000000000000) (12499756946747/12500000000000) (623603593611/100000000000000) (623603593651/100000000000000) (19999222237007/20000000000000) (624975694911/625000000000) (9999222237007/10000000000000) (312475694911/312500000000) (311795734049/25000000000000) (1247182936281/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6539/1048576) = (6539/524288) by norm_num] at h4
  have h5 := trig_dbl (6539/524288) (9999222237007/10000000000000) (312475694911/312500000000) (311795734049/25000000000000) (1247182936281/100000000000000) (19996889069011/20000000000000) (24996111336989/25000000000000) (9996889069011/10000000000000) (12496111336989/12500000000000) (498834373969/20000000000000) (623542967513/25000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6539/524288) = (6539/262144) by norm_num] at h5
  have h6 := trig_dbl (6539/262144) (9996889069011/10000000000000) (12496111336989/12500000000000) (498834373969/20000000000000) (623542967513/25000000000000) (99937791058111/100000000000000) (99937791069713/100000000000000) (49937791058111/50000000000000) (49937791069713/50000000000000) (4986791900377/100000000000000) (4986791901081/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6539/262144) = (6539/131072) by norm_num] at h6
  have h7 := trig_dbl (6539/131072) (49937791058111/50000000000000) (49937791069713/50000000000000) (4986791900377/100000000000000) (4986791901081/100000000000000) (49875659515271/50000000000000) (99751319076893/100000000000000) (24875659515271/25000000000000) (49751319076893/50000000000000) (2490293719713/25000000000000) (9961174882573/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6539/131072) = (6539/65536) by norm_num] at h7
  have h8 := trig_dbl (6539/65536) (24875659515271/25000000000000) (49751319076893/50000000000000) (2490293719713/25000000000000) (9961174882573/100000000000000) (1980154996223/2000000000000) (99007749995633/100000000000000) (980154996223/1000000000000) (49007749995633/50000000000000) (19823263572671/100000000000000) (3964652719709/20000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6539/65536) = (6539/32768) by norm_num] at h8
  have h9 := trig_dbl (6539/32768) (980154996223/1000000000000) (49007749995633/50000000000000) (19823263572671/100000000000000) (3964652719709/20000000000000) (9607038166209/10000000000000) (96070382385379/100000000000000) (4607038166209/5000000000000) (46070382385379/50000000000000) (38859741664397/100000000000000) (19429870930701/50000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6539/32768) = (6539/16384) by norm_num] at h9
  have h10 := trig_dbl (6539/16384) (4607038166209/5000000000000) (46070382385379/50000000000000) (38859741664397/100000000000000) (19429870930701/50000000000000) (679193621277/800000000000) (42449602662701/50000000000000) (279193621277/400000000000) (17449602662701/25000000000000) (71611325190759/100000000000000) (71611326678077/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6539/16384) = (6539/8192) by norm_num] at h10
  have h11 := trig_dbl (6539/8192) (279193621277/400000000000) (17449602662701/25000000000000) (71611325190759/100000000000000) (71611326678077/100000000000000) (48718173851103/100000000000000) (48718181293783/100000000000000) (-1281826148897/50000000000000) (-1281818706217/50000000000000) (12495890752783/12500000000000) (49983567867253/50000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6539/8192) = (6539/4096) by norm_num] at h11
  have h12 := trig_dbl (6539/4096) (-1281826148897/50000000000000) (-1281818706217/50000000000000) (12495890752783/12500000000000) (49983567867253/50000000000000) (4107647989/6250000000000) (410769569/625000000000) (-3120892352011/3125000000000) (-312089230431/312500000000) (-2562809772297/50000000000000) (-5125589285683/100000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6539/4096) = (6539/2048) by norm_num] at h12
  have h13 := trig_dbl (6539/2048) (-3120892352011/3125000000000) (-312089230431/312500000000) (-2562809772297/50000000000000) (-5125589285683/100000000000000) (49868640128519/50000000000000) (9973728330589/10000000000000) (24868640128519/25000000000000) (4973728330589/5000000000000) (5118851890157/50000000000000) (10237764375067/100000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6539/2048) = (6539/1024) by norm_num] at h13
  have h14 := trig_dbl (6539/1024) (24868640128519/25000000000000) (4973728330589/5000000000000) (5118851890157/50000000000000) (10237764375067/100000000000000) (19790376378937/20000000000000) (19790378805203/20000000000000) (9790376378937/10000000000000) (9790378805203/10000000000000) (50919554211/250000000000) (20367943485667/100000000000000) h13.1 h13.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6539/1024) = (6539/512) by norm_num] at h14
  exact h14

theorem cs8_0_42 : ((-45900593942371/50000000000000) ≤ Real.cos (33005/2048) ∧ Real.cos (33005/2048) ≤ (-918011174301/1000000000000)) ∧ ((-7931095760953/20000000000000) ≤ Real.sin (33005/2048) ∧ Real.sin (33005/2048) ≤ (-19827629851889/50000000000000)) := by
  have h := trig_dbl (33005/4096) (-2530884629479/12500000000000) (-5061747510513/25000000000000) (12241097201799/12500000000000) (97928897920881/100000000000000) (4099406057629/100000000000000) (81988825699/2000000000000) (-45900593942371/50000000000000) (-918011174301/1000000000000) (-7931095760953/20000000000000) (-19827629851889/50000000000000) cs8_0_40.1 cs8_0_40.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(33005/4096) = (33005/2048) by norm_num] at h
  exact h

theorem cs8_0_43 : ((49511916485893/50000000000000) ≤ Real.cos (76635/4096) ∧ Real.cos (76635/4096) ≤ (49511931152259/50000000000000)) ∧ ((-1742307438139/12500000000000) ≤ Real.sin (76635/4096) ∧ Real.sin (76635/4096) ≤ (-6969119948163/50000000000000)) := by
  have h0 := trig_base (76635/134217728) (49999991849681/50000000000000) (19999996739873/20000000000000) (57097521301/100000000000000) (57097521303/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (76635/134217728) (49999991849681/50000000000000) (19999996739873/20000000000000) (57097521301/100000000000000) (57097521303/100000000000000) (49999983699363/50000000000000) (99999967398733/100000000000000) (24999983699363/25000000000000) (49999967398733/50000000000000) (114195023987/100000000000000) (14274377999/12500000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(76635/134217728) = (76635/67108864) by norm_num] at h1
  have h2 := trig_dbl (76635/67108864) (24999983699363/25000000000000) (49999967398733/50000000000000) (114195023987/100000000000000) (14274377999/12500000000000) (49999934797473/50000000000000) (3999994783799/4000000000000) (24999934797473/25000000000000) (1999994783799/2000000000000) (228389899057/100000000000000) (57097474767/25000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(76635/67108864) = (76635/33554432) by norm_num] at h2
  have h3 := trig_dbl (76635/33554432) (24999934797473/25000000000000) (1999994783799/2000000000000) (228389899057/100000000000000) (57097474767/25000000000000) (6249967398779/6250000000000) (99999478380581/100000000000000) (3124967398779/3125000000000) (49999478380581/50000000000000) (228389303393/50000000000000) (456778606809/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(76635/33554432) = (76635/16777216) by norm_num] at h3
  have h4 := trig_dbl (76635/16777216) (3124967398779/3125000000000) (49999478380581/50000000000000) (228389303393/50000000000000) (456778606809/100000000000000) (99997913532739/100000000000000) (12499739191651/12500000000000) (49997913532739/50000000000000) (6249739191651/6250000000000) (456773841493/50000000000000) (182709536607/20000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(76635/16777216) = (76635/8388608) by norm_num] at h4
  have h5 := trig_dbl (76635/8388608) (49997913532739/50000000000000) (6249739191651/6250000000000) (456773841493/50000000000000) (182709536607/20000000000000) (99991654305089/100000000000000) (49995827153483/50000000000000) (49991654305089/50000000000000) (24995827153483/25000000000000) (913509561239/50000000000000) (913509561297/50000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(76635/8388608) = (76635/4194304) by norm_num] at h5
  have h6 := trig_dbl (76635/4194304) (49991654305089/50000000000000) (24995827153483/25000000000000) (913509561239/50000000000000) (913509561297/50000000000000) (4998331000319/5000000000000) (1561978437717/1562500000000) (2498331000319/2500000000000) (780728437717/781250000000) (913357083797/25000000000000) (1826714167779/50000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(76635/4194304) = (76635/2097152) by norm_num] at h6
  have h7 := trig_dbl (76635/2097152) (2498331000319/2500000000000) (780728437717/781250000000) (913357083797/25000000000000) (1826714167779/50000000000000) (49933262297239/50000000000000) (99866524624491/100000000000000) (24933262297239/25000000000000) (49866524624491/50000000000000) (1460395722759/20000000000000) (456373663477/6250000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(76635/2097152) = (76635/1048576) by norm_num] at h7
  have h8 := trig_dbl (76635/1048576) (24933262297239/25000000000000) (49866524624491/50000000000000) (1460395722759/20000000000000) (456373663477/6250000000000) (99466811005267/100000000000000) (99466811124999/100000000000000) (49466811005267/50000000000000) (49466811124999/50000000000000) (7282485922663/50000000000000) (14564971857757/100000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(76635/1048576) = (76635/524288) by norm_num] at h8
  have h9 := trig_dbl (76635/524288) (49466811005267/50000000000000) (49466811124999/50000000000000) (7282485922663/50000000000000) (14564971857757/100000000000000) (6117413477577/6250000000000) (97878616115053/100000000000000) (2992413477577/3125000000000) (47878616115053/50000000000000) (28819308382791/100000000000000) (3602413559643/12500000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(76635/524288) = (76635/262144) by norm_num] at h9
  have h10 := trig_dbl (76635/262144) (2992413477577/3125000000000) (47878616115053/50000000000000) (28819308382791/100000000000000) (3602413559643/12500000000000) (91694473428833/100000000000000) (18338895048741/20000000000000) (41694473428833/50000000000000) (8338895048741/10000000000000) (55193143564231/100000000000000) (55193144291139/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(76635/262144) = (76635/131072) by norm_num] at h10
  have h11 := trig_dbl (76635/131072) (41694473428833/50000000000000) (8338895048741/10000000000000) (55193143564231/100000000000000) (55193144291139/100000000000000) (34768582290153/50000000000000) (34768585316959/50000000000000) (9768582290153/25000000000000) (9768585316959/25000000000000) (92049962311703/100000000000000) (46024983765383/50000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(76635/131072) = (76635/65536) by norm_num] at h11
  have h12 := trig_dbl (76635/65536) (9768582290153/25000000000000) (9768585316959/25000000000000) (92049962311703/100000000000000) (46024983765383/50000000000000) (7634015996759/50000000000000) (7634020727577/50000000000000) (-17365984003241/25000000000000) (-17365979272423/25000000000000) (17983952632947/25000000000000) (2247994903119/3125000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(76635/65536) = (76635/32768) by norm_num] at h12
  have h13 := trig_dbl (76635/32768) (-17365984003241/25000000000000) (-17365979272423/25000000000000) (17983952632947/25000000000000) (2247994903119/3125000000000) (12063089443609/25000000000000) (12063096016033/25000000000000) (-436910556391/12500000000000) (-436903983967/12500000000000) (-49969463714473/50000000000000) (-49969431785599/50000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(76635/32768) = (76635/16384) by norm_num] at h13
  have h14 := trig_dbl (76635/16384) (-436910556391/12500000000000) (-436903983967/12500000000000) (-49969463714473/50000000000000) (-49969431785599/50000000000000) (122166458371/100000000000000) (122170133943/100000000000000) (-49877833541629/50000000000000) (-49877829866057/50000000000000) (3493095011791/50000000000000) (6986299582097/100000000000000) h13.1 h13.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(76635/16384) = (76635/8192) by norm_num] at h14
  have h15 := trig_dbl (76635/8192) (-49877833541629/50000000000000) (-49877829866057/50000000000000) (3493095011791/50000000000000) (6986299582097/100000000000000) (99511916485893/100000000000000) (99511931152259/100000000000000) (49511916485893/50000000000000) (49511931152259/50000000000000) (-1742307438139/12500000000000) (-6969119948163/50000000000000) h14.1 h14.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(76635/8192) = (76635/4096) by norm_num] at h15
  exact h15

theorem cs8_0_44 : ((-9936576900193/25000000000000) ≤ Real.cos (21329/1024) ∧ Real.cos (21329/1024) ≤ (-2484133383197/6250000000000)) ∧ ((91761718325127/100000000000000) ≤ Real.sin (21329/1024) ∧ Real.sin (21329/1024) ≤ (22940497096319/25000000000000)) := by
  have h0 := trig_base (21329/33554432) (19999995959443/20000000000000) (49999989898609/50000000000000) (63565369139/100000000000000) (63565369141/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (21329/33554432) (19999995959443/20000000000000) (49999989898609/50000000000000) (63565369139/100000000000000) (63565369141/100000000000000) (49999979797217/50000000000000) (99999959594441/100000000000000) (24999979797217/25000000000000) (49999959594441/50000000000000) (63565356297/50000000000000) (127130712599/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(21329/33554432) = (21329/16777216) by norm_num] at h1
  have h2 := trig_dbl (21329/16777216) (24999979797217/25000000000000) (49999959594441/50000000000000) (63565356297/50000000000000) (127130712599/100000000000000) (99999838377801/100000000000000) (9999983837783/10000000000000) (49999838377801/50000000000000) (4999983837783/5000000000000) (63565304929/25000000000000) (254261219727/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(21329/16777216) = (21329/8388608) by norm_num] at h2
  have h3 := trig_dbl (21329/8388608) (49999838377801/50000000000000) (4999983837783/5000000000000) (63565304929/25000000000000) (254261219727/100000000000000) (12499919189031/12500000000000) (19999870702473/20000000000000) (6249919189031/6250000000000) (9999870702473/10000000000000) (508520795661/100000000000000) (127130198921/25000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(21329/8388608) = (21329/4194304) by norm_num] at h3
  have h4 := trig_dbl (21329/4194304) (6249919189031/6250000000000) (9999870702473/10000000000000) (508520795661/100000000000000) (127130198921/25000000000000) (99997414065709/100000000000000) (49998707033089/50000000000000) (49997414065709/50000000000000) (24998707033089/25000000000000) (1017028441223/100000000000000) (127128555159/12500000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(21329/4194304) = (21329/2097152) by norm_num] at h4
  have h5 := trig_dbl (21329/2097152) (49997414065709/50000000000000) (24998707033089/25000000000000) (1017028441223/100000000000000) (127128555159/12500000000000) (49994828265159/50000000000000) (19997931306439/20000000000000) (24994828265159/25000000000000) (9997931306439/10000000000000) (2033951683697/100000000000000) (406790336763/20000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(21329/2097152) = (21329/1048576) by norm_num] at h5
  have h6 := trig_dbl (21329/1048576) (24994828265159/25000000000000) (9997931306439/10000000000000) (2033951683697/100000000000000) (406790336763/20000000000000) (49979315200383/50000000000000) (49979315204137/50000000000000) (24979315200383/25000000000000) (24979315204137/25000000000000) (4067061842691/100000000000000) (101676546077/2500000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(21329/1048576) = (21329/524288) by norm_num] at h6
  have h7 := trig_dbl (21329/524288) (24979315200383/25000000000000) (24979315204137/25000000000000) (4067061842691/100000000000000) (101676546077/2500000000000) (99834590060813/100000000000000) (99834590090821/100000000000000) (49834590060813/50000000000000) (49834590090821/50000000000000) (4063696788321/50000000000000) (4063696789321/50000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(21329/524288) = (21329/262144) by norm_num] at h7
  have h8 := trig_dbl (21329/262144) (49834590060813/50000000000000) (49834590090821/50000000000000) (4063696788321/50000000000000) (4063696789321/50000000000000) (99339454661171/100000000000000) (99339454780807/100000000000000) (49339454661171/50000000000000) (49339454780807/50000000000000) (16201013086193/100000000000000) (506281659373/3125000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(21329/262144) = (21329/131072) by norm_num] at h8
  have h9 := trig_dbl (21329/131072) (49339454661171/50000000000000) (49339454780807/50000000000000) (16201013086193/100000000000000) (506281659373/3125000000000) (97375271450469/100000000000000) (24343817980673/25000000000000) (47375271450469/50000000000000) (11843817980673/12500000000000) (127895864101/400000000000) (31973966129903/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(21329/131072) = (21329/65536) by norm_num] at h9
  have h10 := trig_dbl (21329/65536) (47375271450469/50000000000000) (11843817980673/12500000000000) (127895864101/400000000000) (31973966129903/100000000000000) (2805520431257/3125000000000) (89776655589961/100000000000000) (1243020431257/1562500000000) (39776655589961/50000000000000) (60591012791771/100000000000000) (15147753398511/25000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(21329/65536) = (21329/32768) by norm_num] at h10
  have h11 := trig_dbl (21329/32768) (1243020431257/1562500000000) (39776655589961/50000000000000) (60591012791771/100000000000000) (15147753398511/25000000000000) (31643643750857/50000000000000) (1977727912403/3125000000000) (6643643750857/25000000000000) (415227912403/1562500000000) (3012634674029/3125000000000) (48202157591539/50000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(21329/32768) = (21329/16384) by norm_num] at h11
  have h12 := trig_dbl (21329/16384) (6643643750857/25000000000000) (415227912403/1562500000000) (3012634674029/3125000000000) (48202157591539/50000000000000) (441380022883/6250000000000) (1765521605003/25000000000000) (-2683619977117/3125000000000) (-10734478394997/12500000000000) (51238071105863/100000000000000) (25619048025671/50000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(21329/16384) = (21329/8192) by norm_num] at h12
  have h13 := trig_dbl (21329/8192) (-2683619977117/3125000000000) (-10734478394997/12500000000000) (51238071105863/100000000000000) (25619048025671/50000000000000) (737465769041/1000000000000) (14749319539879/20000000000000) (237465769041/500000000000) (4749319539879/10000000000000) (-44001145008903/50000000000000) (-88002234765953/100000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(21329/8192) = (21329/4096) by norm_num] at h13
  have h14 := trig_dbl (21329/4096) (237465769041/500000000000) (4749319539879/10000000000000) (-44001145008903/50000000000000) (-88002234765953/100000000000000) (22555996586493/100000000000000) (22556036091877/100000000000000) (-27444003413507/50000000000000) (-27443963908123/50000000000000) (-83590199107133/100000000000000) (-41795036712047/50000000000000) h13.1 h13.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(21329/4096) = (21329/2048) by norm_num] at h14
  have h15 := trig_dbl (21329/2048) (-27444003413507/50000000000000) (-27443963908123/50000000000000) (-83590199107133/100000000000000) (-41795036712047/50000000000000) (15063423099807/50000000000000) (3765866616803/12500000000000) (-9936576900193/25000000000000) (-2484133383197/6250000000000) (91761718325127/100000000000000) (22940497096319/25000000000000) h14.1 h14.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(21329/2048) = (21329/1024) by norm_num] at h15
  exact h15

theorem cs8_0_45 : ((-16380028629791/50000000000000) ≤ Real.cos (33537/4096) ∧ Real.cos (33537/4096) ≤ (-2047500351497/6250000000000)) ∧ ((94481601897659/100000000000000) ≤ Real.sin (33537/4096) ∧ Real.sin (33537/4096) ≤ (2952552380503/3125000000000)) := by
  have h0 := trig_base (33537/67108864) (12499998439123/12500000000000) (19999997502597/20000000000000) (9994804443/20000000000000) (49974022217/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (33537/67108864) (12499998439123/12500000000000) (19999997502597/20000000000000) (9994804443/20000000000000) (49974022217/100000000000000) (99999975025969/100000000000000) (24999993756493/25000000000000) (49999975025969/50000000000000) (12499993756493/12500000000000) (99948031949/100000000000000) (49974015977/50000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(33537/67108864) = (33537/33554432) by norm_num] at h1
  have h2 := trig_dbl (33537/33554432) (49999975025969/50000000000000) (12499993756493/12500000000000) (99948031949/100000000000000) (49974015977/50000000000000) (999999001039/1000000000000) (99999900103913/100000000000000) (499999001039/500000000000) (49999900103913/50000000000000) (199895964053/100000000000000) (6246748877/3125000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(33537/33554432) = (33537/16777216) by norm_num] at h2
  have h3 := trig_dbl (33537/16777216) (499999001039/500000000000) (49999900103913/50000000000000) (199895964053/100000000000000) (6246748877/3125000000000) (99999600415999/100000000000000) (24999900104013/25000000000000) (49999600415999/50000000000000) (12499900104013/12500000000000) (49973891169/12500000000000) (12493472793/3125000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(33537/16777216) = (33537/8388608) by norm_num] at h3
  have h4 := trig_dbl (33537/8388608) (49999600415999/50000000000000) (12499900104013/12500000000000) (49973891169/12500000000000) (12493472793/3125000000000) (49999200835191/50000000000000) (19999680334119/20000000000000) (24999200835191/25000000000000) (9999680334119/10000000000000) (399787934349/50000000000000) (199893967187/25000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(33537/8388608) = (33537/4194304) by norm_num] at h4
  have h5 := trig_dbl (33537/4194304) (24999200835191/25000000000000) (9999680334119/10000000000000) (399787934349/50000000000000) (199893967187/25000000000000) (49996803391857/50000000000000) (99993606784567/100000000000000) (24996803391857/25000000000000) (49993606784567/50000000000000) (399775154491/25000000000000) (199887577259/12500000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(33537/4194304) = (33537/2097152) by norm_num] at h5
  have h6 := trig_dbl (33537/2097152) (24996803391857/25000000000000) (49993606784567/50000000000000) (399775154491/25000000000000) (199887577259/12500000000000) (12496803596223/12500000000000) (99974428773197/100000000000000) (6246803596223/6250000000000) (49974428773197/50000000000000) (3197792300083/100000000000000) (1598896150177/50000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(33537/2097152) = (33537/1048576) by norm_num] at h6
  have h7 := trig_dbl (33537/1048576) (6246803596223/6250000000000) (49974428773197/50000000000000) (3197792300083/100000000000000) (1598896150177/50000000000000) (12487217654331/12500000000000) (49948870624147/50000000000000) (6237217654331/6250000000000) (24948870624147/25000000000000) (3196156870421/50000000000000) (6392313741821/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(33537/1048576) = (33537/524288) by norm_num] at h7
  have h8 := trig_dbl (33537/524288) (6237217654331/6250000000000) (24948870624147/25000000000000) (3196156870421/50000000000000) (6392313741821/100000000000000) (19918276642559/20000000000000) (99591383267269/100000000000000) (9918276642559/10000000000000) (49591383267269/50000000000000) (99675630291/781250000000) (3189620170673/25000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(33537/524288) = (33537/262144) by norm_num] at h8
  have h9 := trig_dbl (33537/262144) (9918276642559/10000000000000) (49591383267269/50000000000000) (99675630291/781250000000) (3189620170673/25000000000000) (98372211558331/100000000000000) (98372211774447/100000000000000) (48372211558331/50000000000000) (48372211774447/50000000000000) (25308428179137/100000000000000) (12654214108869/50000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(33537/262144) = (33537/131072) by norm_num] at h9
  have h10 := trig_dbl (33537/131072) (48372211558331/50000000000000) (48372211774447/50000000000000) (25308428179137/100000000000000) (12654214108869/50000000000000) (93594834041757/100000000000000) (46797417439039/50000000000000) (43594834041757/50000000000000) (21797417439039/25000000000000) (48968985683601/100000000000000) (48968985977073/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(33537/131072) = (33537/65536) by norm_num] at h10
  have h11 := trig_dbl (33537/65536) (43594834041757/50000000000000) (21797417439039/25000000000000) (48968985683601/100000000000000) (48968985977073/100000000000000) (76020382205133/100000000000000) (19005096280469/25000000000000) (26020382205133/50000000000000) (6505096280469/12500000000000) (8539179216279/10000000000000) (85391794312697/100000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(33537/65536) = (33537/32768) by norm_num] at h11
  have h12 := trig_dbl (33537/32768) (26020382205133/50000000000000) (6505096280469/12500000000000) (8539179216279/10000000000000) (85391794312697/100000000000000) (1692650725253/6250000000000) (2708241767563/10000000000000) (-1432349274747/3125000000000) (-2291758232437/5000000000000) (88877082770283/100000000000000) (5554818435661/6250000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(33537/32768) = (33537/16384) by norm_num] at h12
  have h13 := trig_dbl (33537/16384) (-1432349274747/3125000000000) (-2291758232437/5000000000000) (88877082770283/100000000000000) (5554818435661/6250000000000) (21008623183771/100000000000000) (21008634315451/100000000000000) (-28991376816229/50000000000000) (-28991365684549/50000000000000) (-5092121700909/6250000000000) (-10184239305689/12500000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(33537/16384) = (33537/8192) by norm_num] at h13
  have h14 := trig_dbl (33537/8192) (-28991376816229/50000000000000) (-28991365684549/50000000000000) (-5092121700909/6250000000000) (-10184239305689/12500000000000) (33619971370209/100000000000000) (4202499648503/12500000000000) (-16380028629791/50000000000000) (-2047500351497/6250000000000) (94481601897659/100000000000000) (2952552380503/3125000000000) h13.1 h13.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(33537/8192) = (33537/4096) by norm_num] at h14
  exact h14

theorem cs8_0_46 : ((45837579070709/50000000000000) ≤ Real.cos (53155/4096) ∧ Real.cos (53155/4096) ≤ (1833504099347/2000000000000)) ∧ ((3994566347051/10000000000000) ≤ Real.sin (53155/4096) ∧ Real.sin (53155/4096) ≤ (39945787321287/100000000000000)) := by
  have h0 := trig_base (53155/67108864) (24999992157789/25000000000000) (99999968631161/100000000000000) (79207114041/100000000000000) (39603557023/50000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (53155/67108864) (24999992157789/25000000000000) (99999968631161/100000000000000) (79207114041/100000000000000) (39603557023/50000000000000) (99999937262321/100000000000000) (24999984315583/25000000000000) (49999937262321/50000000000000) (12499984315583/12500000000000) (158414178389/100000000000000) (198017723/125000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(53155/67108864) = (53155/33554432) by norm_num] at h1
  have h2 := trig_dbl (53155/33554432) (49999937262321/50000000000000) (12499984315583/12500000000000) (158414178389/100000000000000) (198017723/125000000000) (99999749049441/100000000000000) (49999874524743/50000000000000) (49999749049441/50000000000000) (24999874524743/25000000000000) (79206989809/25000000000000) (316827959259/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(53155/33554432) = (53155/16777216) by norm_num] at h2
  have h3 := trig_dbl (53155/16777216) (49999749049441/50000000000000) (24999874524743/25000000000000) (79206989809/25000000000000) (316827959259/100000000000000) (99998996200283/100000000000000) (6249937262529/6250000000000) (49998996200283/50000000000000) (3124937262529/3125000000000) (126730547629/20000000000000) (633652738193/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(53155/16777216) = (53155/8388608) by norm_num] at h3
  have h4 := trig_dbl (53155/8388608) (49998996200283/50000000000000) (3124937262529/3125000000000) (126730547629/20000000000000) (633652738193/100000000000000) (24998996210359/25000000000000) (99995984842161/100000000000000) (12498996210359/12500000000000) (49995984842161/50000000000000) (79205002117/6250000000000) (633640016987/50000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(53155/8388608) = (53155/4194304) by norm_num] at h4
  have h5 := trig_dbl (53155/4194304) (12498996210359/12500000000000) (49995984842161/50000000000000) (79205002117/6250000000000) (633640016987/50000000000000) (99983940010603/100000000000000) (1562249062711/1562500000000) (49983940010603/50000000000000) (780999062711/781250000000) (633589133633/25000000000000) (1267178267387/50000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(53155/4194304) = (53155/2097152) by norm_num] at h5
  have h6 := trig_dbl (53155/2097152) (49983940010603/50000000000000) (780999062711/781250000000) (633589133633/25000000000000) (1267178267387/50000000000000) (49967885179671/50000000000000) (99935770370943/100000000000000) (24967885179671/25000000000000) (49935770370943/50000000000000) (5067084999501/100000000000000) (126677125007/2500000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(53155/2097152) = (53155/1048576) by norm_num] at h6
  have h7 := trig_dbl (53155/1048576) (24967885179671/25000000000000) (49935770370943/50000000000000) (5067084999501/100000000000000) (126677125007/2500000000000) (99743246455237/100000000000000) (49871623250791/50000000000000) (49743246455237/50000000000000) (24871623250791/25000000000000) (10121151717053/100000000000000) (5060575860481/50000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(53155/1048576) = (53155/524288) by norm_num] at h7
  have h8 := trig_dbl (53155/524288) (49743246455237/50000000000000) (24871623250791/25000000000000) (10121151717053/100000000000000) (5060575860481/50000000000000) (98975622716257/100000000000000) (49487811450343/50000000000000) (48975622716257/50000000000000) (24487811450343/25000000000000) (2517294721361/12500000000000) (20138357797429/100000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(53155/524288) = (53155/262144) by norm_num] at h8
  have h9 := trig_dbl (53155/262144) (48975622716257/50000000000000) (24487811450343/25000000000000) (2517294721361/12500000000000) (20138357797429/100000000000000) (19188892963561/20000000000000) (11993058192551/12500000000000) (9188892963561/10000000000000) (5743058192551/6250000000000) (123286076539/312500000000) (39451544693039/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(53155/262144) = (53155/131072) by norm_num] at h9
  have h10 := trig_dbl (53155/131072) (9188892963561/10000000000000) (5743058192551/6250000000000) (123286076539/312500000000) (39451544693039/100000000000000) (4221787694789/5000000000000) (337743026207/400000000000) (1721787694789/2500000000000) (137743026207/200000000000) (4531450244857/6250000000000) (4531450339163/6250000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(53155/131072) = (53155/65536) by norm_num] at h10
  have h11 := trig_dbl (53155/65536) (1721787694789/2500000000000) (137743026207/200000000000) (4531450244857/6250000000000) (4531450339163/6250000000000) (47432845854829/100000000000000) (5929106646457/12500000000000) (-2567154145171/50000000000000) (-320893353543/6250000000000) (19973619894127/20000000000000) (12483513656461/12500000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(53155/65536) = (53155/32768) by norm_num] at h11
  have h12 := trig_dbl (53155/32768) (-2567154145171/50000000000000) (-320893353543/6250000000000) (19973619894127/20000000000000) (12483513656461/12500000000000) (263609713531/100000000000000) (263611216203/100000000000000) (-49736390286469/50000000000000) (-49736388783797/50000000000000) (-2051014645087/20000000000000) (-10255042992351/100000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(53155/32768) = (53155/16384) by norm_num] at h12
  have h13 := trig_dbl (53155/16384) (-49736390286469/50000000000000) (-49736388783797/50000000000000) (-2051014645087/20000000000000) (-10255042992351/100000000000000) (2473708369253/2500000000000) (98948340749119/100000000000000) (1223708369253/1250000000000) (48948340749119/50000000000000) (5100488052621/25000000000000) (20402012974263/100000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(53155/16384) = (53155/8192) by norm_num] at h13
  have h14 := trig_dbl (53155/8192) (1223708369253/1250000000000) (48948340749119/50000000000000) (5100488052621/25000000000000) (20402012974263/100000000000000) (95837579070709/100000000000000) (3833504099347/4000000000000) (45837579070709/50000000000000) (1833504099347/2000000000000) (3994566347051/10000000000000) (39945787321287/100000000000000) h13.1 h13.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(53155/8192) = (53155/4096) by norm_num] at h14
  exact h14

theorem cs8_0_47 : ((-39267820315187/50000000000000) ≤ Real.cos (33537/2048) ∧ Real.cos (33537/2048) ≤ (-39267786483489/50000000000000)) ∧ ((-15476125607551/25000000000000) ≤ Real.sin (33537/2048) ∧ Real.sin (33537/2048) ≤ (-30952178095273/50000000000000)) := by
  have h := trig_dbl (33537/4096) (-16380028629791/50000000000000) (-2047500351497/6250000000000) (94481601897659/100000000000000) (2952552380503/3125000000000) (10732179684813/100000000000000) (10732213516511/100000000000000) (-39267820315187/50000000000000) (-39267786483489/50000000000000) (-15476125607551/25000000000000) (-30952178095273/50000000000000) cs8_0_45.1 cs8_0_45.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(33537/4096) = (33537/2048) by norm_num] at h
  exact h

theorem cs8_0_48 : ((12336495178591/12500000000000) ≤ Real.cos (77871/4096) ∧ Real.cos (77871/4096) ≤ (9869198571/10000000000)) ∧ ((806057991203/5000000000000) ≤ Real.sin (77871/4096) ∧ Real.sin (77871/4096) ≤ (3224263607973/20000000000000)) := by
  have h0 := trig_base (77871/134217728) (24999995792329/25000000000000) (49999991584659/50000000000000) (5801841291/10000000000000) (3626150807/6250000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (77871/134217728) (24999995792329/25000000000000) (49999991584659/50000000000000) (5801841291/10000000000000) (3626150807/6250000000000) (49999983169317/50000000000000) (99999966338639/100000000000000) (24999983169317/25000000000000) (49999966338639/50000000000000) (11603680629/10000000000000) (23207361259/20000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(77871/134217728) = (77871/67108864) by norm_num] at h1
  have h2 := trig_dbl (77871/67108864) (24999983169317/25000000000000) (49999966338639/50000000000000) (11603680629/10000000000000) (23207361259/20000000000000) (99999865354581/100000000000000) (49999932677301/50000000000000) (49999865354581/50000000000000) (24999932677301/25000000000000) (232073456341/100000000000000) (7252295511/3125000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(77871/67108864) = (77871/33554432) by norm_num] at h2
  have h3 := trig_dbl (77871/33554432) (49999865354581/50000000000000) (24999932677301/25000000000000) (232073456341/100000000000000) (7252295511/3125000000000) (99999461419049/100000000000000) (49999730709567/50000000000000) (49999461419049/50000000000000) (24999730709567/25000000000000) (58018207847/12500000000000) (1160364157/250000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(77871/33554432) = (77871/16777216) by norm_num] at h3
  have h4 := trig_dbl (77871/16777216) (49999461419049/50000000000000) (24999730709567/25000000000000) (58018207847/12500000000000) (1160364157/250000000000) (49998922843899/50000000000000) (99997845688139/100000000000000) (24998922843899/25000000000000) (49997845688139/50000000000000) (928281326351/100000000000000) (464140663201/50000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(77871/16777216) = (77871/8388608) by norm_num] at h4
  have h5 := trig_dbl (77871/8388608) (24998922843899/25000000000000) (49997845688139/50000000000000) (928281326351/100000000000000) (464140663201/50000000000000) (49995691468417/50000000000000) (99991382938199/100000000000000) (24995691468417/25000000000000) (49991382938199/50000000000000) (185648266039/10000000000000) (928241330253/50000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(77871/8388608) = (77871/4194304) by norm_num] at h5
  have h6 := trig_dbl (77871/4194304) (24995691468417/25000000000000) (49991382938199/50000000000000) (185648266039/10000000000000) (928241330253/50000000000000) (99965534717487/100000000000000) (99965534722947/100000000000000) (49965534717487/50000000000000) (49965534722947/50000000000000) (742465084729/20000000000000) (185616271199/5000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(77871/4194304) = (77871/2097152) by norm_num] at h6
  have h7 := trig_dbl (77871/2097152) (49965534717487/50000000000000) (49965534722947/50000000000000) (742465084729/20000000000000) (185616271199/5000000000000) (3994487455367/4000000000000) (99862186406001/100000000000000) (1994487455367/2000000000000) (49862186406001/50000000000000) (7419532993509/100000000000000) (7419532994991/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(77871/2097152) = (77871/1048576) by norm_num] at h7
  have h8 := trig_dbl (77871/1048576) (1994487455367/2000000000000) (49862186406001/50000000000000) (7419532993509/100000000000000) (7419532994991/100000000000000) (12431188155051/12500000000000) (6215594082967/6250000000000) (6181188155051/6250000000000) (3090594082967/3125000000000) (2959633096047/20000000000000) (14798165489669/100000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(77871/1048576) = (77871/524288) by norm_num] at h8
  have h9 := trig_dbl (77871/524288) (6181188155051/6250000000000) (3090594082967/3125000000000) (2959633096047/20000000000000) (14798165489669/100000000000000) (19562028548169/20000000000000) (24452535771317/25000000000000) (9562028548169/10000000000000) (11952535771317/12500000000000) (7317619614633/25000000000000) (3658809816091/12500000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(77871/524288) = (77871/262144) by norm_num] at h9
  have h10 := trig_dbl (77871/262144) (9562028548169/10000000000000) (11952535771317/12500000000000) (7317619614633/25000000000000) (3658809816091/12500000000000) (45716194977999/50000000000000) (11429048909169/12500000000000) (20716194977999/25000000000000) (5179048909169/6250000000000) (55977030127809/100000000000000) (55977030665311/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(77871/262144) = (77871/131072) by norm_num] at h10
  have h11 := trig_dbl (77871/131072) (20716194977999/25000000000000) (5179048909169/6250000000000) (55977030127809/100000000000000) (55977030665311/100000000000000) (13733143499727/20000000000000) (34332860932563/50000000000000) (3733143499727/10000000000000) (9332860932563/25000000000000) (92770485633361/100000000000000) (2899077796057/3125000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(77871/131072) = (77871/65536) by norm_num] at h11
  have h12 := trig_dbl (77871/65536) (3733143499727/10000000000000) (9332860932563/25000000000000) (92770485633361/100000000000000) (2899077796057/3125000000000) (13936360389553/100000000000000) (278727338197/2000000000000) (-36063639610447/50000000000000) (-721272661803/1000000000000) (69265107081739/100000000000000) (173162815381/250000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(77871/65536) = (77871/32768) by norm_num] at h12
  have h13 := trig_dbl (77871/32768) (-36063639610447/50000000000000) (-721272661803/1000000000000) (69265107081739/100000000000000) (173162815381/250000000000) (26011712633219/50000000000000) (52023444078089/100000000000000) (1011712633219/25000000000000) (2023444078089/50000000000000) (-99918101885293/100000000000000) (-99918056309831/100000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(77871/32768) = (77871/16384) by norm_num] at h13
  have h14 := trig_dbl (77871/16384) (1011712633219/25000000000000) (2023444078089/50000000000000) (-99918101885293/100000000000000) (-99918056309831/100000000000000) (81884996177/50000000000000) (163773037487/100000000000000) (-24918115003823/25000000000000) (-49836226962513/50000000000000) (-2021786915537/25000000000000) (-8087068788427/100000000000000) h13.1 h13.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(77871/16384) = (77871/8192) by norm_num] at h14
  have h15 := trig_dbl (77871/8192) (-24918115003823/25000000000000) (-49836226962513/50000000000000) (-2021786915537/25000000000000) (-8087068788427/100000000000000) (24836495178591/25000000000000) (19869198571/20000000000) (12336495178591/12500000000000) (9869198571/10000000000) (806057991203/5000000000000) (3224263607973/20000000000000) h14.1 h14.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(77871/8192) = (77871/4096) by norm_num] at h15
  exact h15

theorem cs8_0_49 : ((-1355484765291/2000000000000) ≤ Real.cos (21673/1024) ∧ Real.cos (21673/1024) ≤ (-6777410148537/10000000000000)) ∧ ((73529878278347/100000000000000) ≤ Real.sin (21673/1024) ∧ Real.sin (21673/1024) ≤ (73530133961749/100000000000000)) := by
  have h0 := trig_base (21673/33554432) (1562499674067/1562500000000) (99999979140291/100000000000000) (32295284409/50000000000000) (64590568821/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (21673/33554432) (1562499674067/1562500000000) (99999979140291/100000000000000) (32295284409/50000000000000) (64590568821/100000000000000) (4999997914029/5000000000000) (99999958280587/100000000000000) (2499997914029/2500000000000) (49999958280587/50000000000000) (129181110689/100000000000000) (16147638837/12500000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(21673/33554432) = (21673/16777216) by norm_num] at h1
  have h2 := trig_dbl (21673/16777216) (2499997914029/2500000000000) (49999958280587/50000000000000) (129181110689/100000000000000) (16147638837/12500000000000) (99999833122389/100000000000000) (49999916561209/50000000000000) (49999833122389/50000000000000) (24999916561209/25000000000000) (258362005803/100000000000000) (129181002909/50000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(21673/16777216) = (21673/8388608) by norm_num] at h2
  have h3 := trig_dbl (21673/8388608) (49999833122389/50000000000000) (24999916561209/25000000000000) (258362005803/100000000000000) (129181002909/50000000000000) (99999332490669/100000000000000) (49999666245393/50000000000000) (49999332490669/50000000000000) (24999666245393/25000000000000) (129180571753/25000000000000) (516722287043/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(21673/8388608) = (21673/4194304) by norm_num] at h3
  have h4 := trig_dbl (21673/4194304) (49999332490669/50000000000000) (24999666245393/25000000000000) (129180571753/25000000000000) (516722287043/100000000000000) (49998664990249/50000000000000) (99997329980967/100000000000000) (24998664990249/25000000000000) (49997329980967/50000000000000) (516715388673/50000000000000) (1033430777411/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(21673/4194304) = (21673/2097152) by norm_num] at h4
  have h5 := trig_dbl (21673/2097152) (24998664990249/25000000000000) (49997329980967/50000000000000) (516715388673/50000000000000) (1033430777411/100000000000000) (6249332512947/6250000000000) (99989320209029/100000000000000) (3124332512947/3125000000000) (49989320209029/50000000000000) (1033375591739/50000000000000) (2066751183629/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(21673/2097152) = (21673/1048576) by norm_num] at h5
  have h6 := trig_dbl (21673/1048576) (3124332512947/3125000000000) (49989320209029/50000000000000) (1033375591739/50000000000000) (2066751183629/100000000000000) (99957285390927/100000000000000) (49978642699217/50000000000000) (49957285390927/50000000000000) (24978642699217/25000000000000) (165304778719/4000000000000) (4132619468433/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(21673/1048576) = (21673/524288) by norm_num] at h6
  have h7 := trig_dbl (21673/524288) (49957285390927/50000000000000) (24978642699217/25000000000000) (165304778719/4000000000000) (4132619468433/100000000000000) (99829214545221/100000000000000) (12478651821903/12500000000000) (49829214545221/50000000000000) (6228651821903/6250000000000) (8258178006949/100000000000000) (4129089004553/50000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(21673/524288) = (21673/262144) by norm_num] at h7
  have h8 := trig_dbl (21673/262144) (49829214545221/50000000000000) (6228651821903/6250000000000) (8258178006949/100000000000000) (4129089004553/50000000000000) (49659012443873/50000000000000) (99318025007349/100000000000000) (24659012443873/25000000000000) (49318025007349/50000000000000) (3291988189287/20000000000000) (8229970480323/50000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(21673/262144) = (21673/131072) by norm_num] at h8
  have h9 := trig_dbl (21673/131072) (24659012443873/25000000000000) (49318025007349/50000000000000) (3291988189287/20000000000000) (8229970480323/50000000000000) (97290703153133/100000000000000) (97290703625021/100000000000000) (47290703153133/50000000000000) (47290703625021/50000000000000) (8117717772471/25000000000000) (16235435598333/50000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(21673/131072) = (21673/65536) by norm_num] at h9
  have h10 := trig_dbl (21673/65536) (47290703153133/50000000000000) (47290703625021/50000000000000) (8117717772471/25000000000000) (16235435598333/50000000000000) (89456424188709/100000000000000) (89456425973983/100000000000000) (39456424188709/50000000000000) (39456425973983/50000000000000) (30711406516707/50000000000000) (61422813848311/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(21673/65536) = (21673/32768) by norm_num] at h10
  have h11 := trig_dbl (21673/32768) (39456424188709/50000000000000) (39456425973983/50000000000000) (30711406516707/50000000000000) (61422813848311/100000000000000) (62272376390373/100000000000000) (62272382025617/100000000000000) (12272376390373/50000000000000) (12272382025617/50000000000000) (19388196527281/20000000000000) (19388197661757/20000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(21673/32768) = (21673/16384) by norm_num] at h11
  have h12 := trig_dbl (21673/16384) (12272376390373/50000000000000) (12272382025617/50000000000000) (19388196527281/20000000000000) (19388197661757/20000000000000) (6024448890679/100000000000000) (1506113605827/25000000000000) (-43975551109321/50000000000000) (-10993886394173/12500000000000) (47587849062663/100000000000000) (11896968424663/25000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(21673/16384) = (21673/8192) by norm_num] at h12
  have h13 := trig_dbl (21673/8192) (-43975551109321/50000000000000) (-10993886394173/12500000000000) (47587849062663/100000000000000) (11896968424663/25000000000000) (19338486087677/25000000000000) (77353963814741/100000000000000) (6838486087677/12500000000000) (27353963814741/50000000000000) (-2092702972019/2500000000000) (-3348322600563/4000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(21673/8192) = (21673/4096) by norm_num] at h13
  have h14 := trig_dbl (21673/4096) (6838486087677/12500000000000) (27353963814741/50000000000000) (-2092702972019/2500000000000) (-3348322600563/4000000000000) (5985906172333/20000000000000) (29929573455127/100000000000000) (-4014093827667/10000000000000) (-20070426544873/50000000000000) (-45794977097287/50000000000000) (-45794915042009/50000000000000) h13.1 h13.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(21673/4096) = (21673/2048) by norm_num] at h14
  have h15 := trig_dbl (21673/2048) (-4014093827667/10000000000000) (-20070426544873/50000000000000) (-45794977097287/50000000000000) (-45794915042009/50000000000000) (644515234709/4000000000000) (3222589851463/20000000000000) (-1355484765291/2000000000000) (-6777410148537/10000000000000) (73529878278347/100000000000000) (73530133961749/100000000000000) h14.1 h14.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(21673/2048) = (21673/1024) by norm_num] at h15
  exact h15

theorem cs8_0_50 : ((-4081557698277/10000000000000) ≤ Real.cos (8473/1024) ∧ Real.cos (8473/1024) ≤ (-5101937250699/12500000000000)) ∧ ((22822796879261/25000000000000) ≤ Real.sin (8473/1024) ∧ Real.sin (8473/1024) ≤ (45645652518471/50000000000000)) := by
  have h0 := trig_base (8473/16777216) (49999993623613/50000000000000) (24999996811807/25000000000000) (50503013371/100000000000000) (12625753343/25000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (8473/16777216) (49999993623613/50000000000000) (24999996811807/25000000000000) (50503013371/100000000000000) (12625753343/25000000000000) (99999974494453/100000000000000) (49999987247229/50000000000000) (49999974494453/50000000000000) (24999987247229/25000000000000) (5050300693/5000000000000) (101006013863/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8473/16777216) = (8473/8388608) by norm_num] at h1
  have h2 := trig_dbl (8473/8388608) (49999974494453/50000000000000) (24999987247229/25000000000000) (5050300693/5000000000000) (101006013863/100000000000000) (49999948988919/50000000000000) (99999897977859/100000000000000) (24999948988919/25000000000000) (49999897977859/50000000000000) (202011924671/100000000000000) (101005962339/50000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8473/8388608) = (8473/4194304) by norm_num] at h2
  have h3 := trig_dbl (8473/4194304) (24999948988919/25000000000000) (49999897977859/50000000000000) (202011924671/100000000000000) (101005962339/50000000000000) (12499948988971/12500000000000) (99999591911853/100000000000000) (6249948988971/6250000000000) (49999591911853/50000000000000) (202011512477/50000000000000) (404023024969/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8473/4194304) = (8473/2097152) by norm_num] at h3
  have h4 := trig_dbl (8473/2097152) (6249948988971/6250000000000) (49999591911853/50000000000000) (202011512477/50000000000000) (404023024969/100000000000000) (99998367653733/100000000000000) (49999183827037/50000000000000) (49998367653733/50000000000000) (24999183827037/25000000000000) (404019727413/50000000000000) (404019727429/50000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8473/2097152) = (8473/1048576) by norm_num] at h4
  have h5 := trig_dbl (8473/1048576) (49998367653733/50000000000000) (24999183827037/25000000000000) (404019727413/50000000000000) (404019727429/50000000000000) (49996735360757/50000000000000) (99993470722879/100000000000000) (24996735360757/25000000000000) (49993470722879/50000000000000) (404006537411/25000000000000) (40400653743/2500000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8473/1048576) = (8473/524288) by norm_num] at h5
  have h6 := trig_dbl (8473/524288) (24996735360757/25000000000000) (49993470722879/50000000000000) (404006537411/25000000000000) (40400653743/2500000000000) (19994776918263/20000000000000) (3998955383871/4000000000000) (9994776918263/10000000000000) (1998955383871/2000000000000) (3231630239897/100000000000000) (1615815120069/50000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8473/524288) = (8473/262144) by norm_num] at h6
  have h7 := trig_dbl (8473/262144) (9994776918263/10000000000000) (1998955383871/2000000000000) (3231630239897/100000000000000) (1615815120069/50000000000000) (49947782822921/50000000000000) (12486945708459/12500000000000) (24947782822921/25000000000000) (6236945708459/6250000000000) (201871395813/3125000000000) (1291976933441/20000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8473/262144) = (8473/131072) by norm_num] at h7
  have h8 := trig_dbl (8473/131072) (24947782822921/25000000000000) (6236945708459/6250000000000) (201871395813/3125000000000) (1291976933441/20000000000000) (99582698844741/100000000000000) (99582698931879/100000000000000) (49582698844741/50000000000000) (49582698931879/50000000000000) (1289278397671/10000000000000) (515711359389/4000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8473/131072) = (8473/65536) by norm_num] at h8
  have h9 := trig_dbl (8473/65536) (49582698844741/50000000000000) (49582698931879/50000000000000) (1289278397671/10000000000000) (515711359389/4000000000000) (98337760989131/100000000000000) (3933510453391/4000000000000) (48337760989131/50000000000000) (1933510453391/2000000000000) (10228144403/40000000000) (5114072213667/20000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8473/65536) = (8473/32768) by norm_num] at h9
  have h10 := trig_dbl (8473/32768) (48337760989131/50000000000000) (1933510453391/2000000000000) (10228144403/40000000000) (5114072213667/20000000000000) (46730782748847/50000000000000) (93461566834307/100000000000000) (21730782748847/25000000000000) (43461566834307/50000000000000) (49440559951453/100000000000000) (3090035026413/6250000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8473/32768) = (8473/16384) by norm_num] at h10
  have h11 := trig_dbl (8473/16384) (21730782748847/25000000000000) (43461566834307/50000000000000) (49440559951453/100000000000000) (3090035026413/6250000000000) (75556307020413/100000000000000) (37778155833859/50000000000000) (25556307020413/50000000000000) (12778155833859/25000000000000) (85950565382909/100000000000000) (85950568845311/100000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8473/16384) = (8473/8192) by norm_num] at h11
  have h12 := trig_dbl (8473/8192) (25556307020413/50000000000000) (12778155833859/25000000000000) (85950565382909/100000000000000) (85950568845311/100000000000000) (204101508913/781250000000) (13062501321151/50000000000000) (-186523491087/390625000000) (-11937498678849/25000000000000) (21965790375037/25000000000000) (87863181017137/100000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8473/8192) = (8473/4096) by norm_num] at h12
  have h13 := trig_dbl (8473/4096) (-186523491087/390625000000) (-11937498678849/25000000000000) (21965790375037/25000000000000) (87863181017137/100000000000000) (22800619953203/100000000000000) (2850079762619/12500000000000) (-27199380046797/50000000000000) (-3399920237381/6250000000000) (-83909361977987/100000000000000) (-83909309946201/100000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8473/4096) = (8473/2048) by norm_num] at h13
  have h14 := trig_dbl (8473/2048) (-27199380046797/50000000000000) (-3399920237381/6250000000000) (-83909361977987/100000000000000) (-83909309946201/100000000000000) (5918442301723/20000000000000) (7398062749301/25000000000000) (-4081557698277/10000000000000) (-5101937250699/12500000000000) (22822796879261/25000000000000) (45645652518471/50000000000000) h13.1 h13.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8473/2048) = (8473/1024) by norm_num] at h14
  exact h14

theorem cs8_0_51 : ((853372073179/1000000000000) ≤ Real.cos (26859/2048) ∧ Real.cos (26859/2048) ≤ (2666789617703/3125000000000)) ∧ ((26065059095147/50000000000000) ≤ Real.sin (26859/2048) ∧ Real.sin (26859/2048) ≤ (26065121984067/50000000000000)) := by
  have h0 := trig_base (26859/33554432) (99999967963141/100000000000000) (49999983981573/50000000000000) (1600920983/2000000000000) (20011512289/25000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (26859/33554432) (99999967963141/100000000000000) (49999983981573/50000000000000) (1600920983/2000000000000) (20011512289/25000000000000) (24999983981573/25000000000000) (99999935926303/100000000000000) (12499983981573/12500000000000) (49999935926303/50000000000000) (160092047011/100000000000000) (10005752939/6250000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(26859/33554432) = (26859/16777216) by norm_num] at h1
  have h2 := trig_dbl (26859/16777216) (12499983981573/12500000000000) (49999935926303/50000000000000) (160092047011/100000000000000) (10005752939/6250000000000) (24999935926333/25000000000000) (99999743705377/100000000000000) (12499935926333/12500000000000) (49999743705377/50000000000000) (160091841857/50000000000000) (320183683741/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(26859/16777216) = (26859/8388608) by norm_num] at h2
  have h3 := trig_dbl (26859/8388608) (12499935926333/12500000000000) (49999743705377/50000000000000) (160091841857/50000000000000) (320183683741/100000000000000) (19999794964791/20000000000000) (12499871853017/12500000000000) (9999794964791/10000000000000) (6249871853017/6250000000000) (640364084973/100000000000000) (160091021257/25000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(26859/8388608) = (26859/4194304) by norm_num] at h3
  have h4 := trig_dbl (26859/4194304) (9999794964791/10000000000000) (6249871853017/6250000000000) (640364084973/100000000000000) (160091021257/25000000000000) (99995899337859/100000000000000) (12499487417323/12500000000000) (49995899337859/50000000000000) (6249487417323/6250000000000) (1280701910509/100000000000000) (40021934707/3125000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(26859/4194304) = (26859/2097152) by norm_num] at h4
  have h5 := trig_dbl (26859/2097152) (49995899337859/50000000000000) (6249487417323/6250000000000) (1280701910509/100000000000000) (40021934707/3125000000000) (99983598024053/100000000000000) (99983598026953/100000000000000) (49983598024053/50000000000000) (49983598026953/50000000000000) (160074609499/6250000000000) (640298438063/25000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(26859/2097152) = (26859/1048576) by norm_num] at h5
  have h6 := trig_dbl (26859/1048576) (49983598024053/50000000000000) (49983598026953/50000000000000) (160074609499/6250000000000) (640298438063/25000000000000) (24983600714301/25000000000000) (99934402868801/100000000000000) (12483600714301/12500000000000) (49934402868801/50000000000000) (1024141431687/20000000000000) (5120707159269/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(26859/1048576) = (26859/524288) by norm_num] at h6
  have h7 := trig_dbl (26859/524288) (12483600714301/12500000000000) (49934402868801/50000000000000) (1024141431687/20000000000000) (5120707159269/100000000000000) (99737783548221/100000000000000) (99737783594549/100000000000000) (49737783548221/50000000000000) (49737783594549/50000000000000) (5113989083261/50000000000000) (2556994542641/25000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(26859/524288) = (26859/262144) by norm_num] at h7
  have h8 := trig_dbl (26859/262144) (49737783548221/50000000000000) (49737783594549/50000000000000) (5113989083261/50000000000000) (2556994542641/25000000000000) (98953884491587/100000000000000) (12369235584491/12500000000000) (48953884491587/50000000000000) (6119235584491/6250000000000) (158974051307/781250000000) (5087169648573/25000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(26859/262144) = (26859/131072) by norm_num] at h8
  have h9 := trig_dbl (26859/131072) (48953884491587/50000000000000) (6119235584491/6250000000000) (158974051307/781250000000) (5087169648573/25000000000000) (766874498181/800000000000) (95859312994563/100000000000000) (366874498181/400000000000) (45859312994563/50000000000000) (39845874405593/100000000000000) (79691749217/200000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(26859/131072) = (26859/65536) by norm_num] at h9
  have h10 := trig_dbl (26859/65536) (366874498181/400000000000) (45859312994563/50000000000000) (39845874405593/100000000000000) (79691749217/200000000000) (3364922435389/4000000000000) (21030765883333/25000000000000) (1364922435389/2000000000000) (8530765883333/12500000000000) (2923687035427/4000000000000) (73092177408533/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(26859/65536) = (26859/32768) by norm_num] at h10
  have h11 := trig_dbl (26859/32768) (1364922435389/2000000000000) (8530765883333/12500000000000) (2923687035427/4000000000000) (73092177408533/100000000000000) (9315066273141/20000000000000) (46575338595993/100000000000000) (-684933726859/10000000000000) (-3424661404007/50000000000000) (24941287679439/25000000000000) (49882580270019/50000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(26859/32768) = (26859/16384) by norm_num] at h11
  have h12 := trig_dbl (26859/16384) (-684933726859/10000000000000) (-3424661404007/50000000000000) (24941287679439/25000000000000) (49882580270019/50000000000000) (469132229283/100000000000000) (469134210189/100000000000000) (-49530867770717/50000000000000) (-49530865789811/50000000000000) (-109332037151/800000000000) (-13666474445121/100000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(26859/16384) = (26859/8192) by norm_num] at h12
  have h13 := trig_dbl (26859/8192) (-49530867770717/50000000000000) (-49530865789811/50000000000000) (-109332037151/800000000000) (-13666474445121/100000000000000) (9813226663553/10000000000000) (98132274484811/100000000000000) (4813226663553/5000000000000) (48132274484811/50000000000000) (13538246231223/50000000000000) (27076553376147/100000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(26859/8192) = (26859/4096) by norm_num] at h13
  have h14 := trig_dbl (26859/4096) (4813226663553/5000000000000) (48132274484811/50000000000000) (13538246231223/50000000000000) (27076553376147/100000000000000) (1853372073179/2000000000000) (5791789617703/6250000000000) (853372073179/1000000000000) (2666789617703/3125000000000) (26065059095147/50000000000000) (26065121984067/50000000000000) h13.1 h13.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(26859/4096) = (26859/2048) by norm_num] at h14
  exact h14

theorem cs8_0_52 : ((-8335237806389/12500000000000) ≤ Real.cos (8473/512) ∧ Real.cos (8473/512) ≤ (-6668177351127/10000000000000)) ∧ ((-74522145771857/100000000000000) ≤ Real.sin (8473/512) ∧ Real.sin (8473/512) ≤ (-372609528203/500000000000)) := by
  have h := trig_dbl (8473/1024) (-4081557698277/10000000000000) (-5101937250699/12500000000000) (22822796879261/25000000000000) (45645652518471/50000000000000) (4164762193611/25000000000000) (3331822648873/20000000000000) (-8335237806389/12500000000000) (-6668177351127/10000000000000) (-74522145771857/100000000000000) (-372609528203/500000000000) cs8_0_50.1 cs8_0_50.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8473/1024) = (8473/512) by norm_num] at h
  exact h

theorem cs8_0_53 : ((23370079820073/25000000000000) ≤ Real.cos (78695/4096) ∧ Real.cos (78695/4096) ≤ (46740186106251/50000000000000)) ∧ ((35516460823821/100000000000000) ≤ Real.sin (78695/4096) ∧ Real.sin (78695/4096) ≤ (8879156777063/25000000000000)) := by
  have h0 := trig_base (78695/134217728) (2499999570281/2500000000000) (49999991405621/50000000000000) (58632340647/100000000000000) (58632340649/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (78695/134217728) (2499999570281/2500000000000) (49999991405621/50000000000000) (58632340647/100000000000000) (58632340649/100000000000000) (49999982811241/50000000000000) (99999965622487/100000000000000) (24999982811241/25000000000000) (49999965622487/50000000000000) (117264661137/100000000000000) (58632330571/50000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(78695/134217728) = (78695/67108864) by norm_num] at h1
  have h2 := trig_dbl (78695/67108864) (24999982811241/25000000000000) (49999965622487/50000000000000) (117264661137/100000000000000) (58632330571/50000000000000) (3999994499599/4000000000000) (24999965622499/25000000000000) (1999994499599/2000000000000) (12499965622499/12500000000000) (234529161023/100000000000000) (117264580517/50000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(78695/67108864) = (78695/33554432) by norm_num] at h2
  have h3 := trig_dbl (78695/33554432) (1999994499599/2000000000000) (12499965622499/12500000000000) (234529161023/100000000000000) (117264580517/50000000000000) (6249965622541/6250000000000) (99999449960741/100000000000000) (3124965622541/3125000000000) (49999449960741/50000000000000) (469057032041/100000000000000) (3664508063/781250000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(78695/33554432) = (78695/16777216) by norm_num] at h3
  have h4 := trig_dbl (78695/16777216) (3124965622541/3125000000000) (49999449960741/50000000000000) (469057032041/100000000000000) (3664508063/781250000000) (3999911994189/4000000000000) (49998899927533/50000000000000) (1999911994189/2000000000000) (24998899927533/25000000000000) (938103744089/100000000000000) (938103744137/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(78695/16777216) = (78695/8388608) by norm_num] at h4
  have h5 := trig_dbl (78695/8388608) (1999911994189/2000000000000) (24998899927533/25000000000000) (938103744089/100000000000000) (938103744137/100000000000000) (3999647984501/4000000000000) (9999119961389/10000000000000) (1999647984501/2000000000000) (4999119961389/5000000000000) (1876124929597/100000000000000) (938062464853/50000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(78695/8388608) = (78695/4194304) by norm_num] at h5
  have h6 := trig_dbl (78695/4194304) (1999647984501/2000000000000) (4999119961389/5000000000000) (1876124929597/100000000000000) (938062464853/50000000000000) (24991200386993/25000000000000) (12495600194179/12500000000000) (12491200386993/12500000000000) (6245600194179/6250000000000) (187579471707/5000000000000) (1875794717231/50000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(78695/4194304) = (78695/2097152) by norm_num] at h6
  have h7 := trig_dbl (78695/2097152) (12491200386993/12500000000000) (6245600194179/6250000000000) (187579471707/5000000000000) (1875794717231/50000000000000) (99859255749129/100000000000000) (49929627885477/50000000000000) (49859255749129/50000000000000) (24929627885477/25000000000000) (149957937253/2000000000000) (3748948432057/50000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(78695/2097152) = (78695/1048576) by norm_num] at h7
  have h8 := trig_dbl (78695/1048576) (49859255749129/50000000000000) (24929627885477/25000000000000) (149957937253/2000000000000) (3748948432057/50000000000000) (49718907677141/50000000000000) (99437815441337/100000000000000) (24718907677141/25000000000000) (49437815441337/50000000000000) (7476791145109/50000000000000) (3738395574921/25000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(78695/1048576) = (78695/524288) by norm_num] at h8
  have h9 := trig_dbl (78695/524288) (24718907677141/25000000000000) (49437815441337/50000000000000) (7476791145109/50000000000000) (3738395574921/25000000000000) (97763903480163/100000000000000) (24440975956117/25000000000000) (47763903480163/50000000000000) (11940975956117/12500000000000) (14785448802977/50000000000000) (5914179535349/20000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(78695/524288) = (78695/262144) by norm_num] at h9
  have h10 := trig_dbl (78695/262144) (47763903480163/50000000000000) (11940975956117/12500000000000) (14785448802977/50000000000000) (5914179535349/20000000000000) (91255619026493/100000000000000) (45627810171061/50000000000000) (41255619026493/50000000000000) (20627810171061/25000000000000) (28248429981451/50000000000000) (5649686050541/10000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(78695/262144) = (78695/131072) by norm_num] at h10
  have h11 := trig_dbl (78695/131072) (41255619026493/50000000000000) (20627810171061/25000000000000) (28248429981451/50000000000000) (5649686050541/10000000000000) (13616208810073/20000000000000) (68081048392533/100000000000000) (3616208810073/10000000000000) (18081048392533/50000000000000) (11654064654113/12500000000000) (93232521101321/100000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(78695/131072) = (78695/65536) by norm_num] at h11
  have h12 := trig_dbl (78695/65536) (3616208810073/10000000000000) (18081048392533/50000000000000) (11654064654113/12500000000000) (93232521101321/100000000000000) (13076966158049/100000000000000) (523078897557/4000000000000) (-36923033841951/50000000000000) (-1476921102443/2000000000000) (33714825020291/50000000000000) (33714834515817/50000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(78695/65536) = (78695/32768) by norm_num] at h12
  have h13 := trig_dbl (78695/32768) (-36923033841951/50000000000000) (-1476921102443/2000000000000) (33714825020291/50000000000000) (33714834515817/50000000000000) (13633099642759/25000000000000) (10906483424751/20000000000000) (1133099642759/12500000000000) (906483424751/10000000000000) (-12448539758033/12500000000000) (-49794136537641/50000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(78695/32768) = (78695/16384) by norm_num] at h13
  have h14 := trig_dbl (78695/16384) (1133099642759/12500000000000) (906483424751/10000000000000) (-12448539758033/12500000000000) (-49794136537641/50000000000000) (821705472269/100000000000000) (821712199349/100000000000000) (-49178294527731/50000000000000) (-49178287800651/50000000000000) (-9027515962409/50000000000000) (-9027474931567/50000000000000) h13.1 h13.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(78695/16384) = (78695/8192) by norm_num] at h14
  have h15 := trig_dbl (78695/8192) (-49178294527731/50000000000000) (-49178287800651/50000000000000) (-9027515962409/50000000000000) (-9027474931567/50000000000000) (48370079820073/50000000000000) (96740186106251/100000000000000) (23370079820073/25000000000000) (46740186106251/50000000000000) (35516460823821/100000000000000) (8879156777063/25000000000000) h14.1 h14.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(78695/8192) = (78695/4096) by norm_num] at h15
  exact h15

theorem cs8_0_54 : ((-41210597296757/50000000000000) ≤ Real.cos (43805/2048) ∧ Real.cos (43805/2048) ≤ (-41210545178189/50000000000000)) ∧ ((5662809863173/10000000000000) ≤ Real.sin (43805/2048) ∧ Real.sin (43805/2048) ≤ (1415708478609/2500000000000)) := by
  have h0 := trig_base (43805/67108864) (99999978696173/100000000000000) (6249998668511/6250000000000) (65274531973/100000000000000) (8159316497/12500000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (43805/67108864) (99999978696173/100000000000000) (6249998668511/6250000000000) (65274531973/100000000000000) (8159316497/12500000000000) (1999999147847/2000000000000) (99999957392357/100000000000000) (999999147847/1000000000000) (49999957392357/50000000000000) (65274518067/50000000000000) (130549036141/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(43805/67108864) = (43805/33554432) by norm_num] at h1
  have h2 := trig_dbl (43805/33554432) (999999147847/1000000000000) (49999957392357/50000000000000) (65274518067/50000000000000) (130549036141/100000000000000) (1562497337023/1562500000000) (99999829569501/100000000000000) (781247337023/781250000000) (49999829569501/50000000000000) (65274462443/25000000000000) (261097849787/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(43805/33554432) = (43805/16777216) by norm_num] at h2
  have h3 := trig_dbl (43805/16777216) (781247337023/781250000000) (49999829569501/50000000000000) (65274462443/25000000000000) (261097849787/100000000000000) (99999318279049/100000000000000) (49999659139583/50000000000000) (49999318279049/50000000000000) (24999659139583/25000000000000) (261096959791/50000000000000) (522193919613/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(43805/16777216) = (43805/8388608) by norm_num] at h3
  have h4 := trig_dbl (43805/8388608) (49999318279049/50000000000000) (24999659139583/25000000000000) (261096959791/50000000000000) (522193919613/100000000000000) (19999454626957/20000000000000) (49998636567627/50000000000000) (9999454626957/10000000000000) (24998636567627/25000000000000) (522186799771/50000000000000) (130546699951/12500000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(43805/8388608) = (43805/4194304) by norm_num] at h4
  have h5 := trig_dbl (43805/4194304) (9999454626957/10000000000000) (24998636567627/25000000000000) (522186799771/50000000000000) (130546699951/12500000000000) (99989092836571/100000000000000) (6249318302403/6250000000000) (49989092836571/50000000000000) (3124318302403/3125000000000) (1044316642221/50000000000000) (1044316642297/50000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(43805/4194304) = (43805/2097152) by norm_num] at h5
  have h6 := trig_dbl (43805/2097152) (49989092836571/50000000000000) (3124318302403/3125000000000) (1044316642221/50000000000000) (1044316642297/50000000000000) (24989094026233/25000000000000) (99956376112439/100000000000000) (12489094026233/12500000000000) (49956376112439/50000000000000) (41763553263/1000000000000) (2088177663381/50000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(43805/2097152) = (43805/1048576) by norm_num] at h6
  have h7 := trig_dbl (43805/1048576) (12489094026233/12500000000000) (49956376112439/50000000000000) (41763553263/1000000000000) (2088177663381/50000000000000) (12478197567687/12500000000000) (99825580571499/100000000000000) (6228197567687/6250000000000) (49825580571499/50000000000000) (8345423097139/100000000000000) (8345423099317/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(43805/1048576) = (43805/524288) by norm_num] at h7
  have h8 := trig_dbl (43805/524288) (6228197567687/6250000000000) (49825580571499/50000000000000) (8345423097139/100000000000000) (8345423099317/100000000000000) (24825884762971/25000000000000) (49651769585739/50000000000000) (12325884762971/12500000000000) (24651769585739/25000000000000) (8316311013587/50000000000000) (16632622041531/100000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(43805/524288) = (43805/262144) by norm_num] at h8
  have h9 := trig_dbl (43805/262144) (12325884762971/12500000000000) (24651769585739/25000000000000) (8316311013587/50000000000000) (16632622041531/100000000000000) (48616779260813/50000000000000) (97233558993339/100000000000000) (23616779260813/25000000000000) (47233558993339/50000000000000) (32801885186079/100000000000000) (32801885293961/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(43805/262144) = (43805/131072) by norm_num] at h9
  have h10 := trig_dbl (43805/131072) (23616779260813/25000000000000) (47233558993339/50000000000000) (32801885186079/100000000000000) (32801885293961/100000000000000) (44620181012317/50000000000000) (8924036380709/10000000000000) (19620181012317/25000000000000) (3924036380709/5000000000000) (15493497635563/25000000000000) (30986995682501/50000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(43805/131072) = (43805/65536) by norm_num] at h10
  have h11 := trig_dbl (43805/65536) (19620181012317/25000000000000) (3924036380709/5000000000000) (15493497635563/25000000000000) (30986995682501/50000000000000) (61592240472973/100000000000000) (1924757689641/3125000000000) (11592240472973/50000000000000) (362257689641/1562500000000) (6079704562473/6250000000000) (48637639354803/50000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(43805/65536) = (43805/32768) by norm_num] at h11
  have h12 := trig_dbl (43805/32768) (11592240472973/50000000000000) (362257689641/1562500000000) (6079704562473/6250000000000) (48637639354803/50000000000000) (5375201567329/100000000000000) (2687603378259/50000000000000) (-44624798432671/50000000000000) (-22312396621741/25000000000000) (45105534267403/100000000000000) (22552779343697/50000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(43805/32768) = (43805/16384) by norm_num] at h12
  have h13 := trig_dbl (43805/16384) (-44624798432671/50000000000000) (-22312396621741/25000000000000) (45105534267403/100000000000000) (22552779343697/50000000000000) (3982744344047/5000000000000) (79654905406261/100000000000000) (1482744344047/2500000000000) (29654905406261/50000000000000) (-80513058584719/100000000000000) (-40256502816393/50000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(43805/16384) = (43805/8192) by norm_num] at h13
  have h14 := trig_dbl (43805/8192) (1482744344047/2500000000000) (29654905406261/50000000000000) (-80513058584719/100000000000000) (-40256502816393/50000000000000) (35176492636853/100000000000000) (8794134146543/25000000000000) (-14823507363147/50000000000000) (-3705865853457/12500000000000) (-11938035681493/12500000000000) (-9550416297939/10000000000000) h13.1 h13.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(43805/8192) = (43805/4096) by norm_num] at h14
  have h15 := trig_dbl (43805/4096) (-14823507363147/50000000000000) (-3705865853457/12500000000000) (-11938035681493/12500000000000) (-9550416297939/10000000000000) (8789402703243/100000000000000) (8789454821811/100000000000000) (-41210597296757/50000000000000) (-41210545178189/50000000000000) (5662809863173/10000000000000) (1415708478609/2500000000000) h14.1 h14.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(43805/4096) = (43805/2048) by norm_num] at h15
  exact h15

theorem cs8_0_55 : ((-18416875309929/50000000000000) ≤ Real.cos (33715/4096) ∧ Real.cos (33715/4096) ≤ (-4604208721161/12500000000000)) ∧ ((92969169073579/100000000000000) ≤ Real.sin (33715/4096) ∧ Real.sin (33715/4096) ≤ (18593857454727/20000000000000)) := by
  have h0 := trig_base (33715/67108864) (1249999842251/1250000000000) (49999993690041/50000000000000) (50239262851/100000000000000) (50239262853/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (33715/67108864) (1249999842251/1250000000000) (49999993690041/50000000000000) (50239262851/100000000000000) (50239262853/100000000000000) (99999974760161/100000000000000) (49999987380083/50000000000000) (49999974760161/50000000000000) (24999987380083/25000000000000) (100478513021/100000000000000) (50239256513/50000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(33715/67108864) = (33715/33554432) by norm_num] at h1
  have h2 := trig_dbl (33715/33554432) (49999974760161/50000000000000) (24999987380083/25000000000000) (100478513021/100000000000000) (50239256513/50000000000000) (99999899040669/100000000000000) (9999989904069/10000000000000) (49999899040669/50000000000000) (4999989904069/5000000000000) (200956924599/100000000000000) (20095692461/10000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(33715/33554432) = (33715/16777216) by norm_num] at h2
  have h3 := trig_dbl (33715/16777216) (49999899040669/50000000000000) (4999989904069/5000000000000) (200956924599/100000000000000) (20095692461/10000000000000) (99999596163083/100000000000000) (3124987380099/3125000000000) (49999596163083/50000000000000) (1562487380099/1562500000000) (200956518829/50000000000000) (200956518841/50000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(33715/16777216) = (33715/8388608) by norm_num] at h3
  have h4 := trig_dbl (33715/8388608) (49999596163083/50000000000000) (1562487380099/1562500000000) (200956518829/50000000000000) (200956518841/50000000000000) (19999676931771/20000000000000) (24999596164799/25000000000000) (9999676931771/10000000000000) (12499596164799/12500000000000) (803819583023/100000000000000) (803819583073/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(33715/8388608) = (33715/4194304) by norm_num] at h4
  have h5 := trig_dbl (33715/4194304) (9999676931771/10000000000000) (12499596164799/12500000000000) (803819583023/100000000000000) (803819583073/100000000000000) (99993538739793/100000000000000) (49996769370579/50000000000000) (49993538739793/50000000000000) (24996769370579/25000000000000) (401896807083/25000000000000) (401896807111/25000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(33715/4194304) = (33715/2097152) by norm_num] at h5
  have h6 := trig_dbl (33715/2097152) (49993538739793/50000000000000) (24996769370579/25000000000000) (401896807083/25000000000000) (401896807111/25000000000000) (99974156629087/100000000000000) (99974156634547/100000000000000) (49974156629087/50000000000000) (49974156634547/50000000000000) (200922435943/6250000000000) (3214758975401/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(33715/2097152) = (33715/1048576) by norm_num] at h6
  have h7 := trig_dbl (33715/1048576) (49974156629087/50000000000000) (49974156634547/50000000000000) (200922435943/6250000000000) (3214758975401/100000000000000) (4994832661577/5000000000000) (9989665325337/10000000000000) (2494832661577/2500000000000) (4989665325337/5000000000000) (803274342729/12500000000000) (6426194743161/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(33715/1048576) = (33715/524288) by norm_num] at h7
  have h8 := trig_dbl (33715/524288) (2494832661577/2500000000000) (4989665325337/5000000000000) (803274342729/12500000000000) (6426194743161/100000000000000) (49793520074171/50000000000000) (49793520117741/50000000000000) (24793520074171/25000000000000) (24793520117741/25000000000000) (12825824425261/100000000000000) (6412912216763/50000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(33715/524288) = (33715/262144) by norm_num] at h8
  have h9 := trig_dbl (33715/262144) (24793520074171/25000000000000) (24793520117741/25000000000000) (12825824425261/100000000000000) (6412912216763/50000000000000) (98354982026931/100000000000000) (98354982372613/100000000000000) (48354982026931/50000000000000) (48354982372613/50000000000000) (635994670711/2500000000000) (1271989344477/5000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(33715/262144) = (33715/131072) by norm_num] at h9
  have h10 := trig_dbl (33715/131072) (48354982026931/50000000000000) (48354982372613/50000000000000) (635994670711/2500000000000) (1271989344477/5000000000000) (2922755358531/3125000000000) (93528172810229/100000000000000) (1360255358531/1562500000000) (43528172810229/50000000000000) (24602808697163/50000000000000) (4920561786427/10000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(33715/131072) = (33715/65536) by norm_num] at h10
  have h11 := trig_dbl (33715/65536) (1360255358531/1562500000000) (43528172810229/50000000000000) (24602808697163/50000000000000) (4920561786427/10000000000000) (75788068471287/100000000000000) (75788073127887/100000000000000) (25788068471287/50000000000000) (25788073127887/50000000000000) (42836611027493/50000000000000) (42836612752601/50000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(33715/65536) = (33715/32768) by norm_num] at h11
  have h12 := trig_dbl (33715/32768) (25788068471287/50000000000000) (25788073127887/50000000000000) (42836611027493/50000000000000) (42836612752601/50000000000000) (26600979019191/100000000000000) (2660098862597/10000000000000) (-23399020980809/50000000000000) (-2339901137403/5000000000000) (8837387666039/10000000000000) (17674779235441/20000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(33715/32768) = (33715/16384) by norm_num] at h12
  have h13 := trig_dbl (33715/16384) (-23399020980809/50000000000000) (-2339901137403/5000000000000) (8837387666039/10000000000000) (17674779235441/20000000000000) (21900549331279/100000000000000) (10950283657207/50000000000000) (-28099450668721/50000000000000) (-14049716342793/25000000000000) (-82714506032251/100000000000000) (-82714453805743/100000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(33715/16384) = (33715/8192) by norm_num] at h13
  have h14 := trig_dbl (33715/8192) (-28099450668721/50000000000000) (-14049716342793/25000000000000) (-82714506032251/100000000000000) (-82714453805743/100000000000000) (31583124690071/100000000000000) (7895791278839/25000000000000) (-18416875309929/50000000000000) (-4604208721161/12500000000000) (92969169073579/100000000000000) (18593857454727/20000000000000) h13.1 h13.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(33715/8192) = (33715/4096) by norm_num] at h14
  exact h14

theorem cs8_0_56 : ((44354989285757/50000000000000) ≤ Real.cos (53437/4096) ∧ Real.cos (53437/4096) ≤ (44355016197457/50000000000000)) ∧ ((23078827217893/50000000000000) ≤ Real.sin (53437/4096) ∧ Real.sin (53437/4096) ≤ (11539444806083/25000000000000)) := by
  have h0 := trig_base (53437/67108864) (19999993659487/20000000000000) (624999801859/625000000000) (39813663327/50000000000000) (3981366333/5000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (53437/67108864) (19999993659487/20000000000000) (624999801859/625000000000) (39813663327/50000000000000) (3981366333/5000000000000) (312499801859/312500000000) (99999936594891/100000000000000) (156249801859/156250000000) (49999936594891/50000000000000) (7962730141/5000000000000) (159254602833/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(53437/67108864) = (53437/33554432) by norm_num] at h1
  have h2 := trig_dbl (53437/33554432) (156249801859/156250000000) (49999936594891/50000000000000) (7962730141/5000000000000) (159254602833/100000000000000) (624998414873/625000000000) (3999989855189/4000000000000) (312498414873/312500000000) (1999989855189/2000000000000) (318508801737/100000000000000) (79627200441/25000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(53437/33554432) = (53437/16777216) by norm_num] at h2
  have h3 := trig_dbl (53437/16777216) (312498414873/312500000000) (1999989855189/2000000000000) (318508801737/100000000000000) (79627200441/25000000000000) (24999746380323/25000000000000) (99998985521473/100000000000000) (12499746380323/12500000000000) (49998985521473/50000000000000) (637014372261/100000000000000) (637014372317/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(53437/16777216) = (53437/8388608) by norm_num] at h3
  have h4 := trig_dbl (53437/8388608) (12499746380323/12500000000000) (49998985521473/50000000000000) (637014372261/100000000000000) (637014372317/100000000000000) (49997971063167/50000000000000) (99995942127059/100000000000000) (24997971063167/25000000000000) (49995942127059/50000000000000) (1274002895021/100000000000000) (637001447569/50000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(53437/8388608) = (53437/4194304) by norm_num] at h4
  have h5 := trig_dbl (53437/4194304) (24997971063167/25000000000000) (49995942127059/50000000000000) (1274002895021/100000000000000) (637001447569/50000000000000) (99983769163989/100000000000000) (9998376916689/10000000000000) (49983769163989/50000000000000) (4998376916689/5000000000000) (254779900033/10000000000000) (1273899500301/50000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(53437/4194304) = (53437/2097152) by norm_num] at h5
  have h6 := trig_dbl (53437/2097152) (49983769163989/50000000000000) (4998376916689/5000000000000) (254779900033/10000000000000) (1273899500301/50000000000000) (99935087193557/100000000000000) (49967543602579/50000000000000) (49935087193557/50000000000000) (24967543602579/25000000000000) (5093943884349/100000000000000) (5093943885189/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(53437/2097152) = (53437/1048576) by norm_num] at h6
  have h7 := trig_dbl (53437/1048576) (49935087193557/50000000000000) (24967543602579/25000000000000) (5093943884349/100000000000000) (5093943885189/100000000000000) (797924138569/800000000000) (9974051736747/10000000000000) (397924138569/400000000000) (4974051736747/5000000000000) (5087330640481/50000000000000) (2543665321251/25000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(53437/1048576) = (53437/524288) by norm_num] at h7
  have h8 := trig_dbl (53437/524288) (397924138569/400000000000) (4974051736747/5000000000000) (5087330640481/50000000000000) (2543665321251/25000000000000) (3958590501397/4000000000000) (6185297669959/6250000000000) (1958590501397/2000000000000) (3060297669959/3125000000000) (2024371662729/10000000000000) (4048743330839/20000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(53437/524288) = (53437/262144) by norm_num] at h8
  have h9 := trig_dbl (53437/262144) (1958590501397/2000000000000) (3060297669959/3125000000000) (2024371662729/10000000000000) (4048743330839/20000000000000) (95901918804063/100000000000000) (95901919526467/100000000000000) (45901918804063/50000000000000) (45901919526467/50000000000000) (19824575549591/50000000000000) (9912287825303/25000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(53437/262144) = (53437/131072) by norm_num] at h9
  have h10 := trig_dbl (53437/131072) (45901918804063/50000000000000) (45901919526467/50000000000000) (19824575549591/50000000000000) (9912287825303/25000000000000) (84279445995791/100000000000000) (84279448648571/100000000000000) (34279445995791/50000000000000) (34279448648571/50000000000000) (72798884576187/100000000000000) (36399443046419/50000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(53437/131072) = (53437/65536) by norm_num] at h10
  have h11 := trig_dbl (53437/65536) (34279445995791/50000000000000) (34279448648571/50000000000000) (72798884576187/100000000000000) (36399443046419/50000000000000) (23501608355567/50000000000000) (47003223986001/100000000000000) (-1498391644433/25000000000000) (-2996776013999/50000000000000) (3119381790479/3125000000000) (19964045419941/20000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(53437/65536) = (53437/32768) by norm_num] at h11
  have h12 := trig_dbl (53437/32768) (-1498391644433/25000000000000) (-2996776013999/50000000000000) (3119381790479/3125000000000) (19964045419941/20000000000000) (359226659123/100000000000000) (179614201609/50000000000000) (-49640773340877/50000000000000) (-24820385798391/25000000000000) (-11965583538529/100000000000000) (-747847082257/6250000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(53437/32768) = (53437/16384) by norm_num] at h12
  have h13 := trig_dbl (53437/16384) (-49640773340877/50000000000000) (-24820385798391/25000000000000) (-11965583538529/100000000000000) (-747847082257/6250000000000) (19713649637791/20000000000000) (98568255115213/100000000000000) (9713649637791/10000000000000) (48568255115213/50000000000000) (23759171967769/100000000000000) (11879616406549/50000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(53437/16384) = (53437/8192) by norm_num] at h13
  have h14 := trig_dbl (53437/8192) (9713649637791/10000000000000) (48568255115213/50000000000000) (23759171967769/100000000000000) (11879616406549/50000000000000) (94354989285757/100000000000000) (94355016197457/100000000000000) (44354989285757/50000000000000) (44355016197457/50000000000000) (23078827217893/50000000000000) (11539444806083/25000000000000) h13.1 h13.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(53437/8192) = (53437/4096) by norm_num] at h14
  exact h14

theorem cs8_0_57 : ((-36432807713271/50000000000000) ≤ Real.cos (33715/2048) ∧ Real.cos (33715/2048) ≤ (-36432748152741/50000000000000)) ∧ ((-68488150854861/100000000000000) ≤ Real.sin (33715/2048) ∧ Real.sin (33715/2048) ≤ (-34243956723813/50000000000000)) := by
  have h := trig_dbl (33715/4096) (-18416875309929/50000000000000) (-4604208721161/12500000000000) (92969169073579/100000000000000) (18593857454727/20000000000000) (13567192286729/100000000000000) (13567251847259/100000000000000) (-36432807713271/50000000000000) (-36432748152741/50000000000000) (-68488150854861/100000000000000) (-34243956723813/50000000000000) cs8_0_55.1 cs8_0_55.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(33715/4096) = (33715/2048) by norm_num] at h
  exact h

theorem cs8_0_58 : ((48287136986863/50000000000000) ≤ Real.cos (78283/4096) ∧ Real.cos (78283/4096) ≤ (48287156425723/50000000000000)) ∧ ((12974991411433/50000000000000) ≤ Real.sin (78283/4096) ∧ Real.sin (78283/4096) ≤ (25950145054927/100000000000000)) := by
  have h0 := trig_base (78283/134217728) (99999982990749/100000000000000) (99999982990751/100000000000000) (58325376779/100000000000000) (58325376781/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (78283/134217728) (99999982990749/100000000000000) (99999982990751/100000000000000) (58325376779/100000000000000) (58325376781/100000000000000) (199999931963/200000000000) (19999993196301/20000000000000) (99999931963/100000000000) (9999993196301/10000000000000) (29162683429/25000000000000) (116650733721/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(78283/134217728) = (78283/67108864) by norm_num] at h1
  have h2 := trig_dbl (78283/67108864) (99999931963/100000000000) (9999993196301/10000000000000) (29162683429/25000000000000) (116650733721/100000000000000) (49999931963023/50000000000000) (99999863926067/100000000000000) (24999931963023/25000000000000) (49999863926067/50000000000000) (2333013087/1000000000000) (233301308711/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(78283/67108864) = (78283/33554432) by norm_num] at h2
  have h3 := trig_dbl (78283/33554432) (24999931963023/25000000000000) (49999863926067/50000000000000) (2333013087/1000000000000) (233301308711/100000000000000) (24999863926231/25000000000000) (99999455705009/100000000000000) (12499863926231/12500000000000) (49999455705009/50000000000000) (9332026951/2000000000000) (466601347573/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(78283/33554432) = (78283/16777216) by norm_num] at h3
  have h4 := trig_dbl (78283/16777216) (12499863926231/12500000000000) (49999455705009/50000000000000) (9332026951/2000000000000) (466601347573/100000000000000) (49998911415773/50000000000000) (99997822831887/100000000000000) (24998911415773/25000000000000) (49997822831887/50000000000000) (933192536347/100000000000000) (186638507279/20000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(78283/16777216) = (78283/8388608) by norm_num] at h4
  have h5 := trig_dbl (78283/8388608) (24998911415773/25000000000000) (49997822831887/50000000000000) (933192536347/100000000000000) (186638507279/20000000000000) (49995645757893/50000000000000) (99991291517151/100000000000000) (24995645757893/25000000000000) (49991291517151/50000000000000) (1866303803999/100000000000000) (1866303804109/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(78283/8388608) = (78283/4194304) by norm_num] at h5
  have h6 := trig_dbl (78283/4194304) (24995645757893/25000000000000) (49991291517151/50000000000000) (1866303803999/100000000000000) (1866303804109/100000000000000) (99965169096651/100000000000000) (99965169102111/100000000000000) (49965169096651/50000000000000) (49965169102111/50000000000000) (3731957500909/100000000000000) (233247343827/6250000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(78283/4194304) = (78283/2097152) by norm_num] at h6
  have h7 := trig_dbl (78283/2097152) (49965169096651/50000000000000) (49965169102111/50000000000000) (3731957500909/100000000000000) (233247343827/6250000000000) (99860724914277/100000000000000) (49930362468051/50000000000000) (49860724914277/50000000000000) (24930362468051/25000000000000) (7458715503777/100000000000000) (3729357752619/50000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(78283/2097152) = (78283/1048576) by norm_num] at h7
  have h8 := trig_dbl (78283/1048576) (49860724914277/50000000000000) (24930362468051/25000000000000) (7458715503777/100000000000000) (3729357752619/50000000000000) (6215229722443/6250000000000) (19888735129229/20000000000000) (3090229722443/3125000000000) (9888735129229/10000000000000) (14875878477907/100000000000000) (14875878487333/100000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(78283/1048576) = (78283/524288) by norm_num] at h8
  have h9 := trig_dbl (78283/524288) (3090229722443/3125000000000) (9888735129229/10000000000000) (14875878477907/100000000000000) (14875878487333/100000000000000) (48893541055847/50000000000000) (6111692653503/6250000000000) (23893541055847/25000000000000) (2986692653503/3125000000000) (14710362182361/50000000000000) (29420724435167/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(78283/524288) = (78283/262144) by norm_num] at h9
  have h10 := trig_dbl (78283/262144) (23893541055847/25000000000000) (2986692653503/3125000000000) (14710362182361/50000000000000) (29420724435167/100000000000000) (91344208669991/100000000000000) (45672104993223/50000000000000) (41344208669991/50000000000000) (20672104993223/25000000000000) (56237222840099/100000000000000) (2811861169/5000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(78283/262144) = (78283/131072) by norm_num] at h10
  have h11 := trig_dbl (78283/131072) (41344208669991/50000000000000) (20672104993223/25000000000000) (56237222840099/100000000000000) (2811861169/5000000000) (6837374362191/10000000000000) (34186873988067/50000000000000) (1837374362191/5000000000000) (9186873988067/25000000000000) (93003339044873/100000000000000) (11625417862387/12500000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(78283/131072) = (78283/65536) by norm_num] at h11
  have h12 := trig_dbl (78283/65536) (1837374362191/5000000000000) (9186873988067/25000000000000) (93003339044873/100000000000000) (11625417862387/12500000000000) (13503778187347/100000000000000) (675189229381/5000000000000) (-36496221812653/50000000000000) (-1824810770619/2500000000000) (34176390151841/50000000000000) (68352799334639/100000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(78283/65536) = (78283/32768) by norm_num] at h12
  have h13 := trig_dbl (78283/32768) (-36496221812653/50000000000000) (-1824810770619/2500000000000) (34176390151841/50000000000000) (68352799334639/100000000000000) (53278949577073/100000000000000) (10655793652787/20000000000000) (3278949577073/50000000000000) (655793652787/10000000000000) (-9978475704131/10000000000000) (-9978471175993/10000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(78283/32768) = (78283/16384) by norm_num] at h13
  have h14 := trig_dbl (78283/16384) (3278949577073/50000000000000) (655793652787/10000000000000) (-9978475704131/10000000000000) (-9978471175993/10000000000000) (430060413159/100000000000000) (107516328759/25000000000000) (-49569939586841/50000000000000) (-12392483671241/12500000000000) (-13087642062517/100000000000000) (-6543780768471/50000000000000) h13.1 h13.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(78283/16384) = (78283/8192) by norm_num] at h14
  have h15 := trig_dbl (78283/8192) (-49569939586841/50000000000000) (-12392483671241/12500000000000) (-13087642062517/100000000000000) (-6543780768471/50000000000000) (98287136986863/100000000000000) (98287156425723/100000000000000) (48287136986863/50000000000000) (48287156425723/50000000000000) (12974991411433/50000000000000) (25950145054927/100000000000000) h14.1 h14.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(78283/8192) = (78283/4096) by norm_num] at h15
  exact h15

theorem cs8_0_59 : ((-18892931283031/25000000000000) ≤ Real.cos (87151/4096) ∧ Real.cos (87151/4096) ≤ (-9446450493133/12500000000000)) ∧ ((16372436997111/25000000000000) ≤ Real.sin (87151/4096) ∧ Real.sin (87151/4096) ≤ (16372499163251/25000000000000)) := by
  have h0 := trig_base (87151/134217728) (19999995783763/20000000000000) (49999989459409/50000000000000) (16233137599/25000000000000) (64932550399/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (87151/134217728) (19999995783763/20000000000000) (49999989459409/50000000000000) (16233137599/25000000000000) (64932550399/100000000000000) (49999978918817/50000000000000) (99999957837641/100000000000000) (24999978918817/25000000000000) (49999957837641/50000000000000) (64932536707/50000000000000) (129865073421/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(87151/134217728) = (87151/67108864) by norm_num] at h1
  have h2 := trig_dbl (87151/67108864) (24999978918817/25000000000000) (49999957837641/50000000000000) (64932536707/50000000000000) (129865073421/100000000000000) (99999831350607/100000000000000) (24999957837659/25000000000000) (49999831350607/50000000000000) (12499957837659/12500000000000) (259729927811/100000000000000) (129864963913/50000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(87151/67108864) = (87151/33554432) by norm_num] at h2
  have h3 := trig_dbl (87151/33554432) (49999831350607/50000000000000) (12499957837659/12500000000000) (259729927811/100000000000000) (129864963913/50000000000000) (19999865080713/20000000000000) (49999662701841/50000000000000) (9999865080713/10000000000000) (24999662701841/25000000000000) (51945810349/10000000000000) (519458103521/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(87151/33554432) = (87151/16777216) by norm_num] at h3
  have h4 := trig_dbl (87151/16777216) (9999865080713/10000000000000) (24999662701841/25000000000000) (51945810349/10000000000000) (519458103521/100000000000000) (99997301632463/100000000000000) (24999325408233/25000000000000) (49997301632463/50000000000000) (12499325408233/12500000000000) (259725547499/25000000000000) (519451095031/50000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(87151/16777216) = (87151/8388608) by norm_num] at h4
  have h5 := trig_dbl (87151/8388608) (49997301632463/50000000000000) (12499325408233/12500000000000) (259725547499/25000000000000) (519451095031/50000000000000) (99989206821099/100000000000000) (1562331356609/1562500000000) (49989206821099/50000000000000) (781081356609/781250000000) (1038846123197/50000000000000) (1038846123273/50000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(87151/8388608) = (87151/4194304) by norm_num] at h5
  have h6 := trig_dbl (87151/4194304) (49989206821099/50000000000000) (781081356609/781250000000) (1038846123197/50000000000000) (1038846123273/50000000000000) (12494603993013/12500000000000) (99956831951611/100000000000000) (6244603993013/6250000000000) (49956831951611/50000000000000) (4154487496623/100000000000000) (1038621874271/25000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(87151/4194304) = (87151/2097152) by norm_num] at h6
  have h7 := trig_dbl (87151/2097152) (6244603993013/6250000000000) (49956831951611/50000000000000) (4154487496623/100000000000000) (1038621874271/25000000000000) (99827402315657/100000000000000) (99827402345661/100000000000000) (49827402315657/50000000000000) (49827402345661/50000000000000) (8301801347307/100000000000000) (2075450337369/25000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(87151/2097152) = (87151/1048576) by norm_num] at h7
  have h8 := trig_dbl (87151/1048576) (49827402315657/50000000000000) (49827402345661/50000000000000) (8301801347307/100000000000000) (2075450337369/25000000000000) (99310800861053/100000000000000) (6206925061291/6250000000000) (49310800861053/50000000000000) (3081925061291/3125000000000) (16546287827077/100000000000000) (4136571960341/25000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(87151/1048576) = (87151/524288) by norm_num] at h8
  have h9 := trig_dbl (87151/524288) (49310800861053/50000000000000) (3081925061291/3125000000000) (16546287827077/100000000000000) (4136571960341/25000000000000) (97262203262337/100000000000000) (19452440746831/20000000000000) (47262203262337/50000000000000) (9452440746831/10000000000000) (16318214080613/50000000000000) (16318214134283/50000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(87151/524288) = (87151/262144) by norm_num] at h9
  have h10 := trig_dbl (87151/262144) (47262203262337/50000000000000) (9452440746831/10000000000000) (16318214080613/50000000000000) (16318214134283/50000000000000) (44674317144209/50000000000000) (89348636072351/100000000000000) (19674317144209/25000000000000) (39348636072351/50000000000000) (123397560121/200000000000) (12339756175873/20000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(87151/262144) = (87151/131072) by norm_num] at h10
  have h11 := trig_dbl (87151/131072) (19674317144209/25000000000000) (39348636072351/50000000000000) (123397560121/200000000000) (12339756175873/20000000000000) (30966300407273/50000000000000) (61932606430173/100000000000000) (5966300407273/25000000000000) (11932606430173/50000000000000) (48555254652843/50000000000000) (19422102999439/20000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(87151/131072) = (87151/65536) by norm_num] at h11
  have h12 := trig_dbl (87151/65536) (5966300407273/25000000000000) (11932606430173/50000000000000) (48555254652843/50000000000000) (19422102999439/20000000000000) (1423869621993/25000000000000) (5695483848697/100000000000000) (-11076130378007/12500000000000) (-44304516151303/50000000000000) (579390471221/1250000000000) (23175631113859/50000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(87151/65536) = (87151/32768) by norm_num] at h12
  have h13 := trig_dbl (87151/32768) (-11076130378007/12500000000000) (-44304516151303/50000000000000) (579390471221/1250000000000) (23175631113859/50000000000000) (39257803028021/50000000000000) (78515625056391/100000000000000) (14257803028021/25000000000000) (28515625056391/50000000000000) (-2566963118097/3125000000000) (-82142766368389/100000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(87151/32768) = (87151/16384) by norm_num] at h13
  have h14 := trig_dbl (87151/16384) (14257803028021/25000000000000) (28515625056391/50000000000000) (-2566963118097/3125000000000) (-82142766368389/100000000000000) (6505118309947/20000000000000) (32525634894267/100000000000000) (-3494881690053/10000000000000) (-17474365105733/50000000000000) (-46847076997913/50000000000000) (-93694030644579/100000000000000) h13.1 h13.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(87151/16384) = (87151/8192) by norm_num] at h14
  have h15 := trig_dbl (87151/8192) (-3494881690053/10000000000000) (-17474365105733/50000000000000) (-46847076997913/50000000000000) (-93694030644579/100000000000000) (6107068716969/50000000000000) (3053549506867/25000000000000) (-18892931283031/25000000000000) (-9446450493133/12500000000000) (16372436997111/25000000000000) (16372499163251/25000000000000) h14.1 h14.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(87151/8192) = (87151/4096) by norm_num] at h15
  exact h15

theorem cs8_0_60 : ((1402497785919/25000000000000) ≤ Real.cos (7985/1024) ∧ Real.cos (7985/1024) ≤ (2805037066913/50000000000000)) ∧ ((49921227489061/50000000000000) ≤ Real.sin (7985/1024) ∧ Real.sin (7985/1024) ≤ (3993702610481/4000000000000)) := by
  have h0 := trig_base (7985/8388608) (99999954695631/100000000000000) (2499998867391/2500000000000) (95188603327/100000000000000) (11898575417/12500000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (7985/8388608) (99999954695631/100000000000000) (2499998867391/2500000000000) (95188603327/100000000000000) (11898575417/12500000000000) (49999954695641/50000000000000) (99999909391301/100000000000000) (24999954695641/25000000000000) (49999909391301/50000000000000) (47594280101/25000000000000) (190377120423/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7985/8388608) = (7985/4194304) by norm_num] at h1
  have h2 := trig_dbl (7985/4194304) (24999954695641/25000000000000) (49999909391301/50000000000000) (47594280101/25000000000000) (190377120423/100000000000000) (6249977347841/6250000000000) (99999637565533/100000000000000) (3124977347841/3125000000000) (49999637565533/50000000000000) (190376775407/50000000000000) (190376775427/50000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7985/4194304) = (7985/2097152) by norm_num] at h2
  have h3 := trig_dbl (7985/2097152) (3124977347841/3125000000000) (49999637565533/50000000000000) (190376775407/50000000000000) (190376775427/50000000000000) (49999275133539/50000000000000) (99998550267387/100000000000000) (24999275133539/25000000000000) (49998550267387/50000000000000) (380750790849/50000000000000) (38075079089/5000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7985/2097152) = (7985/1048576) by norm_num] at h3
  have h4 := trig_dbl (7985/1048576) (24999275133539/25000000000000) (49998550267387/50000000000000) (380750790849/50000000000000) (38075079089/5000000000000) (99994201152381/100000000000000) (99994201153617/100000000000000) (49994201152381/50000000000000) (49994201153617/50000000000000) (1522959004439/100000000000000) (1522959004613/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7985/1048576) = (7985/524288) by norm_num] at h4
  have h5 := trig_dbl (7985/524288) (49994201152381/50000000000000) (49994201153617/50000000000000) (1522959004439/100000000000000) (1522959004613/100000000000000) (99976805954589/100000000000000) (99976805959533/100000000000000) (49976805954589/50000000000000) (49976805959533/50000000000000) (304556475259/10000000000000) (1522782376507/50000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7985/524288) = (7985/262144) by norm_num] at h5
  have h6 := trig_dbl (7985/262144) (49976805954589/50000000000000) (49976805959533/50000000000000) (304556475259/10000000000000) (1522782376507/50000000000000) (19981449067381/20000000000000) (99907245356673/100000000000000) (9981449067381/10000000000000) (49907245356673/50000000000000) (6088303946493/100000000000000) (6088303947943/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7985/262144) = (7985/131072) by norm_num] at h6
  have h7 := trig_dbl (7985/131072) (9981449067381/10000000000000) (49907245356673/50000000000000) (6088303946493/100000000000000) (6088303947943/100000000000000) (99629325484721/100000000000000) (99629325563647/100000000000000) (49629325484721/50000000000000) (49629325563647/50000000000000) (1215401914973/10000000000000) (37981309867/312500000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7985/131072) = (7985/65536) by norm_num] at h7
  have h8 := trig_dbl (7985/65536) (49629325484721/50000000000000) (49629325563647/50000000000000) (1215401914973/10000000000000) (37981309867/312500000000) (19704559584547/20000000000000) (98522798236099/100000000000000) (9704559584547/10000000000000) (48522798236099/50000000000000) (24127830893179/100000000000000) (3015978868357/12500000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7985/65536) = (7985/32768) by norm_num] at h8
  have h9 := trig_dbl (7985/32768) (9704559584547/10000000000000) (48522798236099/50000000000000) (24127830893179/100000000000000) (3015978868357/12500000000000) (94178476730023/100000000000000) (94178477946447/100000000000000) (44178476730023/50000000000000) (44178477946447/50000000000000) (9365998901949/20000000000000) (1170749872909/2500000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7985/32768) = (7985/16384) by norm_num] at h9
  have h10 := trig_dbl (7985/16384) (44178476730023/50000000000000) (44178477946447/50000000000000) (9365998901949/20000000000000) (1170749872909/2500000000000) (78069512247407/100000000000000) (78069516546589/100000000000000) (28069512247407/50000000000000) (28069516546589/50000000000000) (41377556454317/50000000000000) (41377557952893/50000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7985/16384) = (7985/8192) by norm_num] at h10
  have h11 := trig_dbl (7985/8192) (28069512247407/50000000000000) (28069516546589/50000000000000) (41377556454317/50000000000000) (41377557952893/50000000000000) (31515900712293/100000000000000) (3151591036637/10000000000000) (-18484099287707/50000000000000) (-1848408963363/5000000000000) (46457913106489/50000000000000) (18583168761859/20000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7985/8192) = (7985/4096) by norm_num] at h11
  have h12 := trig_dbl (7985/4096) (-18484099287707/50000000000000) (-1848408963363/5000000000000) (46457913106489/50000000000000) (18583168761859/20000000000000) (6833231391681/50000000000000) (13666477059113/100000000000000) (-18166768608319/25000000000000) (-36333522940887/50000000000000) (-17174656823721/25000000000000) (-34349289202069/50000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7985/4096) = (7985/2048) by norm_num] at h12
  have h13 := trig_dbl (7985/2048) (-18166768608319/25000000000000) (-36333522940887/50000000000000) (-17174656823721/25000000000000) (-34349289202069/50000000000000) (26402497785919/50000000000000) (52805037066913/100000000000000) (1402497785919/25000000000000) (2805037066913/50000000000000) (49921227489061/50000000000000) (3993702610481/4000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7985/2048) = (7985/1024) by norm_num] at h13
  exact h13

theorem cs8_0_61 : ((4893263765193/5000000000000) ≤ Real.cos (791/64) ∧ Real.cos (791/64) ≤ (12233162016179/12500000000000)) ∧ ((-20552079183969/100000000000000) ≤ Real.sin (791/64) ∧ Real.sin (791/64) ≤ (-10275987813761/50000000000000)) := by
  have h0 := trig_base (791/1048576) (2499999288683/2500000000000) (24999992886831/25000000000000) (75435631271/100000000000000) (3017425251/4000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (791/1048576) (2499999288683/2500000000000) (24999992886831/25000000000000) (75435631271/100000000000000) (3017425251/4000000000000) (12499992886831/12500000000000) (99999943094657/100000000000000) (6249992886831/6250000000000) (49999943094657/50000000000000) (30174243923/20000000000000) (18858902453/12500000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(791/1048576) = (791/524288) by norm_num] at h1
  have h2 := trig_dbl (791/524288) (6249992886831/6250000000000) (49999943094657/50000000000000) (30174243923/20000000000000) (18858902453/12500000000000) (99999772378721/100000000000000) (49999886189379/50000000000000) (49999772378721/50000000000000) (24999886189379/25000000000000) (150871047907/50000000000000) (301742095833/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(791/524288) = (791/262144) by norm_num] at h2
  have h3 := trig_dbl (791/262144) (49999772378721/50000000000000) (24999886189379/25000000000000) (150871047907/50000000000000) (301742095833/100000000000000) (24999772379239/25000000000000) (19999817903421/20000000000000) (12499772379239/12500000000000) (9999817903421/10000000000000) (603481444311/100000000000000) (12069628887/2000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(791/262144) = (791/131072) by norm_num] at h3
  have h4 := trig_dbl (791/131072) (12499772379239/12500000000000) (9999817903421/10000000000000) (603481444311/100000000000000) (12069628887/2000000000000) (99996358100983/100000000000000) (4999817905079/5000000000000) (49996358100983/50000000000000) (2499817905079/2500000000000) (1206940910237/100000000000000) (1206940910319/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(791/131072) = (791/65536) by norm_num] at h4
  have h5 := trig_dbl (791/65536) (49996358100983/50000000000000) (2499817905079/2500000000000) (1206940910237/100000000000000) (1206940910319/100000000000000) (99985432934469/100000000000000) (99985432936857/100000000000000) (49985432934469/50000000000000) (49985432936857/50000000000000) (2413705998197/100000000000000) (2413705998391/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(791/65536) = (791/32768) by norm_num] at h5
  have h6 := trig_dbl (791/32768) (49985432934469/50000000000000) (49985432936857/50000000000000) (2413705998197/100000000000000) (2413705998391/100000000000000) (99941740225851/100000000000000) (49970870117701/50000000000000) (49941740225851/50000000000000) (24970870117701/25000000000000) (301625348241/6250000000000) (193040222899/4000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(791/32768) = (791/16384) by norm_num] at h6
  have h7 := trig_dbl (791/16384) (49941740225851/50000000000000) (24970870117701/25000000000000) (301625348241/6250000000000) (193040222899/4000000000000) (19953419334291/20000000000000) (19953419341923/20000000000000) (9953419334291/10000000000000) (9953419341923/10000000000000) (385630586557/4000000000000) (4820382333503/50000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(791/16384) = (791/8192) by norm_num] at h7
  have h8 := trig_dbl (791/8192) (9953419334291/10000000000000) (9953419341923/10000000000000) (385630586557/4000000000000) (4820382333503/50000000000000) (99070556444237/100000000000000) (99070556596167/100000000000000) (49070556444237/50000000000000) (49070556596167/50000000000000) (4797928670163/25000000000000) (9595857350751/50000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(791/8192) = (791/4096) by norm_num] at h8
  have h9 := trig_dbl (791/4096) (49070556444237/50000000000000) (49070556596167/50000000000000) (4797928670163/25000000000000) (9595857350751/50000000000000) (96316780389881/100000000000000) (48158390493153/50000000000000) (46316780389881/50000000000000) (23158390493153/25000000000000) (7533984947989/20000000000000) (18834962448751/50000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(791/4096) = (791/2048) by norm_num] at h9
  have h10 := trig_dbl (791/2048) (46316780389881/50000000000000) (23158390493153/25000000000000) (7533984947989/20000000000000) (18834962448751/50000000000000) (42904882913689/50000000000000) (42904884018669/50000000000000) (17904882913689/25000000000000) (17904884018669/25000000000000) (13957997051867/20000000000000) (8723748306241/12500000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(791/2048) = (791/1024) by norm_num] at h10
  have h11 := trig_dbl (791/1024) (17904882913689/25000000000000) (17904884018669/25000000000000) (13957997051867/20000000000000) (8723748306241/12500000000000) (10258714628893/20000000000000) (51293579475519/100000000000000) (258714628893/10000000000000) (1293579475519/50000000000000) (99966521169317/100000000000000) (24991632261009/25000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(791/1024) = (791/512) by norm_num] at h11
  have h12 := trig_dbl (791/512) (258714628893/10000000000000) (1293579475519/50000000000000) (99966521169317/100000000000000) (24991632261009/25000000000000) (66933259203/100000000000000) (3346695719/5000000000000) (-49933066740797/50000000000000) (-2496653304281/2500000000000) (646570035651/12500000000000) (517258600841/10000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(791/512) = (791/256) by norm_num] at h12
  have h13 := trig_dbl (791/256) (-49933066740797/50000000000000) (-2496653304281/2500000000000) (646570035651/12500000000000) (517258600841/10000000000000) (19946488709687/20000000000000) (24933111541409/25000000000000) (9946488709687/10000000000000) (12433111541409/12500000000000) (-5165661647609/50000000000000) (-82650174257/800000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(791/256) = (791/128) by norm_num] at h13
  have h14 := trig_dbl (791/128) (9946488709687/10000000000000) (12433111541409/12500000000000) (-5165661647609/50000000000000) (-82650174257/800000000000) (9893263765193/10000000000000) (24733162016179/25000000000000) (4893263765193/5000000000000) (12233162016179/12500000000000) (-20552079183969/100000000000000) (-10275987813761/50000000000000) h13.1 h13.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(791/128) = (791/64) by norm_num] at h14
  exact h14

theorem cs8_0_62 : ((-49685279993679/50000000000000) ≤ Real.cos (7985/512) ∧ Real.cos (7985/512) ≤ (-49685270682129/50000000000000)) ∧ ((5601152881901/50000000000000) ≤ Real.sin (7985/512) ∧ Real.sin (7985/512) ≤ (11202483856627/100000000000000)) := by
  have h := trig_dbl (7985/1024) (1402497785919/25000000000000) (2805037066913/50000000000000) (49921227489061/50000000000000) (3993702610481/4000000000000) (314720006321/100000000000000) (314729317871/100000000000000) (-49685279993679/50000000000000) (-49685270682129/50000000000000) (5601152881901/50000000000000) (11202483856627/100000000000000) cs8_0_60.1 cs8_0_60.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7985/1024) = (7985/512) by norm_num] at h
  exact h

theorem cs8_0_63 : ((18405052971603/25000000000000) ≤ Real.cos (74163/4096) ∧ Real.cos (74163/4096) ≤ (36810139384233/50000000000000)) ∧ ((-67676197411397/100000000000000) ≤ Real.sin (74163/4096) ∧ Real.sin (74163/4096) ≤ (-8459509341273/12500000000000)) := by
  have h0 := trig_base (74163/134217728) (19999996946803/20000000000000) (1562499761469/1562500000000) (13813934517/25000000000000) (5525573807/10000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (74163/134217728) (19999996946803/20000000000000) (1562499761469/1562500000000) (13813934517/25000000000000) (5525573807/10000000000000) (781249761469/781250000000) (19999993893607/20000000000000) (390624761469/390625000000) (9999993893607/10000000000000) (22102291853/20000000000000) (11051145927/10000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(74163/134217728) = (74163/67108864) by norm_num] at h1
  have h2 := trig_dbl (74163/67108864) (390624761469/390625000000) (9999993893607/10000000000000) (22102291853/20000000000000) (11051145927/10000000000000) (19999975574433/20000000000000) (49999938936089/50000000000000) (9999975574433/10000000000000) (24999938936089/25000000000000) (55255695891/25000000000000) (8840911343/4000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(74163/67108864) = (74163/33554432) by norm_num] at h2
  have h3 := trig_dbl (74163/33554432) (9999975574433/10000000000000) (24999938936089/25000000000000) (55255695891/25000000000000) (8840911343/4000000000000) (12499938936157/12500000000000) (99999511489309/100000000000000) (6249938936157/6250000000000) (49999511489309/50000000000000) (221022243703/50000000000000) (442044487429/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(74163/33554432) = (74163/16777216) by norm_num] at h3
  have h4 := trig_dbl (74163/16777216) (6249938936157/6250000000000) (49999511489309/50000000000000) (221022243703/50000000000000) (442044487429/100000000000000) (99998045966569/100000000000000) (49999022983391/50000000000000) (49998045966569/50000000000000) (24999022983391/25000000000000) (55255021067/6250000000000) (5525502107/625000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(74163/16777216) = (74163/8388608) by norm_num] at h4
  have h5 := trig_dbl (74163/8388608) (49998045966569/50000000000000) (24999022983391/25000000000000) (55255021067/6250000000000) (5525502107/625000000000) (19998436803801/20000000000000) (49996092009929/50000000000000) (9998436803801/10000000000000) (24996092009929/25000000000000) (884045786621/50000000000000) (1768091573347/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(74163/8388608) = (74163/4194304) by norm_num] at h5
  have h6 := trig_dbl (74163/4194304) (9998436803801/10000000000000) (24996092009929/25000000000000) (884045786621/50000000000000) (1768091573347/100000000000000) (49984369259801/50000000000000) (49984369261507/50000000000000) (24984369259801/25000000000000) (24984369261507/25000000000000) (1767815185839/50000000000000) (3535630371949/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(74163/4194304) = (74163/2097152) by norm_num] at h6
  have h7 := trig_dbl (74163/2097152) (24984369259801/25000000000000) (24984369261507/25000000000000) (1767815185839/50000000000000) (3535630371949/100000000000000) (49937496584807/50000000000000) (49937496591627/50000000000000) (24937496584807/25000000000000) (24937496591627/25000000000000) (7066839581773/100000000000000) (3533419791399/50000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(74163/2097152) = (74163/1048576) by norm_num] at h7
  have h8 := trig_dbl (74163/1048576) (24937496584807/25000000000000) (24937496591627/25000000000000) (7066839581773/100000000000000) (3533419791399/50000000000000) (99500597746761/100000000000000) (49750298900593/50000000000000) (49500597746761/50000000000000) (24750298900593/25000000000000) (14098343034867/100000000000000) (55071652503/390625000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(74163/1048576) = (74163/524288) by norm_num] at h8
  have h9 := trig_dbl (74163/524288) (49500597746761/50000000000000) (24750298900593/25000000000000) (14098343034867/100000000000000) (55071652503/390625000000) (19602473418293/20000000000000) (6125772956687/6250000000000) (9602473418293/10000000000000) (3000772956687/3125000000000) (872345509331/3125000000000) (27915056340969/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(74163/524288) = (74163/262144) by norm_num] at h9
  have h10 := trig_dbl (74163/262144) (9602473418293/10000000000000) (3000772956687/3125000000000) (872345509331/3125000000000) (27915056340969/100000000000000) (92207495749023/100000000000000) (92207496576861/100000000000000) (42207495749023/50000000000000) (42207496576861/50000000000000) (13402679303869/25000000000000) (670133969219/1250000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(74163/262144) = (74163/131072) by norm_num] at h10
  have h11 := trig_dbl (74163/131072) (42207495749023/50000000000000) (42207496576861/50000000000000) (13402679303869/25000000000000) (670133969219/1250000000000) (71258907896151/100000000000000) (7125891069143/10000000000000) (21258907896151/50000000000000) (2125891069143/5000000000000) (90510964758971/100000000000000) (45255483538959/50000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(74163/131072) = (74163/65536) by norm_num] at h11
  have h12 := trig_dbl (74163/65536) (21258907896151/50000000000000) (2125891069143/5000000000000) (90510964758971/100000000000000) (45255483538959/50000000000000) (18077646597481/100000000000000) (2259706418931/12500000000000) (-31922353402519/50000000000000) (-3990293581069/6250000000000) (76966570536109/100000000000000) (76966582628177/100000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(74163/65536) = (74163/32768) by norm_num] at h12
  have h13 := trig_dbl (74163/32768) (-31922353402519/50000000000000) (-3990293581069/6250000000000) (76966570536109/100000000000000) (76966582628177/100000000000000) (10190363432397/25000000000000) (40761465870213/100000000000000) (-2309636567603/12500000000000) (-9238534129787/50000000000000) (-49139089016817/50000000000000) (-98278147957481/100000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(74163/32768) = (74163/16384) by norm_num] at h13
  have h14 := trig_dbl (74163/16384) (-2309636567603/12500000000000) (-9238534129787/50000000000000) (-49139089016817/50000000000000) (-98278147957481/100000000000000) (3414020514689/100000000000000) (1707014743811/50000000000000) (-46585979485311/50000000000000) (-23292985256189/25000000000000) (36317840964697/100000000000000) (36317899805421/100000000000000) h13.1 h13.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(74163/16384) = (74163/8192) by norm_num] at h14
  have h15 := trig_dbl (74163/8192) (-46585979485311/50000000000000) (-23292985256189/25000000000000) (36317840964697/100000000000000) (36317899805421/100000000000000) (43405052971603/50000000000000) (86810139384233/100000000000000) (18405052971603/25000000000000) (36810139384233/50000000000000) (-67676197411397/100000000000000) (-8459509341273/12500000000000) h14.1 h14.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(74163/8192) = (74163/4096) by norm_num] at h15
  exact h15

theorem cs8_0_64 : ((520197752939/2000000000000) ≤ Real.cos (20641/1024) ∧ Real.cos (20641/1024) ≤ (13005012407781/50000000000000)) ∧ ((24139520032313/25000000000000) ≤ Real.sin (20641/1024) ∧ Real.sin (20641/1024) ≤ (48279138417453/50000000000000)) := by
  have h0 := trig_base (20641/33554432) (99999981079539/100000000000000) (99999981079541/100000000000000) (384468561/625000000000) (30757484881/50000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (20641/33554432) (99999981079539/100000000000000) (99999981079541/100000000000000) (384468561/625000000000) (30757484881/50000000000000) (99999962159081/100000000000000) (49999981079543/50000000000000) (49999962159081/50000000000000) (24999981079543/25000000000000) (61514958121/50000000000000) (123029916247/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(20641/33554432) = (20641/16777216) by norm_num] at h1
  have h2 := trig_dbl (20641/16777216) (49999962159081/50000000000000) (24999981079543/25000000000000) (61514958121/50000000000000) (123029916247/100000000000000) (99999848636381/100000000000000) (49999924318201/50000000000000) (49999848636381/50000000000000) (24999924318201/25000000000000) (246059646261/100000000000000) (3844681973/1562500000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(20641/16777216) = (20641/8388608) by norm_num] at h2
  have h3 := trig_dbl (20641/8388608) (49999848636381/50000000000000) (24999924318201/25000000000000) (246059646261/100000000000000) (3844681973/1562500000000) (2499984863661/2500000000000) (3999975781861/4000000000000) (1249984863661/1250000000000) (1999975781861/2000000000000) (246058901371/50000000000000) (246058901383/50000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(20641/8388608) = (20641/4194304) by norm_num] at h3
  have h4 := trig_dbl (20641/4194304) (1249984863661/1250000000000) (1999975781861/2000000000000) (246058901371/50000000000000) (246058901383/50000000000000) (49998789100211/50000000000000) (99997578200763/100000000000000) (24998789100211/25000000000000) (49997578200763/50000000000000) (123027960913/12500000000000) (196844737471/20000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(20641/4194304) = (20641/2097152) by norm_num] at h4
  have h5 := trig_dbl (20641/2097152) (24998789100211/25000000000000) (49997578200763/50000000000000) (123027960913/12500000000000) (196844737471/20000000000000) (24997578259073/25000000000000) (99990313037657/100000000000000) (12497578259073/12500000000000) (49990313037657/50000000000000) (1968352030907/100000000000000) (1968352031023/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(20641/2097152) = (20641/1048576) by norm_num] at h5
  have h6 := trig_dbl (20641/1048576) (12497578259073/12500000000000) (49990313037657/50000000000000) (1968352030907/100000000000000) (1968352031023/100000000000000) (49980627949329/50000000000000) (49980627952059/50000000000000) (24980627949329/25000000000000) (24980627952059/25000000000000) (1967970683813/50000000000000) (1967970683983/50000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(20641/1048576) = (20641/524288) by norm_num] at h6
  have h7 := trig_dbl (20641/524288) (24980627949329/25000000000000) (24980627952059/25000000000000) (1967970683813/50000000000000) (1967970683983/50000000000000) (99845083638847/100000000000000) (99845083660671/100000000000000) (49845083638847/50000000000000) (49845083660671/50000000000000) (7865782954803/100000000000000) (7865782956343/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(20641/524288) = (20641/262144) by norm_num] at h7
  have h8 := trig_dbl (20641/262144) (49845083638847/50000000000000) (49845083660671/50000000000000) (7865782954803/100000000000000) (7865782956343/100000000000000) (49690647259273/50000000000000) (24845323651393/25000000000000) (24690647259273/25000000000000) (12345323651393/12500000000000) (7841412185343/50000000000000) (980176523789/6250000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(20641/262144) = (20641/131072) by norm_num] at h8
  have h9 := trig_dbl (20641/131072) (24690647259273/25000000000000) (12345323651393/12500000000000) (7841412185343/50000000000000) (980176523789/6250000000000) (19508097986619/20000000000000) (24385122569223/25000000000000) (9508097986619/10000000000000) (11885122569223/12500000000000) (30977526765259/100000000000000) (15488763419741/50000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(20641/131072) = (20641/65536) by norm_num] at h9
  have h10 := trig_dbl (20641/65536) (9508097986619/10000000000000) (11885122569223/12500000000000) (30977526765259/100000000000000) (15488763419741/50000000000000) (22600981830787/25000000000000) (90403928630691/100000000000000) (10100981830787/12500000000000) (40403928630691/50000000000000) (58907471973439/100000000000000) (58907472540583/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(20641/65536) = (20641/32768) by norm_num] at h10
  have h11 := trig_dbl (20641/32768) (10100981830787/12500000000000) (40403928630691/50000000000000) (58907471973439/100000000000000) (58907472540583/100000000000000) (65299093725369/100000000000000) (65299097951759/100000000000000) (15299093725369/50000000000000) (15299097951759/50000000000000) (5950233041013/6250000000000) (19040746530753/20000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(20641/32768) = (20641/16384) by norm_num] at h11
  have h12 := trig_dbl (20641/16384) (15299093725369/50000000000000) (15299097951759/50000000000000) (5950233041013/6250000000000) (19040746530753/20000000000000) (1872498150541/20000000000000) (9362495925501/100000000000000) (-8127501849459/10000000000000) (-40637504074499/50000000000000) (14565307677159/25000000000000) (29130624624861/50000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(20641/16384) = (20641/8192) by norm_num] at h12
  have h13 := trig_dbl (20641/8192) (-8127501849459/10000000000000) (-40637504074499/50000000000000) (14565307677159/25000000000000) (29130624624861/50000000000000) (16514067374049/25000000000000) (25803236841/39062500000) (4014067374049/12500000000000) (6271986841/19531250000) (-47351841102891/50000000000000) (-947036400123/1000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(20641/8192) = (20641/4096) by norm_num] at h13
  have h14 := trig_dbl (20641/4096) (4014067374049/12500000000000) (6271986841/19531250000) (-47351841102891/50000000000000) (-947036400123/1000000000000) (5156075802689/50000000000000) (206243464131/2000000000000) (-19843924197311/25000000000000) (-793756535869/1000000000000) (-12164715491101/20000000000000) (-7602935831541/12500000000000) h13.1 h13.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(20641/4096) = (20641/2048) by norm_num] at h14
  have h15 := trig_dbl (20641/2048) (-19843924197311/25000000000000) (-793756535869/1000000000000) (-12164715491101/20000000000000) (-7602935831541/12500000000000) (2520197752939/4000000000000) (63005012407781/100000000000000) (520197752939/2000000000000) (13005012407781/50000000000000) (24139520032313/25000000000000) (48279138417453/50000000000000) h14.1 h14.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(20641/2048) = (20641/1024) by norm_num] at h15
  exact h15

theorem cs8_0_65 : ((-3580989651351/12500000000000) ≤ Real.cos (2085/256) ∧ Real.cos (2085/256) ≤ (-3580983071571/12500000000000)) ∧ ((23952154202391/25000000000000) ≤ Real.sin (2085/256) ∧ Real.sin (2085/256) ≤ (47904345716307/50000000000000)) := by
  have h0 := trig_base (2085/4194304) (99999987644443/100000000000000) (24999996911111/25000000000000) (9942054339/20000000000000) (3106891981/6250000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (2085/4194304) (99999987644443/100000000000000) (24999996911111/25000000000000) (9942054339/20000000000000) (3106891981/6250000000000) (99999975288887/100000000000000) (9999997528889/10000000000000) (49999975288887/50000000000000) (4999997528889/5000000000000) (49710265553/50000000000000) (99420531109/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2085/4194304) = (2085/2097152) by norm_num] at h1
  have h2 := trig_dbl (2085/2097152) (49999975288887/50000000000000) (4999997528889/5000000000000) (49710265553/50000000000000) (99420531109/100000000000000) (24999975288893/25000000000000) (19999980231117/20000000000000) (12499975288893/12500000000000) (9999980231117/10000000000000) (9942048197/5000000000000) (198840963947/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2085/2097152) = (2085/1048576) by norm_num] at h2
  have h3 := trig_dbl (2085/1048576) (12499975288893/12500000000000) (9999980231117/10000000000000) (9942048197/5000000000000) (198840963947/100000000000000) (49999802311339/50000000000000) (99999604622731/100000000000000) (24999802311339/25000000000000) (49999604622731/50000000000000) (397681141707/100000000000000) (198840570861/50000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2085/1048576) = (2085/524288) by norm_num] at h3
  have h4 := trig_dbl (2085/524288) (24999802311339/25000000000000) (49999604622731/50000000000000) (397681141707/100000000000000) (198840570861/50000000000000) (24999604624241/25000000000000) (99998418497177/100000000000000) (12499604624241/12500000000000) (49998418497177/50000000000000) (795355994049/100000000000000) (795355994081/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2085/524288) = (2085/262144) by norm_num] at h4
  have h5 := trig_dbl (2085/262144) (12499604624241/12500000000000) (49998418497177/50000000000000) (795355994049/100000000000000) (795355994081/100000000000000) (49996837043951/50000000000000) (19998734817751/20000000000000) (24996837043951/25000000000000) (9998734817751/10000000000000) (1590661673781/100000000000000) (1590661673853/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2085/262144) = (2085/131072) by norm_num] at h5
  have h6 := trig_dbl (2085/131072) (24996837043951/25000000000000) (9998734817751/10000000000000) (1590661673781/100000000000000) (1590661673853/100000000000000) (49987348976147/50000000000000) (99974697955707/100000000000000) (24987348976147/25000000000000) (49974697955707/50000000000000) (795230213031/25000000000000) (795230213081/25000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2085/131072) = (2085/65536) by norm_num] at h6
  have h7 := trig_dbl (2085/65536) (24987348976147/25000000000000) (49974697955707/50000000000000) (795230213031/25000000000000) (795230213081/25000000000000) (2497470435423/2500000000000) (49949408715283/50000000000000) (1247470435423/1250000000000) (24949408715283/25000000000000) (3179311175901/50000000000000) (6358622352637/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2085/65536) = (2085/32768) by norm_num] at h7
  have h8 := trig_dbl (2085/32768) (1247470435423/1250000000000) (24949408715283/25000000000000) (3179311175901/50000000000000) (6358622352637/100000000000000) (24898919796071/25000000000000) (99595679238759/100000000000000) (12398919796071/12500000000000) (49595679238759/50000000000000) (3172877357557/25000000000000) (6345754717683/50000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2085/32768) = (2085/16384) by norm_num] at h8
  have h9 := trig_dbl (2085/16384) (12398919796071/12500000000000) (49595679238759/50000000000000) (3172877357557/25000000000000) (6345754717683/50000000000000) (768666060547/781250000000) (19677851193231/20000000000000) (378041060547/390625000000) (9677851193231/10000000000000) (6294440300659/25000000000000) (6294440310121/25000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2085/16384) = (2085/8192) by norm_num] at h9
  have h10 := trig_dbl (2085/8192) (378041060547/390625000000) (9677851193231/10000000000000) (6294440300659/25000000000000) (6294440310121/25000000000000) (46830401440809/50000000000000) (93660803718323/100000000000000) (21830401440809/25000000000000) (43660803718323/50000000000000) (48733325041887/100000000000000) (48733325332821/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2085/8192) = (2085/4096) by norm_num] at h10
  have h11 := trig_dbl (2085/4096) (21830401440809/25000000000000) (43660803718323/50000000000000) (48733325041887/100000000000000) (48733325332821/100000000000000) (762506283307/1000000000000) (38125315626599/50000000000000) (262506283307/500000000000) (13125315626599/25000000000000) (17021888787357/20000000000000) (851094460759/1000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2085/4096) = (2085/2048) by norm_num] at h11
  have h12 := trig_dbl (2085/2048) (262506283307/500000000000) (13125315626599/25000000000000) (17021888787357/20000000000000) (851094460759/1000000000000) (27563819510261/100000000000000) (3445478205957/12500000000000) (-22436180489739/50000000000000) (-2804521794043/6250000000000) (89367055208683/100000000000000) (1396360428189/1562500000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2085/2048) = (2085/1024) by norm_num] at h12
  have h13 := trig_dbl (2085/1024) (-22436180489739/50000000000000) (-2804521794043/6250000000000) (89367055208683/100000000000000) (1396360428189/1562500000000) (20135276782751/100000000000000) (10067643899363/50000000000000) (-29864723217249/50000000000000) (-14932356100637/25000000000000) (-80202226164679/100000000000000) (-40101096640351/50000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2085/1024) = (2085/512) by norm_num] at h13
  have h14 := trig_dbl (2085/512) (-29864723217249/50000000000000) (-14932356100637/25000000000000) (-80202226164679/100000000000000) (-40101096640351/50000000000000) (8919010348649/25000000000000) (8919016928429/25000000000000) (-3580989651351/12500000000000) (-3580983071571/12500000000000) (23952154202391/25000000000000) (47904345716307/50000000000000) h13.1 h13.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2085/512) = (2085/256) by norm_num] at h14
  exact h14

theorem cs8_0_66 : ((9419778720477/10000000000000) ≤ Real.cos (26437/2048) ∧ Real.cos (26437/2048) ≤ (47098913381563/50000000000000)) ∧ ((524490306827/1562500000000) ≤ Real.sin (26437/2048) ∧ Real.sin (26437/2048) ≤ (16783751335793/50000000000000)) := by
  have h0 := trig_base (26437/33554432) (49999984480969/50000000000000) (99999968961943/100000000000000) (39394195771/50000000000000) (78788391547/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (26437/33554432) (49999984480969/50000000000000) (99999968961943/100000000000000) (39394195771/50000000000000) (78788391547/100000000000000) (19999987584777/20000000000000) (12499992240487/12500000000000) (9999987584777/10000000000000) (6249992240487/6250000000000) (6303069367/4000000000000) (78788367093/50000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(26437/33554432) = (26437/16777216) by norm_num] at h1
  have h2 := trig_dbl (26437/16777216) (9999987584777/10000000000000) (6249992240487/6250000000000) (6303069367/4000000000000) (78788367093/50000000000000) (49999875847847/50000000000000) (99999751695739/100000000000000) (24999875847847/25000000000000) (49999751695739/50000000000000) (315153077079/100000000000000) (315153077103/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(26437/16777216) = (26437/8388608) by norm_num] at h2
  have h3 := trig_dbl (26437/8388608) (24999875847847/25000000000000) (49999751695739/50000000000000) (315153077079/100000000000000) (315153077103/100000000000000) (49999503392621/50000000000000) (99999006785423/100000000000000) (24999503392621/25000000000000) (49999006785423/50000000000000) (630303024003/100000000000000) (157575756013/25000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(26437/8388608) = (26437/4194304) by norm_num] at h3
  have h4 := trig_dbl (26437/4194304) (24999503392621/25000000000000) (49999006785423/50000000000000) (630303024003/100000000000000) (157575756013/25000000000000) (99996027180427/100000000000000) (3124875849411/3125000000000) (49996027180427/50000000000000) (1562375849411/1562500000000) (252116201391/20000000000000) (630290503529/50000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(26437/4194304) = (26437/2097152) by norm_num] at h4
  have h5 := trig_dbl (26437/2097152) (49996027180427/50000000000000) (1562375849411/1562500000000) (252116201391/20000000000000) (630290503529/50000000000000) (99984109353039/100000000000000) (4999205467797/5000000000000) (49984109353039/50000000000000) (2499205467797/2500000000000) (1260480845737/50000000000000) (2520961691717/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(26437/2097152) = (26437/1048576) by norm_num] at h5
  have h6 := trig_dbl (26437/1048576) (49984109353039/50000000000000) (2499205467797/2500000000000) (1260480845737/50000000000000) (2520961691717/100000000000000) (49968223756331/50000000000000) (99936447524263/100000000000000) (24968223756331/25000000000000) (49936447524263/50000000000000) (2520160497229/50000000000000) (5040320995237/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(26437/1048576) = (26437/524288) by norm_num] at h6
  have h7 := trig_dbl (26437/524288) (24968223756331/25000000000000) (49936447524263/50000000000000) (2520160497229/50000000000000) (5040320995237/100000000000000) (99745951607393/100000000000000) (99745951653739/100000000000000) (49745951607393/50000000000000) (49745951653739/50000000000000) (2516957247867/25000000000000) (2516957248841/25000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(26437/524288) = (26437/262144) by norm_num] at h7
  have h8 := trig_dbl (26437/262144) (49745951607393/50000000000000) (49745951653739/50000000000000) (2516957247867/25000000000000) (2516957248841/25000000000000) (98986388053003/100000000000000) (49493194118723/50000000000000) (48986388053003/50000000000000) (24493194118723/25000000000000) (20033349352043/100000000000000) (1001667468923/5000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(26437/262144) = (26437/131072) by norm_num] at h8
  have h9 := trig_dbl (26437/131072) (48986388053003/50000000000000) (24493194118723/25000000000000) (20033349352043/100000000000000) (1001667468923/5000000000000) (3839465943167/4000000000000) (11998331162749/12500000000000) (1839465943167/2000000000000) (5748331162749/6250000000000) (19627228507211/50000000000000) (19627228606993/50000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(26437/131072) = (26437/65536) by norm_num] at h9
  have h10 := trig_dbl (26437/65536) (1839465943167/2000000000000) (5748331162749/6250000000000) (19627228507211/50000000000000) (19627228606993/50000000000000) (84590873901781/100000000000000) (84590876560977/100000000000000) (34590873901781/50000000000000) (34590876560977/50000000000000) (36103618397771/50000000000000) (14441447659517/20000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(26437/65536) = (26437/32768) by norm_num] at h10
  have h11 := trig_dbl (26437/32768) (34590873901781/50000000000000) (34590876560977/50000000000000) (36103618397771/50000000000000) (14441447659517/20000000000000) (11965285572889/25000000000000) (4786114965027/10000000000000) (-534714427111/12500000000000) (-213885034973/5000000000000) (799267655293/800000000000) (99908466670433/100000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(26437/32768) = (26437/16384) by norm_num] at h11
  have h12 := trig_dbl (26437/16384) (-534714427111/12500000000000) (-213885034973/5000000000000) (799267655293/800000000000) (99908466670433/100000000000000) (182987232741/100000000000000) (182988491879/100000000000000) (-49817012767259/50000000000000) (-49817011508121/50000000000000) (-2136899940769/25000000000000) (-66777886877/781250000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(26437/16384) = (26437/8192) by norm_num] at h12
  have h13 := trig_dbl (26437/8192) (-49817012767259/50000000000000) (-49817011508121/50000000000000) (-2136899940769/25000000000000) (-66777886877/781250000000) (9926938542401/10000000000000) (9926939044213/10000000000000) (4926938542401/5000000000000) (4926939044213/5000000000000) (8516287383141/50000000000000) (2129079432633/12500000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(26437/8192) = (26437/4096) by norm_num] at h13
  have h14 := trig_dbl (26437/4096) (4926938542401/5000000000000) (4926939044213/5000000000000) (8516287383141/50000000000000) (2129079432633/12500000000000) (19419778720477/20000000000000) (97098913381563/100000000000000) (9419778720477/10000000000000) (47098913381563/50000000000000) (524490306827/1562500000000) (16783751335793/50000000000000) h13.1 h13.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(26437/4096) = (26437/2048) by norm_num] at h14
  exact h14

theorem cs8_0_67 : ((-41792998554319/50000000000000) ≤ Real.cos (2085/128) ∧ Real.cos (2085/128) ≤ (-20896484197413/25000000000000)) ∧ ((-13723597301187/25000000000000) ≤ Real.sin (2085/128) ∧ Real.sin (2085/128) ≤ (-54894245584909/100000000000000)) := by
  have h := trig_dbl (2085/256) (-3580989651351/12500000000000) (-3580983071571/12500000000000) (23952154202391/25000000000000) (47904345716307/50000000000000) (8207001445681/100000000000000) (4103515802587/50000000000000) (-41792998554319/50000000000000) (-20896484197413/25000000000000) (-13723597301187/25000000000000) (-54894245584909/100000000000000) cs8_0_65.1 cs8_0_65.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2085/256) = (2085/128) by norm_num] at h
  exact h

theorem cs8_0_68 : ((12476495692879/12500000000000) ≤ Real.cos (77459/4096) ∧ Real.cos (77459/4096) ≤ (24952993706031/25000000000000)) ∧ ((3064704727693/50000000000000) ≤ Real.sin (77459/4096) ∧ Real.sin (77459/4096) ≤ (191548866239/3125000000000)) := by
  have h0 := trig_base (77459/134217728) (4999999167347/5000000000000) (49999991673471/50000000000000) (57711449041/100000000000000) (57711449043/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (77459/134217728) (4999999167347/5000000000000) (49999991673471/50000000000000) (57711449041/100000000000000) (57711449043/100000000000000) (49999983346941/50000000000000) (99999966693887/100000000000000) (24999983346941/25000000000000) (49999966693887/50000000000000) (5771143943/5000000000000) (23084575773/20000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(77459/134217728) = (77459/67108864) by norm_num] at h1
  have h2 := trig_dbl (77459/67108864) (24999983346941/25000000000000) (49999966693887/50000000000000) (5771143943/5000000000000) (23084575773/20000000000000) (24999966693893/25000000000000) (99999866775593/100000000000000) (12499966693893/12500000000000) (49999866775593/50000000000000) (57711400987/25000000000000) (230845603959/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(77459/67108864) = (77459/33554432) by norm_num] at h2
  have h3 := trig_dbl (77459/33554432) (12499966693893/12500000000000) (49999866775593/50000000000000) (57711400987/25000000000000) (230845603959/100000000000000) (99999467102997/100000000000000) (49999733551541/50000000000000) (49999467102997/50000000000000) (24999733551541/25000000000000) (18467599109/4000000000000) (115422494437/25000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(77459/33554432) = (77459/16777216) by norm_num] at h3
  have h4 := trig_dbl (77459/16777216) (49999467102997/50000000000000) (24999733551541/25000000000000) (18467599109/4000000000000) (115422494437/25000000000000) (99997868423347/100000000000000) (12499733552961/12500000000000) (49997868423347/50000000000000) (6249733552961/6250000000000) (923370114121/100000000000000) (92337011417/10000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(77459/16777216) = (77459/8388608) by norm_num] at h4
  have h5 := trig_dbl (77459/8388608) (49997868423347/50000000000000) (6249733552961/6250000000000) (923370114121/100000000000000) (92337011417/10000000000000) (24997868468783/25000000000000) (99991473876497/100000000000000) (12497868468783/12500000000000) (49991473876497/50000000000000) (923330749437/50000000000000) (923330749493/50000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(77459/8388608) = (77459/4194304) by norm_num] at h5
  have h6 := trig_dbl (77459/4194304) (12497868468783/12500000000000) (49991473876497/50000000000000) (923330749437/50000000000000) (923330749493/50000000000000) (156196716263/156250000000) (4998294920689/5000000000000) (78071716263/78125000000) (2498294920689/2500000000000) (1846346601543/50000000000000) (923173300853/25000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(77459/4194304) = (77459/2097152) by norm_num] at h6
  have h7 := trig_dbl (77459/2097152) (78071716263/78125000000) (2498294920689/2500000000000) (1846346601543/50000000000000) (923173300853/25000000000000) (49931820075011/50000000000000) (12482955021481/12500000000000) (24931820075011/25000000000000) (6232955021481/6250000000000) (7380349337539/100000000000000) (3690174669499/50000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(77459/2097152) = (77459/1048576) by norm_num] at h7
  have h8 := trig_dbl (77459/1048576) (24931820075011/25000000000000) (6232955021481/6250000000000) (7380349337539/100000000000000) (3690174669499/50000000000000) (19891060872087/20000000000000) (49727652223751/50000000000000) (9891060872087/10000000000000) (24727652223751/25000000000000) (14720443341939/100000000000000) (7360221675647/50000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(77459/1048576) = (77459/524288) by norm_num] at h8
  have h9 := trig_dbl (77459/524288) (9891060872087/10000000000000) (24727652223751/25000000000000) (14720443341939/100000000000000) (7360221675647/50000000000000) (9783308517533/10000000000000) (19566617103961/20000000000000) (4783308517533/5000000000000) (9566617103961/10000000000000) (5824032046369/20000000000000) (29120160301619/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(77459/524288) = (77459/262144) by norm_num] at h9
  have h10 := trig_dbl (77459/262144) (4783308517533/5000000000000) (9566617103961/10000000000000) (5824032046369/20000000000000) (29120160301619/100000000000000) (45760080747807/50000000000000) (457600814069/500000000000) (20760080747807/25000000000000) (207600814069/250000000000) (55716284187563/100000000000000) (55716284722311/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(77459/262144) = (77459/131072) by norm_num] at h10
  have h11 := trig_dbl (77459/131072) (20760080747807/25000000000000) (207600814069/250000000000) (55716284187563/100000000000000) (55716284722311/100000000000000) (34478476212437/50000000000000) (68956956803379/100000000000000) (9478476212437/25000000000000) (18956956803379/50000000000000) (740271717569/800000000000) (2891686516313/3125000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(77459/131072) = (77459/65536) by norm_num] at h11
  have h12 := trig_dbl (77459/65536) (9478476212437/25000000000000) (18956956803379/50000000000000) (740271717569/800000000000) (2891686516313/3125000000000) (14374641809557/100000000000000) (898415528113/6250000000000) (-35625358190443/50000000000000) (-2226584471887/3125000000000) (8770809832147/12500000000000) (17541624441171/25000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(77459/65536) = (77459/32768) by norm_num] at h12
  have h13 := trig_dbl (77459/32768) (-35625358190443/50000000000000) (-2226584471887/3125000000000) (8770809832147/12500000000000) (17541624441171/25000000000000) (5076662692299/10000000000000) (10153329169579/20000000000000) (76662692299/5000000000000) (153329169579/10000000000000) (-12498533079179/12500000000000) (-99988218768037/100000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(77459/32768) = (77459/16384) by norm_num] at h13
  have h14 := trig_dbl (77459/16384) (76662692299/5000000000000) (153329169579/10000000000000) (-12498533079179/12500000000000) (-99988218768037/100000000000000) (11754336781/50000000000000) (5877458561/25000000000000) (-24988245663219/25000000000000) (-12494122541439/12500000000000) (-1533111758389/50000000000000) (-122645856783/4000000000000) h13.1 h13.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(77459/16384) = (77459/8192) by norm_num] at h14
  have h15 := trig_dbl (77459/8192) (-24988245663219/25000000000000) (-12494122541439/12500000000000) (-1533111758389/50000000000000) (-122645856783/4000000000000) (24976495692879/25000000000000) (49952993706031/50000000000000) (12476495692879/12500000000000) (24952993706031/25000000000000) (3064704727693/50000000000000) (191548866239/3125000000000) h14.1 h14.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(77459/8192) = (77459/4096) by norm_num] at h15
  exact h15

theorem cs8_0_69 : ((-739328423991/1250000000000) ≤ Real.cos (43117/2048) ∧ Real.cos (43117/2048) ≤ (-29573061552937/50000000000000)) ∧ ((40316578119949/50000000000000) ≤ Real.sin (43117/2048) ∧ Real.sin (43117/2048) ≤ (20158354464677/25000000000000)) := by
  have h0 := trig_base (43117/67108864) (6249998710007/6250000000000) (19999995872023/20000000000000) (32124666149/50000000000000) (64249332301/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (43117/67108864) (6249998710007/6250000000000) (19999995872023/20000000000000) (32124666149/50000000000000) (64249332301/100000000000000) (24999989680057/25000000000000) (19999991744047/20000000000000) (12499989680057/12500000000000) (9999991744047/10000000000000) (64249319037/50000000000000) (128498638081/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(43117/67108864) = (43117/33554432) by norm_num] at h1
  have h2 := trig_dbl (43117/33554432) (12499989680057/12500000000000) (9999991744047/10000000000000) (64249319037/50000000000000) (128498638081/100000000000000) (4999991744049/5000000000000) (99999834881009/100000000000000) (2499991744049/2500000000000) (49999834881009/50000000000000) (64249265993/25000000000000) (256997063987/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(43117/33554432) = (43117/16777216) by norm_num] at h2
  have h3 := trig_dbl (43117/16777216) (2499991744049/2500000000000) (49999834881009/50000000000000) (64249265993/25000000000000) (256997063987/100000000000000) (9999933952501/10000000000000) (99999339525127/100000000000000) (4999933952501/5000000000000) (49999339525127/50000000000000) (513992430539/100000000000000) (513992430571/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(43117/16777216) = (43117/8388608) by norm_num] at h3
  have h4 := trig_dbl (43117/8388608) (4999933952501/5000000000000) (49999339525127/50000000000000) (513992430539/100000000000000) (513992430571/100000000000000) (99997358117489/100000000000000) (49998679058979/50000000000000) (49997358117489/50000000000000) (24998679058979/25000000000000) (128496410239/12500000000000) (1027971281979/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(43117/8388608) = (43117/4194304) by norm_num] at h4
  have h5 := trig_dbl (43117/4194304) (49997358117489/50000000000000) (24998679058979/25000000000000) (128496410239/12500000000000) (1027971281979/100000000000000) (99989432749137/100000000000000) (49994716375507/50000000000000) (49989432749137/50000000000000) (24994716375507/25000000000000) (2055833932649/100000000000000) (513958483201/25000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(43117/4194304) = (43117/2097152) by norm_num] at h5
  have h6 := trig_dbl (43117/2097152) (49989432749137/50000000000000) (24994716375507/25000000000000) (2055833932649/100000000000000) (513958483201/25000000000000) (99957735463219/100000000000000) (99957735470727/100000000000000) (49957735463219/50000000000000) (49957735470727/50000000000000) (2055399442391/50000000000000) (4110798885247/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(43117/2097152) = (43117/1048576) by norm_num] at h6
  have h7 := trig_dbl (43117/1048576) (49957735463219/50000000000000) (49957735470727/50000000000000) (2055399442391/50000000000000) (4110798885247/100000000000000) (49915506652259/50000000000000) (49915506667263/50000000000000) (24915506652259/25000000000000) (24915506667263/25000000000000) (8214648129137/100000000000000) (4107324065651/50000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(43117/1048576) = (43117/524288) by norm_num] at h7
  have h8 := trig_dbl (43117/524288) (24915506652259/25000000000000) (24915506667263/25000000000000) (8214648129137/100000000000000) (4107324065651/50000000000000) (99325195478201/100000000000000) (99325195597829/100000000000000) (49325195478201/50000000000000) (49325195597829/50000000000000) (8186884804299/50000000000000) (8186884811387/50000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(43117/524288) = (43117/262144) by norm_num] at h8
  have h9 := trig_dbl (43117/262144) (49325195478201/50000000000000) (49325195597829/50000000000000) (8186884804299/50000000000000) (8186884811387/50000000000000) (97318996358509/100000000000000) (24329749207641/25000000000000) (47318996358509/50000000000000) (11829749207641/12500000000000) (8076393866591/25000000000000) (6461115114537/20000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(43117/262144) = (43117/131072) by norm_num] at h9
  have h10 := trig_dbl (43117/131072) (47318996358509/50000000000000) (11829749207641/12500000000000) (8076393866591/25000000000000) (6461115114537/20000000000000) (89563496655063/100000000000000) (44781749221019/50000000000000) (39563496655063/50000000000000) (19781749221019/25000000000000) (3821668519631/6250000000000) (30573348562669/50000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(43117/131072) = (43117/65536) by norm_num] at h10
  have h11 := trig_dbl (43117/65536) (39563496655063/50000000000000) (19781749221019/25000000000000) (3821668519631/6250000000000) (30573348562669/50000000000000) (62610810703007/100000000000000) (31305408179463/50000000000000) (12610810703007/50000000000000) (6305408179463/25000000000000) (19353416920727/20000000000000) (24191772564541/25000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(43117/65536) = (43117/32768) by norm_num] at h11
  have h12 := trig_dbl (43117/32768) (12610810703007/50000000000000) (6305408179463/25000000000000) (19353416920727/20000000000000) (24191772564541/25000000000000) (6361301863483/100000000000000) (6361307569543/100000000000000) (-43638698136517/50000000000000) (-43638692430457/50000000000000) (12203113862183/25000000000000) (48812480193333/100000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(43117/32768) = (43117/16384) by norm_num] at h12
  have h13 := trig_dbl (43117/16384) (-43638698136517/50000000000000) (-43638692430457/50000000000000) (12203113862183/25000000000000) (48812480193333/100000000000000) (76173419081601/100000000000000) (76173439002003/100000000000000) (26173419081601/50000000000000) (26173439002003/50000000000000) (-85204523538063/100000000000000) (-10650558650513/12500000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(43117/16384) = (43117/8192) by norm_num] at h13
  have h14 := trig_dbl (43117/8192) (26173419081601/50000000000000) (26173439002003/50000000000000) (-85204523538063/100000000000000) (-10650558650513/12500000000000) (6850478664211/25000000000000) (27401956367663/100000000000000) (-5649521335789/12500000000000) (-22598043632337/50000000000000) (-89203815980729/100000000000000) (-3568147648167/4000000000000) h13.1 h13.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(43117/8192) = (43117/4096) by norm_num] at h14
  have h15 := trig_dbl (43117/4096) (-5649521335789/12500000000000) (-22598043632337/50000000000000) (-89203815980729/100000000000000) (-3568147648167/4000000000000) (510671576009/2500000000000) (20426938447063/100000000000000) (-739328423991/1250000000000) (-29573061552937/50000000000000) (40316578119949/50000000000000) (20158354464677/25000000000000) h14.1 h14.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(43117/4096) = (43117/2048) by norm_num] at h15
  exact h15

theorem rcb8_0_b0 (s : ℂ) (h1 : (1/2) ≤ s.re) (h2 : s.re ≤ (5/8)) (h3 : (10) ≤ s.im) (h4 : s.im ≤ (41/4)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 32 40 (10131559/15625000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (10) (41/4) (14373/2048) (1733843939/20000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (14373/2048) _ _ _ _ (1733843939/20000000000) cs8_0_0.1 cs8_0_0.2 hx2.1 hx2.2
  have t2 := tproj_lb (541/6250) (498073/500000) 2 (s.re - 1) s.im s.re s.im (10131559/15625000) (707106783/1000000000) _ _ _ _ (495909/50000) (20356073/2000000) (4956619/4000000) (1385313/1000000) (3249284489477/500000000000) (361713278901/500000000000) (585360591027/125000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 32 40 (503267881/1000000000) (577350271/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (10) (41/4) (22781/2048) (549649093/4000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (22781/2048) _ _ _ _ (549649093/4000000000) cs8_0_1.1 cs8_0_1.2 hx3.1 hx3.2
  have t3 := tproj_lb (541/6250) (498073/500000) 3 (s.re - 1) s.im s.re s.im (503267881/1000000000) (577350271/1000000000) _ _ _ _ (495909/50000) (20356073/2000000) (4956619/4000000) (1385313/1000000) (-99750732491/1000000000000) (-1564346658317/1000000000000) (-480383539777/500000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ4 := rpowN_encl 4 (by norm_num) s.re 32 40 (210224103/500000000) (500000001/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx4 := phase_boundN 4 (6931471803/5000000000) (108304247/78125000) log4_encl s.im (10) (41/4) (14373/1024) (1733843939/10000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc4 := trig_shift (s.im * Real.log ((4:ℕ):ℝ)) (14373/1024) _ _ _ _ (1733843939/10000000000) cs8_0_2.1 cs8_0_2.2 hx4.1 hx4.2
  have t4 := tproj_lb (541/6250) (498073/500000) 4 (s.re - 1) s.im s.re s.im (210224103/500000000) (500000001/1000000000) _ _ _ _ (495909/50000) (20356073/2000000) (4956619/4000000) (1385313/1000000) (-738144159947/1000000000000) (508992139759/500000000000) (1470728453/12500000000) hρ4 (by norm_num) hc4.1 hc4.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ5 := rpowN_encl 5 (by norm_num) s.re 32 40 (182857909/500000000) (447213597/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx5 := phase_boundN 5 (8047189559/5000000000) (16094379131/10000000000) log5n_encl s.im (10) (41/4) (66747/4096) (1610201431/8000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc5 := trig_shift (s.im * Real.log ((5:ℕ):ℝ)) (66747/4096) _ _ _ _ (1610201431/8000000000) cs8_0_3.1 cs8_0_3.2 hx5.1 hx5.2
  have t5 := tproj_lb (541/6250) (498073/500000) 5 (s.re - 1) s.im s.re s.im (182857909/500000000) (447213597/1000000000) _ _ _ _ (495909/50000) (20356073/2000000) (4956619/4000000) (1385313/1000000) (-5259492780883/500000000000) (-1046904451261/1000000000000) (-5172423275233/1000000000000) hρ5 (by norm_num) hc5.1 hc5.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ6 := rpowN_encl 6 (by norm_num) s.re 32 40 (326328847/1000000000) (102062073/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx6 := phase_boundN 6 (8958797343/5000000000) (8958797349/5000000000) log6_encl s.im (10) (41/4) (18577/1024) (448013753/2000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc6 := trig_shift (s.im * Real.log ((6:ℕ):ℝ)) (18577/1024) _ _ _ _ (448013753/2000000000) cs8_0_4.1 cs8_0_4.2 hx6.1 hx6.2
  have t6 := tproj_lb (541/6250) (498073/500000) 6 ((s.re - 1)/2 + 6) (s.im/2) s.re s.im (326328847/1000000000) (102062073/250000000) _ _ _ _ (109569/20000) (22433513/4000000) (-42858389/8000000) (-10568439/2000000) (1467366190663/500000000000) (90100772163/40000000000) (338549972319/200000000000) hρ6 (by norm_num) hc6.1 hc6.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN 5 s (by linarith) hs1 (541/6250) (498073/500000) (321196328477/31250000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3, t4, t5, t6]
  · exact K_box 6 (by norm_num) s.re s.im (1/2) (5/8) (41/4) (102062073/250000000) (321196328477/31250000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ6.2 (by norm_num)

theorem rcb8_0_b1 (s : ℂ) (h1 : (1/2) ≤ s.re) (h2 : s.re ≤ (5/8)) (h3 : (41/4) ≤ s.im) (h4 : s.im ≤ (21/2)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 32 40 (10131559/15625000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (41/4) (21/2) (1841/256) (3465906077/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (1841/256) _ _ _ _ (3465906077/40000000000) cs8_0_5.1 cs8_0_5.2 hx2.1 hx2.2
  have t2 := tproj_lb (154787/1000000) (493923/500000) 2 (s.re - 1) s.im s.re s.im (10131559/15625000) (707106783/1000000000) _ _ _ _ (2512007/250000) (82514703/8000000) (1957009/1000000) (4238373/2000000) (5310395355061/1000000000000) (686677888631/500000000000) (216693820603/50000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 32 40 (503267881/1000000000) (577350271/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (41/4) (21/2) (46687/4096) (1374174043/10000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (46687/4096) _ _ _ _ (1374174043/10000000000) cs8_0_6.1 cs8_0_6.2 hx3.1 hx3.2
  have t3 := tproj_lb (154787/1000000) (493923/500000) 3 (s.re - 1) s.im s.re s.im (503267881/1000000000) (577350271/1000000000) _ _ _ _ (2512007/250000) (82514703/8000000) (1957009/1000000) (4238373/2000000) (639084188367/250000000000) (-280118235539/125000000000) (79363047203/500000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ4 := rpowN_encl 4 (by norm_num) s.re 32 40 (210224103/500000000) (500000001/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx4 := phase_boundN 4 (6931471803/5000000000) (108304247/78125000) log4_encl s.im (41/4) (21/2) (1841/128) (3465906077/20000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc4 := trig_shift (s.im * Real.log ((4:ℕ):ℝ)) (1841/128) _ _ _ _ (3465906077/20000000000) cs8_0_7.1 cs8_0_7.2 hx4.1 hx4.2
  have t4 := tproj_lb (154787/1000000) (493923/500000) 4 (s.re - 1) s.im s.re s.im (210224103/500000000) (500000001/1000000000) _ _ _ _ (2512007/250000) (82514703/8000000) (1957009/1000000) (4238373/2000000) (-1073926181683/250000000000) (389779503437/250000000000) (-1368293359229/1000000000000) hρ4 (by norm_num) hc4.1 hc4.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ5 := rpowN_encl 5 (by norm_num) s.re 32 40 (182857909/500000000) (447213597/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx5 := phase_boundN 5 (8047189559/5000000000) (16094379131/10000000000) log5n_encl s.im (41/4) (21/2) (68395/4096) (8050378037/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc5 := trig_shift (s.im * Real.log ((5:ℕ):ℝ)) (68395/4096) _ _ _ _ (8050378037/40000000000) cs8_0_8.1 cs8_0_8.2 hx5.1 hx5.2
  have t5 := tproj_lb (154787/1000000) (493923/500000) 5 (s.re - 1) s.im s.re s.im (182857909/500000000) (447213597/1000000000) _ _ _ _ (2512007/250000) (82514703/8000000) (1957009/1000000) (4238373/2000000) (-3867468306663/500000000000) (-2198244473959/1000000000000) (-2221126821849/500000000000) hρ5 (by norm_num) hc5.1 hc5.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ6 := rpowN_encl 6 (by norm_num) s.re 32 40 (326328847/1000000000) (102062073/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx6 := phase_boundN 6 (8958797343/5000000000) (8958797349/5000000000) log6_encl s.im (41/4) (21/2) (76143/4096) (8962602249/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc6 := trig_shift (s.im * Real.log ((6:ℕ):ℝ)) (76143/4096) _ _ _ _ (8962602249/40000000000) cs8_0_9.1 cs8_0_9.2 hx6.1 hx6.2
  have t6 := tproj_lb (154787/1000000) (493923/500000) 6 ((s.re - 1)/2 + 6) (s.im/2) s.re s.im (326328847/1000000000) (102062073/250000000) _ _ _ _ (186023/31250) (19474851/3200000) (-9897143/2000000) (-19469931/4000000) (2209465302621/500000000000) (160490779913/1000000000000) (23349957821/15625000000) hρ6 (by norm_num) hc6.1 hc6.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN 5 s (by linarith) hs1 (154787/1000000) (493923/500000) (10224480804083/1000000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3, t4, t5, t6]
  · exact K_box 6 (by norm_num) s.re s.im (1/2) (5/8) (21/2) (102062073/250000000) (10224480804083/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ6.2 (by norm_num)

theorem rcb8_0_b2 (s : ℂ) (h1 : (5/8) ≤ s.re) (h2 : s.re ≤ (3/4)) (h3 : (10) ≤ s.im) (h4 : s.im ≤ (21/2)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 40 48 (148650889/250000000) (648419779/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (10) (21/2) (29101/4096) (6932362811/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (29101/4096) _ _ _ _ (6932362811/40000000000) cs8_0_10.1 cs8_0_10.2 hx2.1 hx2.2
  have t2 := tproj_lb (63397/500000) (247957/250000) 2 (s.re - 1) s.im s.re s.im (148650889/250000000) (648419779/1000000000) _ _ _ _ (39482929/4000000) (20764991/2000000) (1515897/1000000) (681309/400000) (5012129977809/1000000000000) (847225380923/1000000000000) (3483993532169/1000000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 40 48 (54836417/125000000) (125816971/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (10) (21/2) (11531/1024) (274686847/1000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (11531/1024) _ _ _ _ (274686847/1000000000) cs8_0_11.1 cs8_0_11.2 hx3.1 hx3.2
  have t3 := tproj_lb (63397/500000) (247957/250000) 3 (s.re - 1) s.im s.re s.im (54836417/125000000) (125816971/250000000) _ _ _ _ (39482929/4000000) (20764991/2000000) (1515897/1000000) (681309/400000) (-26196907357/200000000000) (-131975513687/62500000000) (-564312455437/500000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ4 := rpowN_encl 4 (by norm_num) s.re 40 48 (353553389/1000000000) (420448209/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx4 := phase_boundN 4 (6931471803/5000000000) (108304247/78125000) log4_encl s.im (10) (21/2) (29101/2048) (6932362811/20000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc4 := trig_shift (s.im * Real.log ((4:ℕ):ℝ)) (29101/2048) _ _ _ _ (6932362811/20000000000) cs8_0_12.1 cs8_0_12.2 hx4.1 hx4.2
  have t4 := tproj_lb (63397/500000) (247957/250000) 4 (s.re - 1) s.im s.re s.im (353553389/1000000000) (420448209/1000000000) _ _ _ _ (39482929/4000000) (20764991/2000000) (1515897/1000000) (681309/400000) (-135900993467/31250000000) (9864973177/10000000000) (-282737501467/200000000000) hρ4 (by norm_num) hc4.1 hc4.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ5 := rpowN_encl 5 (by norm_num) s.re 40 48 (59813951/200000000) (365715821/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx5 := phase_boundN 5 (8047189559/5000000000) (16094379131/10000000000) log5n_encl s.im (10) (21/2) (67571/4096) (3219576431/8000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc5 := trig_shift (s.im * Real.log ((5:ℕ):ℝ)) (67571/4096) _ _ _ _ (3219576431/8000000000) cs8_0_13.1 cs8_0_13.2 hx5.1 hx5.2
  have t5 := tproj_lb (63397/500000) (247957/250000) 5 (s.re - 1) s.im s.re s.im (59813951/200000000) (365715821/1000000000) _ _ _ _ (39482929/4000000) (20764991/2000000) (1515897/1000000) (681309/400000) (-11494461267633/1000000000000) (-1894040599449/1000000000000) (-122409673807/25000000000) hρ5 (by norm_num) hc5.1 hc5.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ6 := rpowN_encl 6 (by norm_num) s.re 40 48 (260847429/1000000000) (6526577/20000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx6 := phase_boundN 6 (8958797343/5000000000) (8958797349/5000000000) log6_encl s.im (10) (21/2) (75225/4096) (17919836691/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc6 := trig_shift (s.im * Real.log ((6:ℕ):ℝ)) (75225/4096) _ _ _ _ (17919836691/40000000000) cs8_0_14.1 cs8_0_14.2 hx6.1 hx6.2
  have t6 := tproj_lb (63397/500000) (247957/250000) 6 ((s.re - 1)/2 + 6) (s.im/2) s.re s.im (260847429/1000000000) (6526577/20000000) _ _ _ _ (45569041/8000000) (23808047/4000000) (-10386039/2000000) (-20397327/4000000) (1244913609321/500000000000) (88702192209/1000000000000) (672602767421/1000000000000) hρ6 (by norm_num) hc6.1 hc6.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN 5 s (by linarith) hs1 (63397/500000) (247957/250000) (6588629179101/1000000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3, t4, t5, t6]
  · exact K_box 6 (by norm_num) s.re s.im (5/8) (3/4) (21/2) (6526577/20000000) (6588629179101/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ6.2 (by norm_num)

theorem rcb8_0_b3 (s : ℂ) (h1 : (1/2) ≤ s.re) (h2 : s.re ≤ (5/8)) (h3 : (21/2) ≤ s.im) (h4 : s.im ≤ (43/4)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 32 40 (10131559/15625000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (21/2) (43/4) (15083/2048) (433503503/5000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (15083/2048) _ _ _ _ (433503503/5000000000) cs8_0_15.1 cs8_0_15.2 hx2.1 hx2.2
  have t2 := tproj_lb (220857/1000000) (975203/1000000) 2 (s.re - 1) s.im s.re s.im (10131559/15625000) (707106783/1000000000) _ _ _ _ (10129203/1000000) (83204887/8000000) (21477597/8000000) (11447257/4000000) (1941008632599/500000000000) (534249403403/250000000000) (1951424139729/500000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 32 40 (503267881/1000000000) (577350271/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (21/2) (43/4) (11953/1024) (2748450707/20000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (11953/1024) _ _ _ _ (2748450707/20000000000) cs8_0_16.1 cs8_0_16.2 hx3.1 hx3.2
  have t3 := tproj_lb (220857/1000000) (975203/1000000) 3 (s.re - 1) s.im s.re s.im (503267881/1000000000) (577350271/1000000000) _ _ _ _ (10129203/1000000) (83204887/8000000) (21477597/8000000) (11447257/4000000) (154866282001/31250000000) (-2623438957549/1000000000000) (1173762653493/1000000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ4 := rpowN_encl 4 (by norm_num) s.re 32 40 (210224103/500000000) (500000001/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx4 := phase_boundN 4 (6931471803/5000000000) (108304247/78125000) log4_encl s.im (21/2) (43/4) (15083/1024) (433503503/2500000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc4 := trig_shift (s.im * Real.log ((4:ℕ):ℝ)) (15083/1024) _ _ _ _ (433503503/2500000000) cs8_0_17.1 cs8_0_17.2 hx4.1 hx4.2
  have t4 := tproj_lb (220857/1000000) (975203/1000000) 4 (s.re - 1) s.im s.re s.im (210224103/500000000) (500000001/1000000000) _ _ _ _ (10129203/1000000) (83204887/8000000) (21477597/8000000) (11447257/4000000) (-1902516245391/250000000000) (1761812943131/1000000000000) (-584825205013/200000000000) hρ4 (by norm_num) hc4.1 hc4.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ5 := rpowN_encl 5 (by norm_num) s.re 32 40 (182857909/500000000) (447213597/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx5 := phase_boundN 5 (8047189559/5000000000) (16094379131/10000000000) log5n_encl s.im (21/2) (43/4) (70043/4096) (8049748919/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc5 := trig_shift (s.im * Real.log ((5:ℕ):ℝ)) (70043/4096) _ _ _ _ (8049748919/40000000000) cs8_0_18.1 cs8_0_18.2 hx5.1 hx5.2
  have t5 := tproj_lb (220857/1000000) (975203/1000000) 5 (s.re - 1) s.im s.re s.im (182857909/500000000) (447213597/1000000000) _ _ _ _ (10129203/1000000) (83204887/8000000) (21477597/8000000) (11447257/4000000) (-787777554897/200000000000) (-848077683047/250000000000) (-3278611654491/1000000000000) hρ5 (by norm_num) hc5.1 hc5.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ6 := rpowN_encl 6 (by norm_num) s.re 32 40 (326328847/1000000000) (102062073/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx6 := phase_boundN 6 (8958797343/5000000000) (8958797349/5000000000) log6_encl s.im (21/2) (43/4) (77977/4096) (8962431389/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc6 := trig_shift (s.im * Real.log ((6:ℕ):ℝ)) (77977/4096) _ _ _ _ (8962431389/40000000000) cs8_0_19.1 cs8_0_19.2 hx6.1 hx6.2
  have t6 := tproj_lb (220857/1000000) (975203/1000000) 6 ((s.re - 1)/2 + 6) (s.im/2) s.re s.im (326328847/1000000000) (102062073/250000000) _ _ _ _ (12779487/2000000) (104407159/16000000) (-72141891/16000000) (-35362487/8000000) (4845705442131/1000000000000) (-1852051945141/1000000000000) (97691549399/100000000000) hρ6 (by norm_num) hc6.1 hc6.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN 5 s (by linarith) hs1 (220857/1000000) (975203/1000000) (1995998349477/200000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3, t4, t5, t6]
  · exact K_box 6 (by norm_num) s.re s.im (1/2) (5/8) (43/4) (102062073/250000000) (1995998349477/200000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ6.2 (by norm_num)

theorem rcb8_0_b4 (s : ℂ) (h1 : (1/2) ≤ s.re) (h2 : s.re ≤ (5/8)) (h3 : (43/4) ≤ s.im) (h4 : s.im ≤ (11)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 32 40 (10131559/15625000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (43/4) (11) (7719/1024) (3470149971/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (7719/1024) _ _ _ _ (3470149971/40000000000) cs8_0_20.1 cs8_0_20.2 hx2.1 hx2.2
  have t2 := tproj_lb (283587/1000000) (479421/500000) 2 (s.re - 1) s.im s.re s.im (10131559/15625000) (707106783/1000000000) _ _ _ _ (5082879/500000) (16705467/1600000) (1704063/500000) (1799439/500000) (28453142387/12500000000) (735954395621/250000000000) (676959190893/200000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 32 40 (503267881/1000000000) (577350271/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (43/4) (11) (48937/4096) (171784583/1250000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (48937/4096) _ _ _ _ (171784583/1250000000) cs8_0_21.1 cs8_0_21.2 hx3.1 hx3.2
  have t3 := tproj_lb (283587/1000000) (479421/500000) 3 (s.re - 1) s.im s.re s.im (503267881/1000000000) (577350271/1000000000) _ _ _ _ (5082879/500000) (16705467/1600000) (1704063/500000) (1799439/500000) (1376671349049/200000000000) (-2582323300987/1000000000000) (2164571987601/1000000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ4 := rpowN_encl 4 (by norm_num) s.re 32 40 (210224103/500000000) (500000001/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx4 := phase_boundN 4 (6931471803/5000000000) (108304247/78125000) log4_encl s.im (43/4) (11) (7719/512) (3470149971/20000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc4 := trig_shift (s.im * Real.log ((4:ℕ):ℝ)) (7719/512) _ _ _ _ (3470149971/20000000000) cs8_0_22.1 cs8_0_22.2 hx4.1 hx4.2
  have t4 := tproj_lb (283587/1000000) (479421/500000) 4 (s.re - 1) s.im s.re s.im (210224103/500000000) (500000001/1000000000) _ _ _ _ (5082879/500000) (16705467/1600000) (1704063/500000) (1799439/500000) (-2559275206843/250000000000) (142146914903/100000000000) (-4407815847987/1000000000000) hρ4 (by norm_num) hc4.1 hc4.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ5 := rpowN_encl 5 (by norm_num) s.re 32 40 (182857909/500000000) (447213597/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx5 := phase_boundN 5 (8047189559/5000000000) (16094379131/10000000000) log5n_encl s.im (43/4) (11) (71691/4096) (8049119801/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc5 := trig_shift (s.im * Real.log ((5:ℕ):ℝ)) (71691/4096) _ _ _ _ (8049119801/40000000000) cs8_0_23.1 cs8_0_23.2 hx5.1 hx5.2
  have t5 := tproj_lb (283587/1000000) (479421/500000) 5 (s.re - 1) s.im s.re s.im (182857909/500000000) (447213597/1000000000) _ _ _ _ (5082879/500000) (16705467/1600000) (1704063/500000) (1799439/500000) (211757004383/1000000000000) (-4233224601493/1000000000000) (-1798454989323/1000000000000) hρ5 (by norm_num) hc5.1 hc5.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ6 := rpowN_encl 6 (by norm_num) s.re 32 40 (326328847/1000000000) (102062073/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx6 := phase_boundN 6 (8958797343/5000000000) (8958797349/5000000000) log6_encl s.im (43/4) (11) (19953/1024) (2240026053/10000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc6 := trig_shift (s.im * Real.log ((6:ℕ):ℝ)) (19953/1024) _ _ _ _ (2240026053/10000000000) cs8_0_24.1 cs8_0_24.2 hx6.1 hx6.2
  have t6 := tproj_lb (283587/1000000) (479421/500000) 6 ((s.re - 1)/2 + 6) (s.im/2) s.re s.im (326328847/1000000000) (102062073/250000000) _ _ _ _ (6784401/1000000) (110751687/16000000) (-4048989/1000000) (-3953613/1000000) (1969498944347/500000000000) (-1655675324127/500000000000) (40963880059/200000000000) hρ6 (by norm_num) hc6.1 hc6.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN 5 s (by linarith) hs1 (283587/1000000) (479421/500000) (9713674505051/1000000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3, t4, t5, t6]
  · exact K_box 6 (by norm_num) s.re s.im (1/2) (5/8) (11) (102062073/250000000) (9713674505051/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ6.2 (by norm_num)

theorem rcb8_0_b5 (s : ℂ) (h1 : (5/8) ≤ s.re) (h2 : s.re ≤ (3/4)) (h3 : (21/2) ≤ s.im) (h4 : s.im ≤ (11)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 40 48 (148650889/250000000) (648419779/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (21/2) (11) (30521/4096) (6934824899/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (30521/4096) _ _ _ _ (6934824899/40000000000) cs8_0_25.1 cs8_0_25.2 hx2.1 hx2.2
  have t2 := tproj_lb (2497/10000) (968219/1000000) 2 (s.re - 1) s.im s.re s.im (148650889/250000000) (648419779/1000000000) _ _ _ _ (5036331/500000) (661749/62500) (11455619/4000000) (24878257/8000000) (1099979806623/500000000000) (534610692169/250000000000) (2579629483649/1000000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 40 48 (54836417/125000000) (125816971/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (21/2) (11) (24187/2048) (1098706341/4000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (24187/2048) _ _ _ _ (1098706341/4000000000) cs8_0_26.1 cs8_0_26.2 hx3.1 hx3.2
  have t3 := tproj_lb (2497/10000) (968219/1000000) 3 (s.re - 1) s.im s.re s.im (54836417/125000000) (125816971/250000000) _ _ _ _ (5036331/500000) (661749/62500) (11455619/4000000) (24878257/8000000) (4559844497471/1000000000000) (-2988253434101/1000000000000) (137888676647/200000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ4 := rpowN_encl 4 (by norm_num) s.re 40 48 (353553389/1000000000) (420448209/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx4 := phase_boundN 4 (6931471803/5000000000) (108304247/78125000) log4_encl s.im (21/2) (11) (30521/2048) (6934824899/20000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc4 := trig_shift (s.im * Real.log ((4:ℕ):ℝ)) (30521/2048) _ _ _ _ (6934824899/20000000000) cs8_0_27.1 cs8_0_27.2 hx4.1 hx4.2
  have t4 := tproj_lb (2497/10000) (968219/1000000) 4 (s.re - 1) s.im s.re s.im (353553389/1000000000) (420448209/1000000000) _ _ _ _ (5036331/500000) (661749/62500) (11455619/4000000) (24878257/8000000) (-220178983429/20000000000) (1071612928061/1000000000000) (-1044533806441/250000000000) hρ4 (by norm_num) hc4.1 hc4.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ5 := rpowN_encl 5 (by norm_num) s.re 40 48 (59813951/200000000) (365715821/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx5 := phase_boundN 5 (8047189559/5000000000) (16094379131/10000000000) log5n_encl s.im (21/2) (11) (70867/4096) (16096623919/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc5 := trig_shift (s.im * Real.log ((5:ℕ):ℝ)) (70867/4096) _ _ _ _ (16096623919/40000000000) cs8_0_28.1 cs8_0_28.2 hx5.1 hx5.2
  have t5 := tproj_lb (2497/10000) (968219/1000000) 5 (s.re - 1) s.im s.re s.im (59813951/200000000) (365715821/1000000000) _ _ _ _ (5036331/500000) (661749/62500) (11455619/4000000) (24878257/8000000) (-803974740589/200000000000) (-4360404187857/1000000000000) (-3064800209043/1000000000000) hρ5 (by norm_num) hc5.1 hc5.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ6 := rpowN_encl 6 (by norm_num) s.re 40 48 (260847429/1000000000) (6526577/20000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx6 := phase_boundN 6 (8958797343/5000000000) (8958797349/5000000000) log6_encl s.im (21/2) (11) (78895/4096) (17920007563/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc6 := trig_shift (s.im * Real.log ((6:ℕ):ℝ)) (78895/4096) _ _ _ _ (17920007563/40000000000) cs8_0_29.1 cs8_0_29.2 hx6.1 hx6.2
  have t6 := tproj_lb (2497/10000) (968219/1000000) 6 ((s.re - 1)/2 + 6) (s.im/2) s.re s.im (260847429/1000000000) (6526577/20000000) _ _ _ _ (6534531/1000000) (106128/15625) (-35018893/8000000) (-68070767/16000000) (3060471364129/1000000000000) (-464202647533/125000000000) (-106570814189/500000000000) hρ6 (by norm_num) hc6.1 hc6.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN 5 s (by linarith) hs1 (2497/10000) (968219/1000000) (5885657803699/1000000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3, t4, t5, t6]
  · exact K_box 6 (by norm_num) s.re s.im (5/8) (3/4) (11) (6526577/20000000) (5885657803699/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ6.2 (by norm_num)

theorem rcb8_0_b6 (s : ℂ) (h1 : (3/4) ≤ s.re) (h2 : s.re ≤ (1)) (h3 : (10) ≤ s.im) (h4 : s.im ≤ (21/2)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 48 64 (499999999/1000000000) (594603559/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (10) (21/2) (29101/4096) (6932362811/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (29101/4096) _ _ _ _ (6932362811/40000000000) cs8_0_10.1 cs8_0_10.2 hx2.1 hx2.2
  have t2 := tproj_lb (135977/1000000) (990611/1000000) 2 (s.re - 1) s.im s.re s.im (499999999/1000000000) (594603559/1000000000) _ _ _ _ (39488463/4000000) (20802831/2000000) (135977/100000) (1340329/800000) (1253208121793/250000000000) (759966974153/1000000000000) (2886399724889/1000000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 48 64 (83333333/250000000) (438691339/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (10) (21/2) (11531/1024) (274686847/1000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (11531/1024) _ _ _ _ (274686847/1000000000) cs8_0_11.1 cs8_0_11.2 hx3.1 hx3.2
  have t3 := tproj_lb (135977/1000000) (990611/1000000) 3 (s.re - 1) s.im s.re s.im (83333333/250000000) (438691339/1000000000) _ _ _ _ (39488463/4000000) (20802831/2000000) (135977/100000) (1340329/800000) (-26244645927/200000000000) (-1038533812321/500000000000) (-193751614353/200000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ4 := rpowN_encl 4 (by norm_num) s.re 48 64 (249999999/1000000000) (22097087/62500000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx4 := phase_boundN 4 (6931471803/5000000000) (108304247/78125000) log4_encl s.im (10) (21/2) (29101/2048) (6932362811/20000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc4 := trig_shift (s.im * Real.log ((4:ℕ):ℝ)) (29101/2048) _ _ _ _ (6932362811/20000000000) cs8_0_12.1 cs8_0_12.2 hx4.1 hx4.2
  have t4 := tproj_lb (135977/1000000) (990611/1000000) 4 (s.re - 1) s.im s.re s.im (249999999/1000000000) (22097087/62500000) _ _ _ _ (39488463/4000000) (20802831/2000000) (135977/100000) (1340329/800000) (-435675665809/100000000000) (221223714027/250000000000) (-613744258323/500000000000) hρ4 (by norm_num) hc4.1 hc4.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ5 := rpowN_encl 5 (by norm_num) s.re 48 64 (199999999/1000000000) (149534879/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx5 := phase_boundN 5 (8047189559/5000000000) (16094379131/10000000000) log5n_encl s.im (10) (21/2) (67571/4096) (3219576431/8000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc5 := trig_shift (s.im * Real.log ((5:ℕ):ℝ)) (67571/4096) _ _ _ _ (3219576431/8000000000) cs8_0_13.1 cs8_0_13.2 hx5.1 hx5.2
  have t5 := tproj_lb (135977/1000000) (990611/1000000) 5 (s.re - 1) s.im s.re s.im (199999999/1000000000) (149534879/500000000) _ _ _ _ (39488463/4000000) (20802831/2000000) (135977/100000) (1340329/800000) (-359856487517/31250000000) (-1863058863613/1000000000000) (-4001094727847/1000000000000) hρ5 (by norm_num) hc5.1 hc5.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ6 := rpowN_encl 6 (by norm_num) s.re 48 64 (33333333/200000000) (32605929/125000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx6 := phase_boundN 6 (8958797343/5000000000) (8958797349/5000000000) log6_encl s.im (10) (21/2) (75225/4096) (17919836691/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc6 := trig_shift (s.im * Real.log ((6:ℕ):ℝ)) (75225/4096) _ _ _ _ (17919836691/40000000000) cs8_0_14.1 cs8_0_14.2 hx6.1 hx6.2
  have t6 := tproj_lb (135977/1000000) (990611/1000000) 6 ((s.re - 1)/2 + 6) (s.im/2) s.re s.im (33333333/200000000) (32605929/125000000) _ _ _ _ (46015359/8000000) (24066279/4000000) (-5263781/1000000) (-40847683/8000000) (2514213395753/1000000000000) (88817496253/1000000000000) (216919238831/500000000000) hρ6 (by norm_num) hc6.1 hc6.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN 5 s (by linarith) hs1 (135977/1000000) (990611/1000000) (6995012636293/1000000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3, t4, t5, t6]
  · exact K_box 6 (by norm_num) s.re s.im (3/4) (1) (21/2) (32605929/125000000) (6995012636293/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ6.2 (by norm_num)

theorem rcb8_0_b7 (s : ℂ) (h1 : (3/4) ≤ s.re) (h2 : s.re ≤ (1)) (h3 : (21/2) ≤ s.im) (h4 : s.im ≤ (11)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 48 64 (499999999/1000000000) (594603559/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (21/2) (11) (30521/4096) (6934824899/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (30521/4096) _ _ _ _ (6934824899/40000000000) cs8_0_25.1 cs8_0_25.2 hx2.1 hx2.2
  have t2 := tproj_lb (246269/1000000) (484549/500000) 2 (s.re - 1) s.im s.re s.im (499999999/1000000000) (594603559/1000000000) _ _ _ _ (40455847/4000000) (5330039/500000) (5171649/2000000) (5902467/2000000) (276122481077/125000000000) (965401817761/500000000000) (2069891737929/1000000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 48 64 (83333333/250000000) (438691339/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (21/2) (11) (24187/2048) (1098706341/4000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (24187/2048) _ _ _ _ (1098706341/4000000000) cs8_0_26.1 cs8_0_26.2 hx3.1 hx3.2
  have t3 := tproj_lb (246269/1000000) (484549/500000) 3 (s.re - 1) s.im s.re s.im (83333333/250000000) (438691339/1000000000) _ _ _ _ (40455847/4000000) (5330039/500000) (5171649/2000000) (5902467/2000000) (572317586371/125000000000) (-283590080807/100000000000) (290439979321/500000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ4 := rpowN_encl 4 (by norm_num) s.re 48 64 (249999999/1000000000) (22097087/62500000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx4 := phase_boundN 4 (6931471803/5000000000) (108304247/78125000) log4_encl s.im (21/2) (11) (30521/2048) (6934824899/20000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc4 := trig_shift (s.im * Real.log ((4:ℕ):ℝ)) (30521/2048) _ _ _ _ (6934824899/20000000000) cs8_0_27.1 cs8_0_27.2 hx4.1 hx4.2
  have t4 := tproj_lb (246269/1000000) (484549/500000) 4 (s.re - 1) s.im s.re s.im (249999999/1000000000) (22097087/62500000) _ _ _ _ (40455847/4000000) (5330039/500000) (5171649/2000000) (5902467/2000000) (-11083909539879/1000000000000) (483780573341/500000000000) (-3576669289069/1000000000000) hρ4 (by norm_num) hc4.1 hc4.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ5 := rpowN_encl 5 (by norm_num) s.re 48 64 (199999999/1000000000) (149534879/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx5 := phase_boundN 5 (8047189559/5000000000) (16094379131/10000000000) log5n_encl s.im (21/2) (11) (70867/4096) (16096623919/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc5 := trig_shift (s.im * Real.log ((5:ℕ):ℝ)) (70867/4096) _ _ _ _ (16096623919/40000000000) cs8_0_28.1 cs8_0_28.2 hx5.1 hx5.2
  have t5 := tproj_lb (246269/1000000) (484549/500000) 5 (s.re - 1) s.im s.re s.im (199999999/1000000000) (149534879/500000000) _ _ _ _ (40455847/4000000) (5330039/500000) (5171649/2000000) (5902467/2000000) (-4047245181287/1000000000000) (-2069047025721/500000000000) (-2447987423481/1000000000000) hρ5 (by norm_num) hc5.1 hc5.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ6 := rpowN_encl 6 (by norm_num) s.re 48 64 (33333333/200000000) (32605929/125000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx6 := phase_boundN 6 (8958797343/5000000000) (8958797349/5000000000) log6_encl s.im (21/2) (11) (78895/4096) (17920007563/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc6 := trig_shift (s.im * Real.log ((6:ℕ):ℝ)) (78895/4096) _ _ _ _ (17920007563/40000000000) cs8_0_29.1 cs8_0_29.2 hx6.1 hx6.2
  have t6 := tproj_lb (246269/1000000) (484549/500000) 6 ((s.re - 1)/2 + 6) (s.im/2) s.re s.im (33333333/200000000) (32605929/125000000) _ _ _ _ (52276759/8000000) (6807653/1000000) (-18086703/4000000) (-3471177/800000) (1530250640109/500000000000) (-1918026459087/500000000000) (-40460130629/200000000000) hρ6 (by norm_num) hc6.1 hc6.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN 5 s (by linarith) hs1 (246269/1000000) (484549/500000) (1634444020219/250000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3, t4, t5, t6]
  · exact K_box 6 (by norm_num) s.re s.im (3/4) (1) (11) (32605929/125000000) (1634444020219/250000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ6.2 (by norm_num)

theorem rcb8_0_b8 (s : ℂ) (h1 : (1/2) ≤ s.re) (h2 : s.re ≤ (5/8)) (h3 : (11) ≤ s.im) (h4 : s.im ≤ (45/4)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 32 40 (10131559/15625000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (11) (45/4) (31585/4096) (693793147/8000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (31585/4096) _ _ _ _ (693793147/8000000000) cs8_0_30.1 cs8_0_30.2 hx2.1 hx2.2
  have t2 := tproj_lb (10699/31250) (939459/1000000) 2 (s.re - 1) s.im s.re s.im (10131559/15625000) (707106783/1000000000) _ _ _ _ (2032573/200000) (41762103/4000000) (32946761/8000000) (8642739/2000000) (112991378759/200000000000) (3719263906399/1000000000000) (694493372899/250000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 32 40 (503267881/1000000000) (577350271/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (11) (45/4) (25031/2048) (2748655949/20000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (25031/2048) _ _ _ _ (2748655949/20000000000) cs8_0_31.1 cs8_0_31.2 hx3.1 hx3.2
  have t3 := tproj_lb (10699/31250) (939459/1000000) 3 (s.re - 1) s.im s.re s.im (503267881/1000000000) (577350271/1000000000) _ _ _ _ (2032573/200000) (41762103/4000000) (32946761/8000000) (8642739/2000000) (8170048574953/1000000000000) (-2052128680037/1000000000000) (1539476290821/500000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ4 := rpowN_encl 4 (by norm_num) s.re 32 40 (210224103/500000000) (500000001/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx4 := phase_boundN 4 (6931471803/5000000000) (108304247/78125000) log4_encl s.im (11) (45/4) (31585/2048) (693793147/4000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc4 := trig_shift (s.im * Real.log ((4:ℕ):ℝ)) (31585/2048) _ _ _ _ (693793147/4000000000) cs8_0_32.1 cs8_0_32.2 hx4.1 hx4.2
  have t4 := tproj_lb (10699/31250) (939459/1000000) 4 (s.re - 1) s.im s.re s.im (210224103/500000000) (500000001/1000000000) _ _ _ _ (2032573/200000) (41762103/4000000) (32946761/8000000) (8642739/2000000) (-1478563080509/125000000000) (445948222937/1000000000000) (-5691278221951/1000000000000) hρ4 (by norm_num) hc4.1 hc4.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ5 := rpowN_encl 5 (by norm_num) s.re 32 40 (182857909/500000000) (447213597/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx5 := phase_boundN 5 (8047189559/5000000000) (16094379131/10000000000) log5n_encl s.im (11) (45/4) (73339/4096) (8048490683/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc5 := trig_shift (s.im * Real.log ((5:ℕ):ℝ)) (73339/4096) _ _ _ _ (8048490683/40000000000) cs8_0_33.1 cs8_0_33.2 hx5.1 hx5.2
  have t5 := tproj_lb (10699/31250) (939459/1000000) 5 (s.re - 1) s.im s.re s.im (182857909/500000000) (447213597/1000000000) _ _ _ _ (2032573/200000) (41762103/4000000) (32946761/8000000) (8642739/2000000) (3911827564231/1000000000000) (-4370774204263/1000000000000) (-5131179443/25000000000) hρ5 (by norm_num) hc5.1 hc5.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ6 := rpowN_encl 6 (by norm_num) s.re 32 40 (326328847/1000000000) (102062073/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx6 := phase_boundN 6 (8958797343/5000000000) (8958797349/5000000000) log6_encl s.im (11) (45/4) (81647/4096) (8959818191/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc6 := trig_shift (s.im * Real.log ((6:ℕ):ℝ)) (81647/4096) _ _ _ _ (8959818191/40000000000) cs8_0_34.1 cs8_0_34.2 hx6.1 hx6.2
  have t6 := tproj_lb (10699/31250) (939459/1000000) 6 ((s.re - 1)/2 + 6) (s.im/2) s.re s.im (326328847/1000000000) (102062073/250000000) _ _ _ _ (14271281/2000000) (58195767/8000000) (-57241303/16000000) (-13904277/4000000) (1740970906467/1000000000000) (-792603486621/200000000000) (-181429339849/200000000000) hρ6 (by norm_num) hc6.1 hc6.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN 5 s (by linarith) hs1 (10699/31250) (939459/1000000) (4608059487161/500000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3, t4, t5, t6]
  · exact K_box 6 (by norm_num) s.re s.im (1/2) (5/8) (45/4) (102062073/250000000) (4608059487161/500000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ6.2 (by norm_num)

theorem rcb8_0_b9 (s : ℂ) (h1 : (1/2) ≤ s.re) (h2 : s.re ≤ (5/8)) (h3 : (45/4) ≤ s.im) (h4 : s.im ≤ (23/2)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 32 40 (10131559/15625000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (45/4) (23/2) (32295/4096) (3466843793/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (32295/4096) _ _ _ _ (3466843793/40000000000) cs8_0_35.1 cs8_0_35.2 hx2.1 hx2.2
  have t2 := tproj_lb (397241/1000000) (229401/250000) 2 (s.re - 1) s.im s.re s.im (10131559/15625000) (707106783/1000000000) _ _ _ _ (20248849/2000000) (16645569/1600000) (19252251/4000000) (10054147/2000000) (-243872015449/200000000000) (4393661837737/1000000000000) (1029140018247/500000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 32 40 (503267881/1000000000) (577350271/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (45/4) (23/2) (51187/4096) (274875857/2000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (51187/4096) _ _ _ _ (274875857/2000000000) cs8_0_36.1 cs8_0_36.2 hx3.1 hx3.2
  have t3 := tproj_lb (397241/1000000) (229401/250000) 3 (s.re - 1) s.im s.re s.im (503267881/1000000000) (577350271/1000000000) _ _ _ _ (20248849/2000000) (16645569/1600000) (19252251/4000000) (10054147/2000000) (4354235624797/500000000000) (-1040234959757/1000000000000) (3859177028593/1000000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ4 := rpowN_encl 4 (by norm_num) s.re 32 40 (210224103/500000000) (500000001/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx4 := phase_boundN 4 (6931471803/5000000000) (108304247/78125000) log4_encl s.im (45/4) (23/2) (32295/2048) (3466843793/20000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc4 := trig_shift (s.im * Real.log ((4:ℕ):ℝ)) (32295/2048) _ _ _ _ (3466843793/20000000000) cs8_0_37.1 cs8_0_37.2 hx4.1 hx4.2
  have t4 := tproj_lb (397241/1000000) (229401/250000) 4 (s.re - 1) s.im s.re s.im (210224103/500000000) (500000001/1000000000) _ _ _ _ (20248849/2000000) (16645569/1600000) (19252251/4000000) (10054147/2000000) (-2437488539637/200000000000) (-1178272765509/1000000000000) (-6682857745213/1000000000000) hρ4 (by norm_num) hc4.1 hc4.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ5 := rpowN_encl 5 (by norm_num) s.re 32 40 (182857909/500000000) (447213597/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx5 := phase_boundN 5 (8047189559/5000000000) (16094379131/10000000000) log5n_encl s.im (45/4) (23/2) (74987/4096) (1609572313/8000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc5 := trig_shift (s.im * Real.log ((5:ℕ):ℝ)) (74987/4096) _ _ _ _ (1609572313/8000000000) cs8_0_38.1 cs8_0_38.2 hx5.1 hx5.2
  have t5 := tproj_lb (397241/1000000) (229401/250000) 5 (s.re - 1) s.im s.re s.im (182857909/500000000) (447213597/1000000000) _ _ _ _ (20248849/2000000) (16645569/1600000) (19252251/4000000) (10054147/2000000) (6635420315691/1000000000000) (-901359916801/250000000000) (221622370277/200000000000) hρ5 (by norm_num) hc5.1 hc5.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ6 := rpowN_encl 6 (by norm_num) s.re 32 40 (326328847/1000000000) (102062073/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx6 := phase_boundN 6 (8958797343/5000000000) (8958797349/5000000000) log6_encl s.im (45/4) (23/2) (41741/2048) (448107269/2000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc6 := trig_shift (s.im * Real.log ((6:ℕ):ℝ)) (41741/2048) _ _ _ _ (448107269/2000000000) cs8_0_39.1 cs8_0_39.2 hx6.1 hx6.2
  have t6 := tproj_lb (397241/1000000) (229401/250000) 6 ((s.re - 1)/2 + 6) (s.im/2) s.re s.im (326328847/1000000000) (102062073/250000000) _ _ _ _ (29782633/4000000) (121362981/16000000) (-24792741/8000000) (-11968349/4000000) (-1403715862137/1000000000000) (-3791101547697/1000000000000) (-2120775334817/1000000000000) hρ6 (by norm_num) hc6.1 hc6.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN 5 s (by linarith) hs1 (397241/1000000) (229401/250000) (4173180168221/500000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3, t4, t5, t6]
  · exact K_box 6 (by norm_num) s.re s.im (1/2) (5/8) (23/2) (102062073/250000000) (4173180168221/500000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ6.2 (by norm_num)

theorem rcb8_0_b10 (s : ℂ) (h1 : (5/8) ≤ s.re) (h2 : s.re ≤ (3/4)) (h3 : (11) ≤ s.im) (h4 : s.im ≤ (45/4)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 40 48 (148650889/250000000) (648419779/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (11) (45/4) (31585/4096) (693793147/8000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (31585/4096) _ _ _ _ (693793147/8000000000) cs8_0_30.1 cs8_0_30.2 hx2.1 hx2.2
  have t2 := tproj_lb (13361/40000) (471229/500000) 2 (s.re - 1) s.im s.re s.im (148650889/250000000) (648419779/1000000000) _ _ _ _ (81934229/8000000) (8415317/800000) (7819779/2000000) (4111203/1000000) (569343727277/1000000000000) (882752079657/250000000000) (1219041953673/500000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 40 48 (54836417/125000000) (125816971/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (11) (45/4) (25031/2048) (2748655949/20000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (25031/2048) _ _ _ _ (2748655949/20000000000) cs8_0_31.1 cs8_0_31.2 hx3.1 hx3.2
  have t3 := tproj_lb (13361/40000) (471229/500000) 3 (s.re - 1) s.im s.re s.im (54836417/125000000) (125816971/250000000) _ _ _ _ (81934229/8000000) (8415317/800000) (7819779/2000000) (4111203/1000000) (205837204519/25000000000) (-1952324971459/1000000000000) (1377745939961/500000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ4 := rpowN_encl 4 (by norm_num) s.re 40 48 (353553389/1000000000) (420448209/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx4 := phase_boundN 4 (6931471803/5000000000) (108304247/78125000) log4_encl s.im (11) (45/4) (31585/2048) (693793147/4000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc4 := trig_shift (s.im * Real.log ((4:ℕ):ℝ)) (31585/2048) _ _ _ _ (693793147/4000000000) cs8_0_32.1 cs8_0_32.2 hx4.1 hx4.2
  have t4 := tproj_lb (13361/40000) (471229/500000) 4 (s.re - 1) s.im s.re s.im (353553389/1000000000) (420448209/1000000000) _ _ _ _ (81934229/8000000) (8415317/800000) (7819779/2000000) (4111203/1000000) (-2383515413863/200000000000) (423375948709/1000000000000) (-966543255009/200000000000) hρ4 (by norm_num) hc4.1 hc4.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ5 := rpowN_encl 5 (by norm_num) s.re 40 48 (59813951/200000000) (365715821/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx5 := phase_boundN 5 (8047189559/5000000000) (16094379131/10000000000) log5n_encl s.im (11) (45/4) (73339/4096) (8048490683/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc5 := trig_shift (s.im * Real.log ((5:ℕ):ℝ)) (73339/4096) _ _ _ _ (8048490683/40000000000) cs8_0_33.1 cs8_0_33.2 hx5.1 hx5.2
  have t5 := tproj_lb (13361/40000) (471229/500000) 5 (s.re - 1) s.im s.re s.im (59813951/200000000) (365715821/1000000000) _ _ _ _ (81934229/8000000) (8415317/800000) (7819779/2000000) (4111203/1000000) (3942202511991/1000000000000) (-4158204944263/1000000000000) (-78995506857/1000000000000) hρ5 (by norm_num) hc5.1 hc5.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ6 := rpowN_encl 6 (by norm_num) s.re 40 48 (260847429/1000000000) (6526577/20000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx6 := phase_boundN 6 (8958797343/5000000000) (8958797349/5000000000) log6_encl s.im (11) (45/4) (81647/4096) (8959818191/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc6 := trig_shift (s.im * Real.log ((6:ℕ):ℝ)) (81647/4096) _ _ _ _ (8959818191/40000000000) cs8_0_34.1 cs8_0_34.2 hx6.1 hx6.2
  have t6 := tproj_lb (13361/40000) (471229/500000) 6 ((s.re - 1)/2 + 6) (s.im/2) s.re s.im (260847429/1000000000) (6526577/20000000) _ _ _ _ (114000629/16000000) (11621957/1600000) (-14799213/4000000) (-7198293/2000000) (1738384402983/1000000000000) (-2049203496127/500000000000) (-770143457531/1000000000000) hρ6 (by norm_num) hc6.1 hc6.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN 5 s (by linarith) hs1 (13361/40000) (471229/500000) (1950699834567/200000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3, t4, t5, t6]
  · exact K_box 6 (by norm_num) s.re s.im (5/8) (3/4) (45/4) (6526577/20000000) (1950699834567/200000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ6.2 (by norm_num)

theorem rcb8_0_b11 (s : ℂ) (h1 : (5/8) ≤ s.re) (h2 : s.re ≤ (3/4)) (h3 : (45/4) ≤ s.im) (h4 : s.im ≤ (23/2)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 40 48 (148650889/250000000) (648419779/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (45/4) (23/2) (32295/4096) (3466843793/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (32295/4096) _ _ _ _ (3466843793/40000000000) cs8_0_35.1 cs8_0_35.2 hx2.1 hx2.2
  have t2 := tproj_lb (1206/3125) (922423/1000000) 2 (s.re - 1) s.im s.re s.im (148650889/250000000) (648419779/1000000000) _ _ _ _ (8186031/800000) (21022769/2000000) (18288823/4000000) (38271909/8000000) (-1232007159707/1000000000000) (4173792647531/1000000000000) (1749196112049/1000000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 40 48 (54836417/125000000) (125816971/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (45/4) (23/2) (51187/4096) (274875857/2000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (51187/4096) _ _ _ _ (274875857/2000000000) cs8_0_36.1 cs8_0_36.2 hx3.1 hx3.2
  have t3 := tproj_lb (1206/3125) (922423/1000000) 3 (s.re - 1) s.im s.re s.im (54836417/125000000) (125816971/250000000) _ _ _ _ (8186031/800000) (21022769/2000000) (18288823/4000000) (38271909/8000000) (8801465161277/1000000000000) (-989934245999/1000000000000) (856712733357/250000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ4 := rpowN_encl 4 (by norm_num) s.re 40 48 (353553389/1000000000) (420448209/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx4 := phase_boundN 4 (6931471803/5000000000) (108304247/78125000) log4_encl s.im (45/4) (23/2) (32295/2048) (3466843793/20000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc4 := trig_shift (s.im * Real.log ((4:ℕ):ℝ)) (32295/2048) _ _ _ _ (3466843793/20000000000) cs8_0_37.1 cs8_0_37.2 hx4.1 hx4.2
  have t4 := tproj_lb (1206/3125) (922423/1000000) 4 (s.re - 1) s.im s.re s.im (353553389/1000000000) (420448209/1000000000) _ _ _ _ (8186031/800000) (21022769/2000000) (18288823/4000000) (38271909/8000000) (-2462769930373/200000000000) (-1121297213447/1000000000000) (-5648783437173/1000000000000) hρ4 (by norm_num) hc4.1 hc4.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ5 := rpowN_encl 5 (by norm_num) s.re 40 48 (59813951/200000000) (365715821/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx5 := phase_boundN 5 (8047189559/5000000000) (16094379131/10000000000) log5n_encl s.im (45/4) (23/2) (74987/4096) (1609572313/8000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc5 := trig_shift (s.im * Real.log ((5:ℕ):ℝ)) (74987/4096) _ _ _ _ (1609572313/8000000000) cs8_0_38.1 cs8_0_38.2 hx5.1 hx5.2
  have t5 := tproj_lb (1206/3125) (922423/1000000) 5 (s.re - 1) s.im s.re s.im (59813951/200000000) (365715821/1000000000) _ _ _ _ (8186031/800000) (21022769/2000000) (18288823/4000000) (38271909/8000000) (838284629201/125000000000) (-34310981043/10000000000) (979506959969/1000000000000) hρ5 (by norm_num) hc5.1 hc5.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ6 := rpowN_encl 6 (by norm_num) s.re 40 48 (260847429/1000000000) (6526577/20000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx6 := phase_boundN 6 (8958797343/5000000000) (8958797349/5000000000) log6_encl s.im (45/4) (23/2) (41741/2048) (448107269/2000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc6 := trig_shift (s.im * Real.log ((6:ℕ):ℝ)) (41741/2048) _ _ _ _ (448107269/2000000000) cs8_0_39.1 cs8_0_39.2 hx6.1 hx6.2
  have t6 := tproj_lb (1206/3125) (922423/1000000) 6 ((s.re - 1)/2 + 6) (s.im/2) s.re s.im (260847429/1000000000) (6526577/20000000) _ _ _ _ (11890863/1600000) (30284849/4000000) (-25987481/8000000) (-50280699/16000000) (-1401129819767/1000000000000) (-1986895669177/500000000000) (-1753991840371/1000000000000) hρ6 (by norm_num) hc6.1 hc6.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN 5 s (by linarith) hs1 (1206/3125) (922423/1000000) (4492658738951/500000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3, t4, t5, t6]
  · exact K_box 6 (by norm_num) s.re s.im (5/8) (3/4) (23/2) (6526577/20000000) (4492658738951/500000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ6.2 (by norm_num)

theorem rcb8_0_b12 (s : ℂ) (h1 : (1/2) ≤ s.re) (h2 : s.re ≤ (9/16)) (h3 : (23/2) ≤ s.im) (h4 : s.im ≤ (47/4)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 32 36 (169281943/250000000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (23/2) (47/4) (33005/4096) (3466750187/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (33005/4096) _ _ _ _ (3466750187/40000000000) cs8_0_40.1 cs8_0_40.2 hx2.1 hx2.2
  have t2 := tproj_lb (226211/500000) (891691/1000000) 2 (s.re - 1) s.im s.re s.im (169281943/250000000) (707106783/1000000000) _ _ _ _ (20056471/2000000) (82235477/8000000) (17897497/3200000) (1440451/250000) (-743047711271/250000000000) (49923894559/10000000000) (1367932584339/1000000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 32 36 (539037889/1000000000) (577350271/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (23/2) (47/4) (6539/512) (2748861191/20000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (6539/512) _ _ _ _ (2748861191/20000000000) cs8_0_41.1 cs8_0_41.2 hx3.1 hx3.2
  have t3 := tproj_lb (226211/500000) (891691/1000000) 3 (s.re - 1) s.im s.re s.im (539037889/1000000000) (577350271/1000000000) _ _ _ _ (20056471/2000000) (82235477/8000000) (17897497/3200000) (1440451/250000) (8439708627153/1000000000000) (370451102801/1000000000000) (4749009902587/1000000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ4 := rpowN_encl 4 (by norm_num) s.re 32 36 (22925101/50000000) (500000001/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx4 := phase_boundN 4 (6931471803/5000000000) (108304247/78125000) log4_encl s.im (23/2) (47/4) (33005/2048) (3466750187/20000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc4 := trig_shift (s.im * Real.log ((4:ℕ):ℝ)) (33005/2048) _ _ _ _ (3466750187/20000000000) cs8_0_42.1 cs8_0_42.2 hx4.1 hx4.2
  have t4 := tproj_lb (226211/500000) (891691/1000000) 4 (s.re - 1) s.im s.re s.im (22925101/50000000) (500000001/1000000000) _ _ _ _ (20056471/2000000) (82235477/8000000) (17897497/3200000) (1440451/250000) (-1121845468901/100000000000) (-656721543743/200000000000) (-1450206243673/200000000000) hρ4 (by norm_num) hc4.1 hc4.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ5 := rpowN_encl 5 (by norm_num) s.re 32 36 (40441697/100000000) (447213597/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx5 := phase_boundN 5 (8047189559/5000000000) (16094379131/10000000000) log5n_encl s.im (23/2) (47/4) (76635/4096) (8047232447/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc5 := trig_shift (s.im * Real.log ((5:ℕ):ℝ)) (76635/4096) _ _ _ _ (8047232447/40000000000) cs8_0_43.1 cs8_0_43.2 hx5.1 hx5.2
  have t5 := tproj_lb (226211/500000) (891691/1000000) 5 (s.re - 1) s.im s.re s.im (40441697/100000000) (447213597/1000000000) _ _ _ _ (20056471/2000000) (82235477/8000000) (17897497/3200000) (1440451/250000) (7912854618993/1000000000000) (-122641944991/62500000000) (601629237113/250000000000) hρ5 (by norm_num) hc5.1 hc5.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ6 := rpowN_encl 6 (by norm_num) s.re 32 36 (14599901/40000000) (102062073/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx6 := phase_boundN 6 (8958797343/5000000000) (8958797349/5000000000) log6_encl s.im (23/2) (47/4) (21329/1024) (4481444153/20000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc6 := trig_shift (s.im * Real.log ((6:ℕ):ℝ)) (21329/1024) _ _ _ _ (4481444153/20000000000) cs8_0_44.1 cs8_0_44.2 hx6.1 hx6.2
  have t6 := tproj_lb (226211/500000) (891691/1000000) 6 ((s.re - 1)/2 + 6) (s.im/2) s.re s.im (14599901/40000000) (102062073/250000000) _ _ _ _ (30914599/4000000) (125667989/16000000) (-81717187/32000000) (-617311/250000) (-1220423268591/250000000000) (-583099163361/200000000000) (-1591594523611/500000000000) hρ6 (by norm_num) hc6.1 hc6.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN 5 s (by linarith) hs1 (226211/500000) (891691/1000000) (8117474669791/1000000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3, t4, t5, t6]
  · exact K_box 6 (by norm_num) s.re s.im (1/2) (9/16) (47/4) (102062073/250000000) (8117474669791/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ6.2 (by norm_num)

theorem rcb8_0_b13 (s : ℂ) (h1 : (9/16) ≤ s.re) (h2 : s.re ≤ (5/8)) (h3 : (23/2) ≤ s.im) (h4 : s.im ≤ (47/4)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 36 40 (10131559/15625000) (27085111/40000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (23/2) (47/4) (33005/4096) (3466750187/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (33005/4096) _ _ _ _ (3466750187/40000000000) cs8_0_40.1 cs8_0_40.2 hx2.1 hx2.2
  have t2 := tproj_lb (89073/200000) (895237/1000000) 2 (s.re - 1) s.im s.re s.im (10131559/15625000) (27085111/40000000) _ _ _ _ (161606053/16000000) (82816183/8000000) (43659291/8000000) (89995279/16000000) (-748294744303/250000000000) (974277840261/200000000000) (1217868652787/1000000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 36 40 (503267881/1000000000) (134759473/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (23/2) (47/4) (6539/512) (2748861191/20000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (6539/512) _ _ _ _ (2748861191/20000000000) cs8_0_41.1 cs8_0_41.2 hx3.1 hx3.2
  have t3 := tproj_lb (89073/200000) (895237/1000000) 3 (s.re - 1) s.im s.re s.im (503267881/1000000000) (134759473/250000000) _ _ _ _ (161606053/16000000) (82816183/8000000) (43659291/8000000) (89995279/16000000) (425021181351/50000000000) (361472500841/1000000000000) (445990768591/100000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ4 := rpowN_encl 4 (by norm_num) s.re 36 40 (210224103/500000000) (458502023/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx4 := phase_boundN 4 (6931471803/5000000000) (108304247/78125000) log4_encl s.im (23/2) (47/4) (33005/2048) (3466750187/20000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc4 := trig_shift (s.im * Real.log ((4:ℕ):ℝ)) (33005/2048) _ _ _ _ (3466750187/20000000000) cs8_0_42.1 cs8_0_42.2 hx4.1 hx4.2
  have t4 := tproj_lb (89073/200000) (895237/1000000) 4 (s.re - 1) s.im s.re s.im (210224103/500000000) (458502023/1000000000) _ _ _ _ (161606053/16000000) (82816183/8000000) (43659291/8000000) (89995279/16000000) (-11297673831237/1000000000000) (-400684502377/125000000000) (-3324861773107/500000000000) hρ4 (by norm_num) hc4.1 hc4.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ5 := rpowN_encl 5 (by norm_num) s.re 36 40 (182857909/500000000) (404416973/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx5 := phase_boundN 5 (8047189559/5000000000) (16094379131/10000000000) log5n_encl s.im (23/2) (47/4) (76635/4096) (8047232447/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc5 := trig_shift (s.im * Real.log ((5:ℕ):ℝ)) (76635/4096) _ _ _ _ (8047232447/40000000000) cs8_0_43.1 cs8_0_43.2 hx5.1 hx5.2
  have t5 := tproj_lb (89073/200000) (895237/1000000) 5 (s.re - 1) s.im s.re s.im (182857909/500000000) (404416973/1000000000) _ _ _ _ (161606053/16000000) (82816183/8000000) (43659291/8000000) (89995279/16000000) (1593955889521/200000000000) (-957789960971/500000000000) (2214116531863/1000000000000) hρ5 (by norm_num) hc5.1 hc5.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ6 := rpowN_encl 6 (by norm_num) s.re 36 40 (326328847/1000000000) (45624691/125000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx6 := phase_boundN 6 (8958797343/5000000000) (8958797349/5000000000) log6_encl s.im (23/2) (47/4) (21329/1024) (4481444153/20000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc6 := trig_shift (s.im * Real.log ((6:ℕ):ℝ)) (21329/1024) _ _ _ _ (4481444153/20000000000) cs8_0_44.1 cs8_0_44.2 hx6.1 hx6.2
  have t6 := tproj_lb (89073/200000) (895237/1000000) 6 ((s.re - 1)/2 + 6) (s.im/2) s.re s.im (326328847/1000000000) (45624691/125000000) _ _ _ _ (247116133/32000000) (125571223/16000000) (-42283461/16000000) (-3275609/1280000) (-243896705333/50000000000) (-3017168314067/1000000000000) (-2881692866873/1000000000000) hρ6 (by norm_num) hc6.1 hc6.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN 5 s (by linarith) hs1 (89073/200000) (895237/1000000) (8460854769973/1000000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3, t4, t5, t6]
  · exact K_box 6 (by norm_num) s.re s.im (9/16) (5/8) (47/4) (45624691/125000000) (8460854769973/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ6.2 (by norm_num)

theorem rcb8_0_b14 (s : ℂ) (h1 : (1/2) ≤ s.re) (h2 : s.re ≤ (9/16)) (h3 : (47/4) ≤ s.im) (h4 : s.im ≤ (95/8)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 32 36 (169281943/250000000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (47/4) (95/8) (33537/4096) (347029051/8000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (33537/4096) _ _ _ _ (347029051/8000000000) cs8_0_45.1 cs8_0_45.2 hx2.1 hx2.2
  have t2 := tproj_lb (61279/125000) (871477/1000000) 2 (s.re - 1) s.im s.re s.im (169281943/250000000) (707106783/1000000000) _ _ _ _ (7995791/800000) (81074503/8000000) (19652791/3200000) (12514487/2000000) (-3759619323159/1000000000000) (2768087590331/500000000000) (150369413703/125000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 32 36 (539037889/1000000000) (577350271/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (47/4) (95/8) (53155/4096) (6872601/100000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (53155/4096) _ _ _ _ (6872601/100000000) cs8_0_46.1 cs8_0_46.2 hx3.1 hx3.2
  have t3 := tproj_lb (61279/125000) (871477/1000000) 3 (s.re - 1) s.im s.re s.im (539037889/1000000000) (577350271/1000000000) _ _ _ _ (7995791/800000) (81074503/8000000) (19652791/3200000) (12514487/2000000) (2118948509901/250000000000) (1015590600723/500000000000) (566365775371/100000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ4 := rpowN_encl 4 (by norm_num) s.re 32 36 (22925101/50000000) (500000001/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx4 := phase_boundN 4 (6931471803/5000000000) (108304247/78125000) log4_encl s.im (47/4) (95/8) (33537/2048) (347029051/4000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc4 := trig_shift (s.im * Real.log ((4:ℕ):ℝ)) (33537/2048) _ _ _ _ (347029051/4000000000) cs8_0_47.1 cs8_0_47.2 hx4.1 hx4.2
  have t4 := tproj_lb (61279/125000) (871477/1000000) 4 (s.re - 1) s.im s.re s.im (22925101/50000000) (500000001/1000000000) _ _ _ _ (7995791/800000) (81074503/8000000) (19652791/3200000) (12514487/2000000) (-1767654556951/200000000000) (-2208188386471/500000000000) (-828415599013/125000000000) hρ4 (by norm_num) hc4.1 hc4.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ5 := rpowN_encl 5 (by norm_num) s.re 32 36 (40441697/100000000) (447213597/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx5 := phase_boundN 5 (8047189559/5000000000) (16094379131/10000000000) log5n_encl s.im (47/4) (95/8) (77871/4096) (6287538043/62500000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc5 := trig_shift (s.im * Real.log ((5:ℕ):ℝ)) (77871/4096) _ _ _ _ (6287538043/62500000000) cs8_0_48.1 cs8_0_48.2 hx5.1 hx5.2
  have t5 := tproj_lb (61279/125000) (871477/1000000) 5 (s.re - 1) s.im s.re s.im (40441697/100000000) (447213597/1000000000) _ _ _ _ (7995791/800000) (81074503/8000000) (19652791/3200000) (12514487/2000000) (2214631727531/250000000000) (93060555467/250000000000) (3733079683129/1000000000000) hρ5 (by norm_num) hc5.1 hc5.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ6 := rpowN_encl 6 (by norm_num) s.re 32 36 (14599901/40000000) (102062073/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx6 := phase_boundN 6 (8958797343/5000000000) (8958797349/5000000000) log6_encl s.im (47/4) (95/8) (21673/1024) (896837131/8000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc6 := trig_shift (s.im * Real.log ((6:ℕ):ℝ)) (21673/1024) _ _ _ _ (896837131/8000000000) cs8_0_49.1 cs8_0_49.2 hx6.1 hx6.2
  have t6 := tproj_lb (61279/125000) (871477/1000000) 6 ((s.re - 1)/2 + 6) (s.im/2) s.re s.im (14599901/40000000) (102062073/250000000) _ _ _ _ (63510091/8000000) (5125471/640000) (-69059629/32000000) (-8400961/4000000) (-1581382037521/250000000000) (-1828798208117/1000000000000) (-3328989808147/1000000000000) hρ6 (by norm_num) hc6.1 hc6.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN 5 s (by linarith) hs1 (61279/125000) (871477/1000000) (2659529224053/250000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3, t4, t5, t6]
  · exact K_box 6 (by norm_num) s.re s.im (1/2) (9/16) (95/8) (102062073/250000000) (2659529224053/250000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ6.2 (by norm_num)

theorem rcb8_0_b15 (s : ℂ) (h1 : (1/2) ≤ s.re) (h2 : s.re ≤ (9/16)) (h3 : (95/8) ≤ s.im) (h4 : s.im ≤ (12)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 32 36 (169281943/250000000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (95/8) (12) (8473/1024) (433521071/10000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (8473/1024) _ _ _ _ (433521071/10000000000) cs8_0_50.1 cs8_0_50.2 hx2.1 hx2.2
  have t2 := tproj_lb (257567/500000) (26781/31250) 2 (s.re - 1) s.im s.re s.im (169281943/250000000) (707106783/1000000000) _ _ _ _ (9919213/1000000) (80468263/8000000) (25968601/4000000) (826263/125000) (-4541506823399/1000000000000) (1411328166417/250000000000) (93427198837/125000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 32 36 (539037889/1000000000) (577350271/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (95/8) (12) (26859/2048) (17181292547/250000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (26859/2048) _ _ _ _ (17181292547/250000000000) cs8_0_51.1 cs8_0_51.2 hx3.1 hx3.2
  have t3 := tproj_lb (257567/500000) (26781/31250) 3 (s.re - 1) s.im s.re s.im (539037889/1000000000) (577350271/1000000000) _ _ _ _ (9919213/1000000) (80468263/8000000) (25968601/4000000) (826263/125000) (3891539880279/500000000000) (2938191467599/1000000000000) (2889585705111/500000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ4 := rpowN_encl 4 (by norm_num) s.re 32 36 (22925101/50000000) (500000001/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx4 := phase_boundN 4 (6931471803/5000000000) (108304247/78125000) log4_encl s.im (95/8) (12) (8473/512) (433521071/5000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc4 := trig_shift (s.im * Real.log ((4:ℕ):ℝ)) (8473/512) _ _ _ _ (433521071/5000000000) cs8_0_52.1 cs8_0_52.2 hx4.1 hx4.2
  have t4 := tproj_lb (257567/500000) (26781/31250) 4 (s.re - 1) s.im s.re s.im (22925101/50000000) (500000001/1000000000) _ _ _ _ (9919213/1000000) (80468263/8000000) (25968601/4000000) (826263/125000) (-7579338268653/1000000000000) (-1374778802913/250000000000) (-6539226753231/1000000000000) hρ4 (by norm_num) hc4.1 hc4.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ5 := rpowN_encl 5 (by norm_num) s.re 32 36 (40441697/100000000) (447213597/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx5 := phase_boundN 5 (8047189559/5000000000) (16094379131/10000000000) log5n_encl s.im (95/8) (12) (78695/4096) (4024338913/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc5 := trig_shift (s.im * Real.log ((5:ℕ):ℝ)) (78695/4096) _ _ _ _ (4024338913/40000000000) cs8_0_53.1 cs8_0_53.2 hx5.1 hx5.2
  have t5 := tproj_lb (257567/500000) (26781/31250) 5 (s.re - 1) s.im s.re s.im (40441697/100000000) (447213597/1000000000) _ _ _ _ (9919213/1000000) (80468263/8000000) (25968601/4000000) (826263/125000) (1034319388867/125000000000) (1652616678161/1000000000000) (31364974497/7812500000) hρ5 (by norm_num) hc5.1 hc5.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ6 := rpowN_encl 6 (by norm_num) s.re 32 36 (14599901/40000000) (102062073/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx6 := phase_boundN 6 (8958797343/5000000000) (8958797349/5000000000) log6_encl s.im (95/8) (12) (43805/2048) (896131733/8000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc6 := trig_shift (s.im * Real.log ((6:ℕ):ℝ)) (43805/2048) _ _ _ _ (896131733/8000000000) cs8_0_54.1 cs8_0_54.2 hx6.1 hx6.2
  have t6 := tproj_lb (257567/500000) (26781/31250) 6 ((s.re - 1)/2 + 6) (s.im/2) s.re s.im (14599901/40000000) (102062073/250000000) _ _ _ _ (16100821/2000000) (129921127/16000000) (-3033403/1600000) (-18369/10000) (-3801120327789/500000000000) (-1285973015229/1000000000000) (-3628598050039/1000000000000) hρ6 (by norm_num) hc6.1 hc6.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN 5 s (by linarith) hs1 (257567/500000) (26781/31250) (643293370829/62500000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3, t4, t5, t6]
  · exact K_box 6 (by norm_num) s.re s.im (1/2) (9/16) (12) (102062073/250000000) (643293370829/62500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ6.2 (by norm_num)

theorem rcb8_0_b16 (s : ℂ) (h1 : (9/16) ≤ s.re) (h2 : s.re ≤ (5/8)) (h3 : (47/4) ≤ s.im) (h4 : s.im ≤ (12)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 36 40 (10131559/15625000) (27085111/40000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (47/4) (12) (33715/4096) (1734436067/20000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (33715/4096) _ _ _ _ (1734436067/20000000000) cs8_0_55.1 cs8_0_55.2 hx2.1 hx2.2
  have t2 := tproj_lb (247151/500000) (434587/500000) 2 (s.re - 1) s.im s.re s.im (10131559/15625000) (27085111/40000000) _ _ _ _ (79972299/8000000) (40978899/4000000) (4907191/800000) (50495101/8000000) (-4661957371251/1000000000000) (5170767805813/1000000000000) (65984549601/200000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 36 40 (503267881/1000000000) (134759473/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (47/4) (12) (53437/4096) (687240953/5000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (53437/4096) _ _ _ _ (687240953/5000000000) cs8_0_56.1 cs8_0_56.2 hx3.1 hx3.2
  have t3 := tproj_lb (247151/500000) (434587/500000) 3 (s.re - 1) s.im s.re s.im (503267881/1000000000) (134759473/250000000) _ _ _ _ (79972299/8000000) (40978899/4000000) (4907191/800000) (50495101/8000000) (1873480047199/250000000000) (994099837753/500000000000) (954409274299/200000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ4 := rpowN_encl 4 (by norm_num) s.re 36 40 (210224103/500000000) (458502023/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx4 := phase_boundN 4 (6931471803/5000000000) (108304247/78125000) log4_encl s.im (47/4) (12) (33715/2048) (1734436067/10000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc4 := trig_shift (s.im * Real.log ((4:ℕ):ℝ)) (33715/2048) _ _ _ _ (1734436067/10000000000) cs8_0_57.1 cs8_0_57.2 hx4.1 hx4.2
  have t4 := tproj_lb (247151/500000) (434587/500000) 4 (s.re - 1) s.im s.re s.im (210224103/500000000) (458502023/1000000000) _ _ _ _ (79972299/8000000) (40978899/4000000) (4907191/800000) (50495101/8000000) (-2310440937033/250000000000) (-1083530334633/200000000000) (-6721371626663/1000000000000) hρ4 (by norm_num) hc4.1 hc4.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ5 := rpowN_encl 5 (by norm_num) s.re 36 40 (182857909/500000000) (404416973/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx5 := phase_boundN 5 (8047189559/5000000000) (16094379131/10000000000) log5n_encl s.im (47/4) (12) (78283/4096) (8047776413/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc5 := trig_shift (s.im * Real.log ((5:ℕ):ℝ)) (78283/4096) _ _ _ _ (8047776413/40000000000) cs8_0_58.1 cs8_0_58.2 hx5.1 hx5.2
  have t5 := tproj_lb (247151/500000) (434587/500000) 5 (s.re - 1) s.im s.re s.im (182857909/500000000) (404416973/1000000000) _ _ _ _ (79972299/8000000) (40978899/4000000) (4907191/800000) (50495101/8000000) (7642835949963/1000000000000) (71528955497/200000000000) (2925902353631/1000000000000) hρ5 (by norm_num) hc5.1 hc5.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ6 := rpowN_encl 6 (by norm_num) s.re 36 40 (326328847/1000000000) (45624691/125000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx6 := phase_boundN 6 (8958797343/5000000000) (8958797349/5000000000) log6_encl s.im (47/4) (12) (87151/4096) (8960561129/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc6 := trig_shift (s.im * Real.log ((6:ℕ):ℝ)) (87151/4096) _ _ _ _ (8960561129/40000000000) cs8_0_59.1 cs8_0_59.2 hx6.1 hx6.2
  have t6 := tproj_lb (247151/500000) (434587/500000) 6 ((s.re - 1)/2 + 6) (s.im/2) s.re s.im (326328847/1000000000) (45624691/125000000) _ _ _ _ (127425291/16000000) (12941079/1600000) (-17184397/8000000) (-32945603/16000000) (-1981059357403/250000000000) (-1887950876841/1000000000000) (-1790712238063/500000000000) hρ6 (by norm_num) hc6.1 hc6.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN 5 s (by linarith) hs1 (247151/500000) (434587/500000) (3860806372671/500000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3, t4, t5, t6]
  · exact K_box 6 (by norm_num) s.re s.im (9/16) (5/8) (12) (45624691/125000000) (3860806372671/500000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ6.2 (by norm_num)

theorem rcb8_0_b17 (s : ℂ) (h1 : (5/8) ≤ s.re) (h2 : s.re ≤ (3/4)) (h3 : (23/2) ≤ s.im) (h4 : s.im ≤ (47/4)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 40 48 (148650889/250000000) (648419779/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (23/2) (47/4) (33005/4096) (3466750187/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (33005/4096) _ _ _ _ (3466750187/40000000000) cs8_0_40.1 cs8_0_40.2 hx2.1 hx2.2
  have t2 := tproj_lb (217407/500000) (112551/125000) 2 (s.re - 1) s.im s.re s.im (148650889/250000000) (648419779/1000000000) _ _ _ _ (40766547/4000000) (20942181/2000000) (5225463/1000000) (2178687/400000) (-3027606133751/1000000000000) (2332173834891/500000000000) (121651542197/125000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 40 48 (54836417/125000000) (125816971/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (23/2) (47/4) (6539/512) (2748861191/20000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (6539/512) _ _ _ _ (2748861191/20000000000) cs8_0_41.1 cs8_0_41.2 hx3.1 hx3.2
  have t3 := tproj_lb (217407/500000) (112551/125000) 3 (s.re - 1) s.im s.re s.im (54836417/125000000) (125816971/250000000) _ _ _ _ (40766547/4000000) (20942181/2000000) (5225463/1000000) (2178687/400000) (268038319789/31250000000) (173054681869/500000000000) (1957295007309/500000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ4 := rpowN_encl 4 (by norm_num) s.re 40 48 (353553389/1000000000) (420448209/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx4 := phase_boundN 4 (6931471803/5000000000) (108304247/78125000) log4_encl s.im (23/2) (47/4) (33005/2048) (3466750187/20000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc4 := trig_shift (s.im * Real.log ((4:ℕ):ℝ)) (33005/2048) _ _ _ _ (3466750187/20000000000) cs8_0_42.1 cs8_0_42.2 hx4.1 hx4.2
  have t4 := tproj_lb (217407/500000) (112551/125000) 4 (s.re - 1) s.im s.re s.im (353553389/1000000000) (420448209/1000000000) _ _ _ _ (40766547/4000000) (20942181/2000000) (5225463/1000000) (2178687/400000) (-2285523642187/200000000000) (-3104042349351/1000000000000) (-6109810656369/1000000000000) hρ4 (by norm_num) hc4.1 hc4.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ5 := rpowN_encl 5 (by norm_num) s.re 40 48 (59813951/200000000) (365715821/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx5 := phase_boundN 5 (8047189559/5000000000) (16094379131/10000000000) log5n_encl s.im (23/2) (47/4) (76635/4096) (8047232447/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc5 := trig_shift (s.im * Real.log ((5:ℕ):ℝ)) (76635/4096) _ _ _ _ (8047232447/40000000000) cs8_0_43.1 cs8_0_43.2 hx5.1 hx5.2
  have t5 := tproj_lb (217407/500000) (112551/125000) 5 (s.re - 1) s.im s.re s.im (59813951/200000000) (365715821/1000000000) _ _ _ _ (40766547/4000000) (20942181/2000000) (5225463/1000000) (2178687/400000) (1608357520769/200000000000) (-1854963557987/1000000000000) (925145975811/500000000000) hρ5 (by norm_num) hc5.1 hc5.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ6 := rpowN_encl 6 (by norm_num) s.re 40 48 (260847429/1000000000) (6526577/20000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx6 := phase_boundN 6 (8958797343/5000000000) (8958797349/5000000000) log6_encl s.im (23/2) (47/4) (21329/1024) (4481444153/20000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc6 := trig_shift (s.im * Real.log ((6:ℕ):ℝ)) (21329/1024) _ _ _ _ (4481444153/20000000000) cs8_0_44.1 cs8_0_44.2 hx6.1 hx6.2
  have t6 := tproj_lb (217407/500000) (112551/125000) 6 ((s.re - 1)/2 + 6) (s.im/2) s.re s.im (260847429/1000000000) (6526577/20000000) _ _ _ _ (61637619/8000000) (31377717/4000000) (-5579433/2000000) (-10716357/4000000) (-609448694879/125000000000) (-636999453117/200000000000) (-2630402028803/1000000000000) hρ6 (by norm_num) hc6.1 hc6.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN 5 s (by linarith) hs1 (217407/500000) (112551/125000) (2047379592161/250000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3, t4, t5, t6]
  · exact K_box 6 (by norm_num) s.re s.im (5/8) (3/4) (47/4) (6526577/20000000) (2047379592161/250000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ6.2 (by norm_num)

theorem rcb8_0_b18 (s : ℂ) (h1 : (5/8) ≤ s.re) (h2 : s.re ≤ (3/4)) (h3 : (47/4) ≤ s.im) (h4 : s.im ≤ (12)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 40 48 (148650889/250000000) (648419779/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (47/4) (12) (33715/4096) (1734436067/20000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (33715/4096) _ _ _ _ (1734436067/20000000000) cs8_0_55.1 cs8_0_55.2 hx2.1 hx2.2
  have t2 := tproj_lb (240769/500000) (876311/1000000) 2 (s.re - 1) s.im s.re s.im (148650889/250000000) (648419779/1000000000) _ _ _ _ (4046431/400000) (4158139/400000) (23508597/4000000) (48856581/8000000) (-1182624913967/250000000000) (4954259841421/1000000000000) (133048602021/1000000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 40 48 (54836417/125000000) (125816971/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (47/4) (12) (53437/4096) (687240953/5000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (53437/4096) _ _ _ _ (687240953/5000000000) cs8_0_56.1 cs8_0_56.2 hx3.1 hx3.2
  have t3 := tproj_lb (240769/500000) (876311/1000000) 3 (s.re - 1) s.im s.re s.im (54836417/125000000) (125816971/250000000) _ _ _ _ (4046431/400000) (4158139/400000) (23508597/4000000) (48856581/8000000) (7583533634183/1000000000000) (1904950711191/1000000000000) (4162515874087/1000000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ4 := rpowN_encl 4 (by norm_num) s.re 40 48 (353553389/1000000000) (420448209/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx4 := phase_boundN 4 (6931471803/5000000000) (108304247/78125000) log4_encl s.im (47/4) (12) (33715/2048) (1734436067/10000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc4 := trig_shift (s.im * Real.log ((4:ℕ):ℝ)) (33715/2048) _ _ _ _ (1734436067/10000000000) cs8_0_57.1 cs8_0_57.2 hx4.1 hx4.2
  have t4 := tproj_lb (240769/500000) (876311/1000000) 4 (s.re - 1) s.im s.re s.im (353553389/1000000000) (420448209/1000000000) _ _ _ _ (4046431/400000) (4158139/400000) (23508597/4000000) (48856581/8000000) (-9377640494903/1000000000000) (-1048370762937/200000000000) (-768342524869/125000000000) hρ4 (by norm_num) hc4.1 hc4.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ5 := rpowN_encl 5 (by norm_num) s.re 40 48 (59813951/200000000) (365715821/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx5 := phase_boundN 5 (8047189559/5000000000) (16094379131/10000000000) log5n_encl s.im (47/4) (12) (78283/4096) (8047776413/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc5 := trig_shift (s.im * Real.log ((5:ℕ):ℝ)) (78283/4096) _ _ _ _ (8047776413/40000000000) cs8_0_58.1 cs8_0_58.2 hx5.1 hx5.2
  have t5 := tproj_lb (240769/500000) (876311/1000000) 5 (s.re - 1) s.im s.re s.im (59813951/200000000) (365715821/1000000000) _ _ _ _ (4046431/400000) (4158139/400000) (23508597/4000000) (48856581/8000000) (7734230152829/1000000000000) (342669643103/1000000000000) (301944555391/125000000000) hρ5 (by norm_num) hc5.1 hc5.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ6 := rpowN_encl 6 (by norm_num) s.re 40 48 (260847429/1000000000) (6526577/20000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx6 := phase_boundN 6 (8958797343/5000000000) (8958797349/5000000000) log6_encl s.im (47/4) (12) (87151/4096) (8960561129/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc6 := trig_shift (s.im * Real.log ((6:ℕ):ℝ)) (87151/4096) _ _ _ _ (8960561129/40000000000) cs8_0_59.1 cs8_0_59.2 hx6.1 hx6.2
  have t6 := tproj_lb (240769/500000) (876311/1000000) 6 ((s.re - 1)/2 + 6) (s.im/2) s.re s.im (260847429/1000000000) (6526577/20000000) _ _ _ _ (31789067/4000000) (32347607/4000000) (-18554331/8000000) (-1410771/640000) (-7922990599093/1000000000000) (-2038457647403/1000000000000) (-1625353975307/500000000000) hρ6 (by norm_num) hc6.1 hc6.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN 5 s (by linarith) hs1 (240769/500000) (876311/1000000) (742975026967/100000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3, t4, t5, t6]
  · exact K_box 6 (by norm_num) s.re s.im (5/8) (3/4) (12) (6526577/20000000) (742975026967/100000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ6.2 (by norm_num)

theorem rcb8_0_b19 (s : ℂ) (h1 : (3/4) ≤ s.re) (h2 : s.re ≤ (1)) (h3 : (11) ≤ s.im) (h4 : s.im ≤ (23/2)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 48 64 (499999999/1000000000) (594603559/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (11) (23/2) (7985/1024) (1733410167/10000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (7985/1024) _ _ _ _ (1733410167/10000000000) cs8_0_60.1 cs8_0_60.2 hx2.1 hx2.2
  have t2 := tproj_lb (86633/250000) (937931/1000000) 2 (s.re - 1) s.im s.re s.im (499999999/1000000000) (594603559/1000000000) _ _ _ _ (639413/62500) (21572413/2000000) (952963/250000) (16878403/4000000) (-632293385829/500000000000) (1572548157871/500000000000) (940254770161/1000000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 48 64 (83333333/250000000) (438691339/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (11) (23/2) (791/64) (549332647/2000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (791/64) _ _ _ _ (549332647/2000000000) cs8_0_61.1 cs8_0_61.2 hx3.1 hx3.2
  have t3 := tproj_lb (86633/250000) (937931/1000000) 3 (s.re - 1) s.im s.re s.im (83333333/250000000) (438691339/1000000000) _ _ _ _ (639413/62500) (21572413/2000000) (952963/250000) (16878403/4000000) (7202209197929/1000000000000) (-506549478007/250000000000) (862668544199/500000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ4 := rpowN_encl 4 (by norm_num) s.re 48 64 (249999999/1000000000) (22097087/62500000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx4 := phase_boundN 4 (6931471803/5000000000) (108304247/78125000) log4_encl s.im (11) (23/2) (7985/512) (1733410167/5000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc4 := trig_shift (s.im * Real.log ((4:ℕ):ℝ)) (7985/512) _ _ _ _ (1733410167/5000000000) cs8_0_62.1 cs8_0_62.2 hx4.1 hx4.2
  have t4 := tproj_lb (86633/250000) (937931/1000000) 4 (s.re - 1) s.im s.re s.im (249999999/1000000000) (22097087/62500000) _ _ _ _ (639413/62500) (21572413/2000000) (952963/250000) (16878403/4000000) (-1807212225317/125000000000) (-24754179753/25000000000) (-341352816707/62500000000) hρ4 (by norm_num) hc4.1 hc4.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ5 := rpowN_encl 5 (by norm_num) s.re 48 64 (199999999/1000000000) (149534879/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx5 := phase_boundN 5 (8047189559/5000000000) (16094379131/10000000000) log5n_encl s.im (11) (23/2) (74163/4096) (16095365683/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc5 := trig_shift (s.im * Real.log ((5:ℕ):ℝ)) (74163/4096) _ _ _ _ (16095365683/40000000000) cs8_0_63.1 cs8_0_63.2 hx5.1 hx5.2
  have t5 := tproj_lb (86633/250000) (937931/1000000) 5 (s.re - 1) s.im s.re s.im (199999999/1000000000) (149534879/500000000) _ _ _ _ (639413/62500) (21572413/2000000) (952963/250000) (16878403/4000000) (1707580431941/500000000000) (-4553565761231/1000000000000) (-340462477157/1000000000000) hρ5 (by norm_num) hc5.1 hc5.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ6 := rpowN_encl 6 (by norm_num) s.re 48 64 (33333333/200000000) (32605929/125000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx6 := phase_boundN 6 (8958797343/5000000000) (8958797349/5000000000) log6_encl s.im (11) (23/2) (20641/1024) (2240036701/5000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc6 := trig_shift (s.im * Real.log ((6:ℕ):ℝ)) (20641/1024) _ _ _ _ (2240036701/5000000000) cs8_0_64.1 cs8_0_64.2 hx6.1 hx6.2
  have t6 := tproj_lb (86633/250000) (937931/1000000) 6 ((s.re - 1)/2 + 6) (s.im/2) s.re s.im (33333333/200000000) (32605929/125000000) _ _ _ _ (112414/15625) (29889181/4000000) (-186083/50000) (-5628457/1600000) (-1404107520969/1000000000000) (-5260901763383/1000000000000) (-21731881951/12500000000) hρ6 (by norm_num) hc6.1 hc6.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN 5 s (by linarith) hs1 (86633/250000) (937931/1000000) (535554175801/100000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3, t4, t5, t6]
  · exact K_box 6 (by norm_num) s.re s.im (3/4) (1) (23/2) (32605929/125000000) (535554175801/100000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ6.2 (by norm_num)

theorem rcb8_0_b20 (s : ℂ) (h1 : (3/4) ≤ s.re) (h2 : s.re ≤ (7/8)) (h3 : (23/2) ≤ s.im) (h4 : s.im ≤ (47/4)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 48 56 (109050773/200000000) (594603559/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (23/2) (47/4) (33005/4096) (3466750187/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (33005/4096) _ _ _ _ (3466750187/40000000000) cs8_0_40.1 cs8_0_40.2 hx2.1 hx2.2
  have t2 := tproj_lb (210437/500000) (14172/15625) 2 (s.re - 1) s.im s.re s.im (109050773/200000000) (594603559/1000000000) _ _ _ _ (20650747/2000000) (42418939/4000000) (4953427/1000000) (10344043/2000000) (-38328099609/12500000000) (4421523161657/1000000000000) (738969037087/1000000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 48 56 (76480179/200000000) (438691339/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (23/2) (47/4) (6539/512) (2748861191/20000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (6539/512) _ _ _ _ (2748861191/20000000000) cs8_0_41.1 cs8_0_41.2 hx3.1 hx3.2
  have t3 := tproj_lb (210437/500000) (14172/15625) 3 (s.re - 1) s.im s.re s.im (76480179/200000000) (438691339/1000000000) _ _ _ _ (20650747/2000000) (42418939/4000000) (4953427/1000000) (10344043/2000000) (8689778356973/1000000000000) (328091016489/1000000000000) (862110329851/250000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ4 := rpowN_encl 4 (by norm_num) s.re 48 56 (297301777/1000000000) (22097087/62500000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx4 := phase_boundN 4 (6931471803/5000000000) (108304247/78125000) log4_encl s.im (23/2) (47/4) (33005/2048) (3466750187/20000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc4 := trig_shift (s.im * Real.log ((4:ℕ):ℝ)) (33005/2048) _ _ _ _ (3466750187/20000000000) cs8_0_42.1 cs8_0_42.2 hx4.1 hx4.2
  have t4 := tproj_lb (210437/500000) (14172/15625) 4 (s.re - 1) s.im s.re s.im (297301777/1000000000) (22097087/62500000) _ _ _ _ (20650747/2000000) (42418939/4000000) (4953427/1000000) (10344043/2000000) (-11573470781409/1000000000000) (-1473747607413/500000000000) (-2566968391543/500000000000) hρ4 (by norm_num) hc4.1 hc4.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ5 := rpowN_encl 5 (by norm_num) s.re 48 56 (244568907/1000000000) (149534879/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx5 := phase_boundN 5 (8047189559/5000000000) (16094379131/10000000000) log5n_encl s.im (23/2) (47/4) (76635/4096) (8047232447/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc5 := trig_shift (s.im * Real.log ((5:ℕ):ℝ)) (76635/4096) _ _ _ _ (8047232447/40000000000) cs8_0_43.1 cs8_0_43.2 hx5.1 hx5.2
  have t5 := tproj_lb (210437/500000) (14172/15625) 5 (s.re - 1) s.im s.re s.im (244568907/1000000000) (149534879/500000000) _ _ _ _ (20650747/2000000) (42418939/4000000) (4953427/1000000) (10344043/2000000) (4073656795969/500000000000) (-880705801579/500000000000) (312358613921/200000000000) hρ5 (by norm_num) hc5.1 hc5.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ6 := rpowN_encl 6 (by norm_num) s.re 48 56 (104252783/500000000) (32605929/125000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx6 := phase_boundN 6 (8958797343/5000000000) (8958797349/5000000000) log6_encl s.im (23/2) (47/4) (21329/1024) (4481444153/20000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc6 := trig_shift (s.im * Real.log ((6:ℕ):ℝ)) (21329/1024) _ _ _ _ (4481444153/20000000000) cs8_0_44.1 cs8_0_44.2 hx6.1 hx6.2
  have t6 := tproj_lb (210437/500000) (14172/15625) 6 ((s.re - 1)/2 + 6) (s.im/2) s.re s.im (104252783/500000000) (32605929/125000000) _ _ _ _ (30751723/4000000) (62620891/8000000) (-5930669/2000000) (-11424149/4000000) (-1216284164081/250000000000) (-3385498947311/1000000000000) (-269019638697/125000000000) hρ6 (by norm_num) hc6.1 hc6.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN 5 s (by linarith) hs1 (210437/500000) (14172/15625) (4394241516717/500000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3, t4, t5, t6]
  · exact K_box 6 (by norm_num) s.re s.im (3/4) (7/8) (47/4) (32605929/125000000) (4394241516717/500000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ6.2 (by norm_num)

theorem rcb8_0_b21 (s : ℂ) (h1 : (3/4) ≤ s.re) (h2 : s.re ≤ (7/8)) (h3 : (47/4) ≤ s.im) (h4 : s.im ≤ (12)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 48 56 (109050773/200000000) (594603559/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (47/4) (12) (33715/4096) (1734436067/20000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (33715/4096) _ _ _ _ (1734436067/20000000000) cs8_0_55.1 cs8_0_55.2 hx2.1 hx2.2
  have t2 := tproj_lb (464343/1000000) (442771/500000) 2 (s.re - 1) s.im s.re s.im (109050773/200000000) (594603559/1000000000) _ _ _ _ (41156131/4000000) (84547689/8000000) (5566723/1000000) (11587003/2000000) (-2404638311267/500000000000) (4692579860417/1000000000000) (-69388310079/1000000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 48 56 (76480179/200000000) (438691339/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (47/4) (12) (53437/4096) (687240953/5000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (53437/4096) _ _ _ _ (687240953/5000000000) cs8_0_56.1 cs8_0_56.2 hx3.1 hx3.2
  have t3 := tproj_lb (464343/1000000) (442771/500000) 3 (s.re - 1) s.im s.re s.im (76480179/200000000) (438691339/1000000000) _ _ _ _ (41156131/4000000) (84547689/8000000) (5566723/1000000) (11587003/2000000) (7713189813229/1000000000000) (225541595227/125000000000) (3639509150879/1000000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ4 := rpowN_encl 4 (by norm_num) s.re 48 56 (297301777/1000000000) (22097087/62500000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx4 := phase_boundN 4 (6931471803/5000000000) (108304247/78125000) log4_encl s.im (47/4) (12) (33715/2048) (1734436067/10000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc4 := trig_shift (s.im * Real.log ((4:ℕ):ℝ)) (33715/2048) _ _ _ _ (1734436067/10000000000) cs8_0_57.1 cs8_0_57.2 hx4.1 hx4.2
  have t4 := tproj_lb (464343/1000000) (442771/500000) 4 (s.re - 1) s.im s.re s.im (297301777/1000000000) (22097087/62500000) _ _ _ _ (41156131/4000000) (84547689/8000000) (5566723/1000000) (11587003/2000000) (-1906761250927/200000000000) (-4972707842681/1000000000000) (-2564413632601/500000000000) hρ4 (by norm_num) hc4.1 hc4.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ5 := rpowN_encl 5 (by norm_num) s.re 48 56 (244568907/1000000000) (149534879/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx5 := phase_boundN 5 (8047189559/5000000000) (16094379131/10000000000) log5n_encl s.im (47/4) (12) (78283/4096) (8047776413/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc5 := trig_shift (s.im * Real.log ((5:ℕ):ℝ)) (78283/4096) _ _ _ _ (8047776413/40000000000) cs8_0_58.1 cs8_0_58.2 hx5.1 hx5.2
  have t5 := tproj_lb (464343/1000000) (442771/500000) 5 (s.re - 1) s.im s.re s.im (244568907/1000000000) (149534879/500000000) _ _ _ _ (41156131/4000000) (84547689/8000000) (5566723/1000000) (11587003/2000000) (196661570007/25000000000) (81142527717/250000000000) (50081799157/25000000000) hρ5 (by norm_num) hc5.1 hc5.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ6 := rpowN_encl 6 (by norm_num) s.re 48 56 (104252783/500000000) (32605929/125000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx6 := phase_boundN 6 (8958797343/5000000000) (8958797349/5000000000) log6_encl s.im (47/4) (12) (87151/4096) (8960561129/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc6 := trig_shift (s.im * Real.log ((6:ℕ):ℝ)) (87151/4096) _ _ _ _ (8960561129/40000000000) cs8_0_59.1 cs8_0_59.2 hx6.1 hx6.2
  have t6 := tproj_lb (464343/1000000) (442771/500000) 6 ((s.re - 1)/2 + 6) (s.im/2) s.re s.im (104252783/500000000) (32605929/125000000) _ _ _ _ (12688919/1600000) (129124617/16000000) (-5059781/2000000) (-1933201/800000) (-3953357069823/500000000000) (-138972260353/62500000000) (-1321227497301/500000000000) hρ6 (by norm_num) hc6.1 hc6.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN 5 s (by linarith) hs1 (464343/1000000) (442771/500000) (2022785824319/250000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3, t4, t5, t6]
  · exact K_box 6 (by norm_num) s.re s.im (3/4) (7/8) (12) (32605929/125000000) (2022785824319/250000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ6.2 (by norm_num)

theorem rcb8_0_b22 (s : ℂ) (h1 : (7/8) ≤ s.re) (h2 : s.re ≤ (1)) (h3 : (23/2) ≤ s.im) (h4 : s.im ≤ (12)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 56 64 (499999999/1000000000) (136313467/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (108304247/156250000) log2_encl s.im (23/2) (12) (2085/256) (3466773531/20000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (2085/256) _ _ _ _ (3466773531/20000000000) cs8_0_65.1 cs8_0_65.2 hx2.1 hx2.2
  have t2 := tproj_lb (13359/31250) (90391/100000) 2 (s.re - 1) s.im s.re s.im (499999999/1000000000) (136313467/250000000) _ _ _ _ (10341529/1000000) (271173/25000) (307257/62500) (20971379/4000000) (-4987607418967/1000000000000) (3857906560157/1000000000000) (-12319475259/20000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 56 64 (83333333/250000000) (191200449/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (1098612289/1000000000) log3n_encl s.im (23/2) (12) (26437/2048) (1098624247/4000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (26437/2048) _ _ _ _ (1098624247/4000000000) cs8_0_66.1 cs8_0_66.2 hx3.1 hx3.2
  have t3 := tproj_lb (13359/31250) (90391/100000) 3 (s.re - 1) s.im s.re s.im (83333333/250000000) (191200449/500000000) _ _ _ _ (10341529/1000000) (271173/25000) (307257/62500) (20971379/4000000) (3450563926763/500000000000) (149985008687/500000000000) (480073189473/200000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ4 := rpowN_encl 4 (by norm_num) s.re 56 64 (249999999/1000000000) (14865089/50000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx4 := phase_boundN 4 (6931471803/5000000000) (108304247/78125000) log4_encl s.im (23/2) (12) (2085/128) (3466773531/10000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc4 := trig_shift (s.im * Real.log ((4:ℕ):ℝ)) (2085/128) _ _ _ _ (3466773531/10000000000) cs8_0_67.1 cs8_0_67.2 hx4.1 hx4.2
  have t4 := tproj_lb (13359/31250) (90391/100000) 4 (s.re - 1) s.im s.re s.im (249999999/1000000000) (14865089/50000000) _ _ _ _ (10341529/1000000) (271173/25000) (307257/62500) (20971379/4000000) (-801680484529/62500000000) (-469560314311/100000000000) (-651183466661/125000000000) hρ4 (by norm_num) hc4.1 hc4.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ5 := rpowN_encl 5 (by norm_num) s.re 56 64 (199999999/1000000000) (24456891/100000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx5 := phase_boundN 5 (8047189559/5000000000) (16094379131/10000000000) log5n_encl s.im (23/2) (12) (77459/4096) (16094651413/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc5 := trig_shift (s.im * Real.log ((5:ℕ):ℝ)) (77459/4096) _ _ _ _ (16094651413/40000000000) cs8_0_68.1 cs8_0_68.2 hx5.1 hx5.2
  have t5 := tproj_lb (13359/31250) (90391/100000) 5 (s.re - 1) s.im s.re s.im (199999999/1000000000) (24456891/100000000) _ _ _ _ (10341529/1000000) (271173/25000) (307257/62500) (20971379/4000000) (6161000753791/1000000000000) (-447047136189/250000000000) (437281218717/500000000000) hρ5 (by norm_num) hc5.1 hc5.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ6 := rpowN_encl 6 (by norm_num) s.re 56 64 (33333333/200000000) (208505569/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx6 := phase_boundN 6 (8958797343/5000000000) (8958797349/5000000000) log6_encl s.im (23/2) (12) (43117/2048) (8959775347/20000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc6 := trig_shift (s.im * Real.log ((6:ℕ):ℝ)) (43117/2048) _ _ _ _ (8959775347/20000000000) cs8_0_69.1 cs8_0_69.2 hx6.1 hx6.2
  have t6 := tproj_lb (13359/31250) (90391/100000) 6 ((s.re - 1)/2 + 6) (s.im/2) s.re s.im (33333333/200000000) (208505569/1000000000) _ _ _ _ (3094277/400000) (1997097/250000) (-741351/250000) (-22416301/8000000) (-8303541941449/1000000000000) (-1859787140587/500000000000) (-19585052259/7812500000) hρ6 (by norm_num) hc6.1 hc6.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply zeta_ne_zero_projN 5 s (by linarith) hs1 (13359/31250) (90391/100000) (5284129199409/1000000000000) (by norm_num) (by norm_num)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3, t4, t5, t6]
  · exact K_box 6 (by norm_num) s.re s.im (7/8) (1) (12) (208505569/1000000000) (5284129199409/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ6.2 (by norm_num)

set_option maxHeartbeats 8000000 in
theorem rcb8_0 (s : ℂ) (h1 : (1/2) ≤ s.re) (h2 : s.re ≤ 1) (h3 : (10) ≤ s.im) (h4 : s.im ≤ (12)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  rcases le_total s.im (11) with hh | hh
  · 
    rcases le_total s.re (3/4) with hh | hh
    · 
      rcases le_total s.im (21/2) with hh | hh
      · 
        rcases le_total s.re (5/8) with hh | hh
        · 
          rcases le_total s.im (41/4) with hh | hh
          · 
            exact rcb8_0_b0 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
          · 
            exact rcb8_0_b1 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
        · 
          exact rcb8_0_b2 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
      · 
        rcases le_total s.re (5/8) with hh | hh
        · 
          rcases le_total s.im (43/4) with hh | hh
          · 
            exact rcb8_0_b3 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
          · 
            exact rcb8_0_b4 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
        · 
          exact rcb8_0_b5 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
    · 
      rcases le_total s.im (21/2) with hh | hh
      · 
        exact rcb8_0_b6 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
      · 
        exact rcb8_0_b7 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
  · 
    rcases le_total s.re (3/4) with hh | hh
    · 
      rcases le_total s.im (23/2) with hh | hh
      · 
        rcases le_total s.re (5/8) with hh | hh
        · 
          rcases le_total s.im (45/4) with hh | hh
          · 
            exact rcb8_0_b8 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
          · 
            exact rcb8_0_b9 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
        · 
          rcases le_total s.im (45/4) with hh | hh
          · 
            exact rcb8_0_b10 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
          · 
            exact rcb8_0_b11 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
      · 
        rcases le_total s.re (5/8) with hh | hh
        · 
          rcases le_total s.im (47/4) with hh | hh
          · 
            rcases le_total s.re (9/16) with hh | hh
            · 
              exact rcb8_0_b12 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
            · 
              exact rcb8_0_b13 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
          · 
            rcases le_total s.re (9/16) with hh | hh
            · 
              rcases le_total s.im (95/8) with hh | hh
              · 
                exact rcb8_0_b14 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
              · 
                exact rcb8_0_b15 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
            · 
              exact rcb8_0_b16 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
        · 
          rcases le_total s.im (47/4) with hh | hh
          · 
            exact rcb8_0_b17 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
          · 
            exact rcb8_0_b18 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
    · 
      rcases le_total s.im (23/2) with hh | hh
      · 
        exact rcb8_0_b19 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
      · 
        rcases le_total s.re (7/8) with hh | hh
        · 
          rcases le_total s.im (47/4) with hh | hh
          · 
            exact rcb8_0_b20 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
          · 
            exact rcb8_0_b21 s (by linarith) (by linarith) (by linarith) (by linarith) hs1
        · 
          exact rcb8_0_b22 s (by linarith) (by linarith) (by linarith) (by linarith) hs1

theorem rc_full_shot_8 : ∀ s : ℂ, 1/2 < s.re → s.re < 1 → 0 < s.im → s.im ≤ (12) → riemannZeta s ≠ 0 := by
  intro s h1 h2 h3 h4
  have hs1 : s ≠ 1 := by rintro rfl; simp at h2
  exact rcb8_0 s h1.le h2.le (by linarith) h4 hs1

end EM

#print axioms EM.rc_full_shot_8
